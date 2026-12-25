---
name: lean-check
description: Checks that a Lean 4 proof is genuine before it is reported as proved - no sorry, admit or #exit, no new axioms, no native_decide or disabled kernel checks hidden in it, and the theorem states exactly what the user asked rather than an easier statement; with Lean installed it also compiles the file and prints the axioms every theorem depends on. Use whenever an AI (or a person) writes or edits a Lean proof, when formalising a maths result, or when the user asks "is this proof correct".
metadata:
  short-description: Gap, axiom and statement checks for Lean 4 proofs
---

# Lean check

A Lean file that "compiles" can still prove nothing: a `sorry` only warns, an `axiom` can assume the
result, `#exit` silently skips the rest, and an AI can change the theorem until it becomes provable.
This skill checks each of those. Standard library only; `--compile` needs Lean (`elan`).

## Run

```
python scripts/lean_check.py Proof.lean --expect "theorem my_thm (n : ℕ) : n + 0 = n" [--compile] [--project lake-root]
python scripts/lean_check.py MyProject/           # every .lean file, .lake/ skipped
```

- **Exit codes:** 0 accepted, 1 a FAIL, 2 usage error, 3 `--compile` asked but Lean is not installed.
- **`--expect`:** the statement the user asked for, copied from the task. Whitespace and `ℕ`/`Nat`,
  `→`/`->` spellings are ignored; anything else that differs is `statement-changed`.
- **`--compile`:** runs `lake env lean` (or `lean`) on a temporary copy with `#print axioms` for every
  theorem in that file added, then deletes the copy. A theorem Lean gives no axiom report for is a FAIL. Only `propext`, `Classical.choice` and `Quot.sound` are standard.

| id | Status | Means |
|---|---|---|
| sorry, admit | FAIL | a proof gap, also written as `sorryAx` (comments and strings are ignored) |
| exit | FAIL | `#exit`: nothing after it is checked |
| new-axiom | FAIL | `axiom name : ...` assumes something (`opaque` is WARN) |
| debug-skip | FAIL | kernel type checking turned off |
| statement-changed, statement-missing | FAIL | the theorem is not the one asked for |
| compile, axioms | FAIL | Lean reports errors; a theorem uses a non-standard axiom |
| native-decide, unsafe, heartbeats-off | WARN | trusts compiled code, unchecked code, or no time limit |

## How to use the result

1. Never say "proved" while any FAIL is open. Quote the failing id and line to the user.
2. Always pass `--expect` with the user's own statement when an AI wrote the proof: weakening the
   statement is the most common way a proof "succeeds".
3. Run `--compile` when Lean is available; the static pass cannot see errors, and Mathlib proofs need
   the project's `lake` root (`--project`).
4. A clean result means the kernel accepted this statement from standard axioms. It does not mean the
   statement says what the user meant in words; read the statement back to them.

## Measured

- **Unit tests** (`tests/`, 9): every planted gap and axiom found, comments, nested comments and strings
  ignored, statement match / change / missing, `.lake` skipped, exit codes, axiom output parsing, gaps
  hidden behind quote characters, namespaces. Two more tests compile real Lean and run only where Lean is installed (CI).
- **Lift** (`evals/fake-proofs`, 2026-12-25): measured with `skill-eval` on Linux, haiku, 6 runs per arm: no difference (6 of 6 both ways). A short file is easy to review by reading.
