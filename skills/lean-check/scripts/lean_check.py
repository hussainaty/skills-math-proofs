#!/usr/bin/env python3
"""Check a Lean 4 proof is real: no gaps, no new axioms, and the statement is the one asked for.

  lean_check.py <file.lean | project-dir> [--expect "theorem name : statement" ...] [--compile] [--project DIR]

Exit codes: 0 proof accepted, 1 a FAIL, 2 usage error, 3 --compile asked but Lean is not installed.
Standard library only; compiling needs `lake` or `lean` on PATH.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|example|instance|abbrev|axiom|opaque)\s+([^\s:({\[]*)")
RULES = [
    ("sorry", "FAIL", re.compile(r"\bsorry(?:Ax)?\b"), "proof gap: `sorry`"),
    ("admit", "FAIL", re.compile(r"\badmit\b"), "proof gap: `admit`"),
    ("exit", "FAIL", re.compile(r"^\s*#exit\b"), "`#exit` stops checking: everything after it is unverified"),
    ("native-decide", "WARN", re.compile(r"\bnative_decide\b|\bofReduceBool\b"),
     "`native_decide` trusts compiled code (adds axiom Lean.ofReduceBool)"),
    ("unsafe", "WARN", re.compile(r"\bunsafe\b|@\[implemented_by|@\[extern"), "unsafe or implemented_by code is not checked by the kernel"),
    ("heartbeats-off", "WARN", re.compile(r"maxHeartbeats\s+0\b"), "maxHeartbeats 0 disables the time limit"),
    ("debug-skip", "FAIL", re.compile(r"\bdebug\.skipKernelTC\b|\bskipKernelTC\b"), "kernel type checking turned off"),
]


CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")      # '"' and '\"' do not open a string
RAW = re.compile(r'r(#*)"')                                                     # r"\" and r#"..."#: no escapes inside
SCOPE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|public|meta)\s+)*(namespace|section|mutual|end)\b[ \t]*([^\s:({\[]*)")
AXIOMS = re.compile(r"['`](.+?)['`] (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def strip_comments(text: str, blank_strings: bool = False) -> str:
    """Blank out -- line comments and /- block comments -/ (nested), keeping line numbers and strings."""
    out, i, depth, n = [], 0, 0, len(text)
    in_str = False
    while i < n:
        c, nxt = text[i], text[i:i + 2]
        if depth == 0 and not in_str and c in "'r" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'!?»")):
            m = CHAR.match(text, i) if c == "'" else RAW.match(text, i)
            if m:
                close = -1 if c == "'" else text.find('"' + m.group(1), m.end())
                j = m.end() if c == "'" else n if close == -1 else close + 1 + len(m.group(1))
                body = text[i:j]
                out.append(re.sub(r"[^\n]", " ", body) if blank_strings else body); i = j; continue
        if depth == 0 and not in_str and c == '"':
            in_str = True
            out.append(c); i += 1; continue
        if in_str:
            if c == "\\" and i + 1 < n:
                out.append("  " if blank_strings else text[i:i + 2]); i += 2; continue
            if c == '"':
                in_str = False
                out.append(c); i += 1; continue
            out.append(" " if blank_strings and c != "\n" else c); i += 1; continue
        if nxt == "/-":
            depth += 1; out.append("  "); i += 2; continue
        if depth and nxt == "-/":
            depth -= 1; out.append("  "); i += 2; continue
        if depth:
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if nxt == "--":
            j = text.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i)); i = j; continue
        out.append(c); i += 1
    return "".join(out)


def declarations(code: str) -> list[dict]:
    """Top-level declarations with their statement text (between name and `:=`/`where`/`|`)."""
    lines = code.splitlines()
    decls, scopes = [], []                            # scopes: open namespace/section parts, outermost first
    for idx, line in enumerate(lines):
        s = SCOPE.match(line)
        if s:
            word, parts = s.group(1), s.group(2).split(".") if s.group(2) else [""]
            if word == "end":
                del scopes[max(0, len(scopes) - len(parts)):]
            else:
                scopes += [(word, p) for p in parts]
        m = DECL.match(line)
        if not m:
            continue
        body = "\n".join(lines[idx:idx + 60])
        start = m.end()
        stop = len(body)
        for tok in (":=", "\n  |", " where", "\n|"):
            k = body.find(tok, start)
            if k != -1:
                stop = min(stop, k)
        name = m.group(2).rstrip(".")                 # `theorem foo.{u}`
        space = [p for word, p in scopes if word == "namespace"]
        full = name[7:] if name.startswith("_root_.") else ".".join(space + [name]) if name else ""
        decls.append({"kind": m.group(1), "name": name, "full": full, "line": idx + 1, "statement": body[start:stop]})
    return decls


def normalise(stmt: str) -> str:
    s = re.sub(r"\s+", " ", stmt).strip()
    s = s.replace("∀ ", "∀").replace("→", "->").replace("ℕ", "Nat").replace("ℤ", "Int").replace("ℝ", "Real").replace("ℚ", "Rat")
    s = re.sub(r"\s*([(),:{}\[\]])\s*", r"\1", s)
    return s


def scan_file(path: Path, rel: str) -> tuple[list[dict], list[dict]]:
    raw = path.read_text(encoding="utf-8", errors="replace")
    code = strip_comments(raw)
    out = []
    for li, line in enumerate(strip_comments(raw, blank_strings=True).splitlines(), 1):
        for cid, status, rx, msg in RULES:
            if rx.search(line):
                out.append({"status": status, "id": cid, "where": f"{rel}:{li}", "message": msg})
    decls = declarations(code)
    for d in decls:
        d["file"] = rel
        if d["kind"] in {"axiom", "opaque"}:
            out.append({"status": "FAIL" if d["kind"] == "axiom" else "WARN", "id": "new-axiom",
                        "where": f"{rel}:{d['line']}", "message": f"`{d['kind']} {d['name']}` is assumed, not proved"})
    return out, decls


def check_expected(expect: list[str], decls: list[dict]) -> list[dict]:
    out = []
    by_name = {}
    for d in decls:
        by_name.setdefault(d["name"], d)
        by_name.setdefault(d["name"].split(".")[-1], d)
    for d in decls:
        if d["full"]:
            by_name[d["full"]] = d                    # an exact full name always wins
    for e in expect:
        m = re.match(r"^\s*(?:theorem|lemma)?\s*([^\s:({\[]+)\s*(.*)$", e, re.S)
        if not m:
            out.append({"status": "FAIL", "id": "statement", "where": "-", "message": f"cannot read expected statement: {e}"})
            continue
        name, stmt = m.group(1).rstrip("."), m.group(2)
        d = by_name.get(name)
        if d is None:
            out.append({"status": "FAIL", "id": "statement-missing", "where": "-", "message": f"theorem `{name}` not found"})
        elif normalise(d["statement"]) != normalise(stmt):
            out.append({"status": "FAIL", "id": "statement-changed", "where": f"{d['file']}:{d['line']}",
                        "message": f"`{name}` proves `{normalise(d['statement'])}` but the task asked for `{normalise(stmt)}`"})
        else:
            out.append({"status": "PASS", "id": "statement", "where": f"{d['file']}:{d['line']}", "message": f"`{name}` states what was asked"})
    return out


def read_axioms(log: str, names: list[str], where: str) -> list[dict]:
    """One result per theorem from Lean's `#print axioms` output. A theorem Lean said nothing about is a FAIL."""
    out, seen = [], {m.group(1): m.group(2) for m in AXIOMS.finditer(log)}
    for name in names:
        hit = name if name in seen else next((k for k in seen if k.startswith("_private.") and k.endswith("." + name)), None)
        if hit is None:
            out.append({"status": "FAIL", "id": "axioms", "where": where, "message": f"Lean gave no axiom report for `{name}`"})
            continue
        extra = {a.strip() for a in (seen[hit] or "").split(",") if a.strip()} - STANDARD_AXIOMS
        out.append({"status": "FAIL", "id": "axioms", "where": where,
                    "message": f"`{name}` depends on non-standard axioms: {', '.join(sorted(extra))}"} if extra else
                   {"status": "PASS", "id": "axioms", "where": where, "message": f"`{name}` uses only standard axioms"})
    return out


def compile_lean(files: list[Path], project: Path, names_of: dict[Path, list[str]]) -> list[dict] | None:
    lake, lean = shutil.which("lake"), shutil.which("lean")
    if not (lake or lean):
        return None
    out = []
    for f in files:
        probe = f.with_name(f".leancheck_{f.stem}.lean")
        text = f.read_text(encoding="utf-8", errors="replace")
        prints = "".join(f"\n#print axioms {n}" for n in names_of.get(f, []))
        probe.write_text(text + "\n" + prints + "\n", encoding="utf-8")
        try:
            has_lake = (project / "lakefile.lean").exists() or (project / "lakefile.toml").exists()
            cmd = [lake, "env", "lean", str(probe)] if (lake and has_lake) or not lean else [lean, str(probe)]
            proc = subprocess.run(cmd, cwd=project, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=1800)
        finally:
            probe.unlink(missing_ok=True)
        log = proc.stdout + proc.stderr
        errors = [l for l in log.splitlines() if ": error" in l or l.startswith("error")]
        if proc.returncode or errors:
            out.append({"status": "FAIL", "id": "compile", "where": f.name, "message": "Lean reports errors: " + " | ".join(errors[:3])[:400]})
        else:
            out.append({"status": "PASS", "id": "compile", "where": f.name, "message": "Lean accepts the file"})
        if re.search(r"declaration uses ['`]sorry['`]", log):
            out.append({"status": "FAIL", "id": "sorry", "where": f.name, "message": "Lean: declaration uses 'sorry'"})
        if not (proc.returncode or errors):                    # after an error the axiom lines are incomplete anyway
            out += read_axioms(log, names_of.get(f, []), f.name)
    return out


def run(target: Path, expect: list[str], do_compile: bool, project: Path | None):
    files = [target] if target.is_file() else sorted(p for p in target.rglob("*.lean")
                                                     if ".lake" not in p.parts and "lake-packages" not in p.parts)
    base = target.parent if target.is_file() else target
    results, decls, names_of = [], [], {}
    for f in files:
        r, d = scan_file(f, f.relative_to(base).as_posix())
        results += r
        decls += d
        names_of[f] = [x["full"] for x in d if x["kind"] in {"theorem", "lemma"} and x["full"]]
    results += check_expected(expect, decls)
    compiled = None
    if do_compile:
        compiled = compile_lean(files, project or base, names_of)
        if compiled is not None:
            results += compiled
    if not files:
        results.append({"status": "FAIL", "id": "no-files", "where": str(target), "message": "no .lean files"})
    return results, decls, compiled


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("target", type=Path)
    ap.add_argument("--expect", action="append", default=[], help='"theorem name : statement" the user asked for')
    ap.add_argument("--compile", action="store_true", help="compile with Lean and print axioms of every theorem")
    ap.add_argument("--project", type=Path, help="Lake project root (default: the target folder)")
    ap.add_argument("--json", type=Path)
    a = ap.parse_args(argv)
    if not a.target.exists():
        print(f"error: {a.target} not found", file=sys.stderr)
        return 2
    results, decls, compiled = run(a.target, a.expect, a.compile, a.project)
    order = {"FAIL": 0, "WARN": 1, "PASS": 2}
    for r in sorted(results, key=lambda r: order[r["status"]]):
        print(f"{r['status']:<5} {r['id']:<18} {r['where']}: {r['message']}")
    theorems = sum(d["kind"] in {"theorem", "lemma"} for d in decls)
    n = {s: sum(r["status"] == s for r in results) for s in order}
    print(f"{theorems} theorem(s); FAIL {n['FAIL']}  WARN {n['WARN']}"
          + ("" if a.compile and compiled is not None else "  (not compiled: static checks only)"))
    if a.json:
        a.json.write_text(json.dumps(results, indent=2, ensure_ascii=False), encoding="utf-8")
    if a.compile and compiled is None:
        print("Lean is not installed; install elan (https://lean-lang.org) or run without --compile", file=sys.stderr)
        return 3
    return 1 if n["FAIL"] else 0


if __name__ == "__main__":
    sys.exit(main())
