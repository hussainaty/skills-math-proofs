# Mathematical functions and proofs

Area 8 of 10 under [ai-agent-skills](https://github.com/hussainaty/ai-agent-skills), which installs every area together.

## Skills

- [`lean-check`](skills/lean-check): finds `sorry`, new axioms and changed statements in Lean 4 proofs, and compiles them when Lean is installed

Every script is read-only and tested; `SKILL.md` says what was measured and what was not.

## Check

```
python tools/validate_skills.py skills
python tools/skill_pack.py verify
```
