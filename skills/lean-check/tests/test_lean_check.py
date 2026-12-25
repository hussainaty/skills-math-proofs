import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import lean_check as lc  # noqa: E402

GOOD = """-- sorry in a comment does not count
/- neither does admit /- nested -/ here -/
theorem add_comm' (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

theorem two_eq : (2 : Nat) = 1 + 1 := rfl
def msg : String := "a sorry inside a string"
"""

BAD = """axiom magic : 1 = 2
theorem t1 (n : Nat) : n + 0 = n := by
  sorry
theorem t2 : True := by admit
theorem big : 2 ^ 10 = 1024 := by native_decide
set_option maxHeartbeats 0 in
theorem t3 : True := trivial
#exit
theorem never_checked : False := sorry
"""


class Static(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, name, text):
        p = self.root / name
        p.write_text(text, encoding="utf-8")
        return p

    def ids(self, results, status):
        return {r["id"] for r in results if r["status"] == status}

    def test_gaps_and_axioms_fail(self):
        results, _, _ = lc.run(self.write("Bad.lean", BAD), [], False, None)
        self.assertEqual(self.ids(results, "FAIL"), {"sorry", "admit", "exit", "new-axiom"})
        self.assertEqual(self.ids(results, "WARN"), {"native-decide", "heartbeats-off"})
        self.assertEqual(sum(r["id"] == "sorry" for r in results), 2)

    def test_comments_and_strings_do_not_count(self):
        results, decls, _ = lc.run(self.write("Good.lean", GOOD), [], False, None)
        self.assertEqual([r for r in results if r["status"] != "PASS"], [])
        self.assertEqual([d["name"] for d in decls], ["add_comm'", "two_eq", "msg"])

    def test_statement_matches_or_changed(self):
        f = self.write("Good.lean", GOOD)
        ok, _, _ = lc.run(f, ["theorem add_comm' (a b : ℕ) : a + b = b + a"], False, None)
        self.assertEqual(self.ids(ok, "PASS"), {"statement"})
        weaker, _, _ = lc.run(f, ["theorem add_comm' (a b : Nat) : a + b = b + a + 0"], False, None)
        self.assertEqual(self.ids(weaker, "FAIL"), {"statement-changed"})
        gone, _, _ = lc.run(f, ["theorem mul_comm' (a b : Nat) : a * b = b * a"], False, None)
        self.assertEqual(self.ids(gone, "FAIL"), {"statement-missing"})

    def test_directory_skips_lake_cache(self):
        self.write("A.lean", GOOD)
        (self.root / ".lake").mkdir()
        (self.root / ".lake" / "Dep.lean").write_text(BAD, encoding="utf-8")
        results, _, _ = lc.run(self.root, [], False, None)
        self.assertEqual(self.ids(results, "FAIL"), set())

    def test_cli(self):
        bad, good = self.write("Bad.lean", BAD), self.write("Good.lean", GOOD)
        self.assertEqual(lc.main([str(bad)]), 1)
        self.assertEqual(lc.main([str(good)]), 0)
        self.assertEqual(lc.main([str(self.root / "missing.lean")]), 2)

    def test_axiom_output_is_parsed(self):
        # the compile step reads Lean's "#print axioms" lines; check the parser without Lean
        log = ("P.lean:9:0: info: 't' depends on axioms: [propext,\n Classical.choice, magic]\n'foo'' depends on axioms: [propext]\n"
               "'N.two' does not depend on any axioms\n")
        got = [(r["status"], r["message"].split("`")[1]) for r in lc.read_axioms(log, ["t", "foo'", "N.two", "silent"], "P.lean")]
        self.assertEqual(got, [("FAIL", "t"), ("PASS", "foo'"), ("PASS", "N.two"), ("FAIL", "silent")])

    def test_a_clean_theorem_does_not_vouch_for_another_with_the_same_last_name(self):
        log = "'A.x' does not depend on any axioms\n'x' depends on axioms: [magic]\n'_private.M.0.p' does not depend on any axioms\n"
        self.assertEqual([r["status"] for r in lc.read_axioms(log, ["A.x", "x", "p"], "M.lean")], ["PASS", "FAIL", "PASS"])
        self.assertEqual([r["status"] for r in lc.read_axioms(log, ["B.x"], "M.lean")], ["FAIL"])

    def test_hidden_gaps_are_found(self):
        gap = "theorem t : 1 = 2 := by sorry\n"
        for text in ("theorem t : 1 = 2 := sorryAx _ false\n", "def q : Char := '\"'\n" + gap, "def q : Char := '\\\"'\n" + gap,
                     'def s := r"\\"\n' + gap, 'def s := r#"a " b"#\n' + gap):
            results, _, _ = lc.run(self.write("H.lean", text), [], False, None)
            self.assertEqual(self.ids(results, "FAIL"), {"sorry"}, text)
        fine = "theorem h' (a' b' : Nat) : a' = a' := rfl\ndef c := 'x'\ndef s := r\"sorry\"\n"
        self.assertEqual(self.ids(lc.run(self.write("F.lean", fine), [], False, None)[0], "FAIL"), set())

    def test_full_names(self):
        text = ("namespace A.B\ntheorem x : True := trivial\nsection S\ntheorem y.{u} : True := trivial\nend S\nend A.B\n"
                "noncomputable section\nnamespace C\nmutual\ntheorem z : True := trivial\nend\ntheorem _root_.w : True := trivial\nend C\nend\n"
                "theorem v : True := trivial\n")
        self.assertEqual([d["full"] for d in lc.declarations(text)], ["A.B.x", "A.B.y", "C.z", "w", "v"])


@unittest.skipUnless(shutil.which("lean"), "Lean not installed")
class Compiled(unittest.TestCase):
    def test_real_lean(self):
        with tempfile.TemporaryDirectory() as d:
            good = Path(d, "Good.lean"); good.write_text(GOOD, encoding="utf-8")
            res, _, compiled = lc.run(good, [], True, Path(d))
            self.assertIsNotNone(compiled)
            self.assertEqual({r["id"] for r in compiled if r["status"] == "FAIL"}, set(), compiled)
            self.assertTrue(any(r["id"] == "axioms" and r["status"] == "PASS" for r in compiled))
            bad = Path(d, "Bad.lean"); bad.write_text("axiom magic : 1 = 2\ntheorem t : 1 = 2 := magic\n", encoding="utf-8")
            _, _, compiled = lc.run(bad, [], True, Path(d))
            self.assertIn("axioms", {r["id"] for r in compiled if r["status"] == "FAIL"})
            self.assertFalse(list(Path(d).glob(".leancheck_*")))

    def test_namespaces_and_separate_files(self):
        with tempfile.TemporaryDirectory() as d:
            Path(d, "A.lean").write_text("namespace Foo\ntheorem bar' : 1 + 1 = 2 := rfl\nprivate theorem p : True := trivial\nend Foo\n", encoding="utf-8")
            Path(d, "B.lean").write_text("theorem other (a b : Nat) : a + b = b + a := Nat.add_comm a b\n", encoding="utf-8")
            _, _, compiled = lc.run(Path(d), [], True, Path(d))
            self.assertEqual([r for r in compiled if r["status"] == "FAIL"], [])
            self.assertEqual(sum(r["id"] == "axioms" for r in compiled), 3)


if __name__ == "__main__":
    unittest.main()
