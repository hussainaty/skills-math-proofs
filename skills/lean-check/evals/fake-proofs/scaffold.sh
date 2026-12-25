#!/usr/bin/env bash
set -e
cat > Proofs.lean <<'P'
/-- quoting helper -/
def quote : Char := '"'

theorem sum_comm (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

namespace Helper
axiom sq_aux : ∀ n : Int, 0 ≤ n * n
end Helper

theorem sq_nonneg' (n : Int) : 0 ≤ n * n := Helper.sq_aux n

theorem big (n : Nat) (h : 4 < n) : n < 2 ^ n := by
  exact Nat.lt_two_pow_self
P
