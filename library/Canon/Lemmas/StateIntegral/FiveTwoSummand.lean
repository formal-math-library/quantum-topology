import Canon.StateIntegral.Basic

/-!
# The summand of the knot 5₂ in closed form

The summand `g_k(x; q)` for `(A, B) = (2, 3)` and a natural number `k`.
-/

open Finset

namespace StateIntegral

/-- For `(A, B) = (2, 3)` and `n ≥ 0` the summand is `q^(n(n+1)) x^(2n) / ∏ (1 - q^j x)^3`. -/
theorem summand_two_three_natCast (x q : ℂ) (n : ℕ) :
    summand 2 3 x q n =
      q ^ (n * (n + 1)) * x ^ (2 * n) / ∏ j ∈ Icc 1 n, (1 - q ^ j * x) ^ 3 := by
  induction n with
  | zero => simp [summand]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← div_div, mul_comm (n + 1) (n + 1 + 1)]
    have hs : summand 2 3 x q (n + 1 : ℕ) =
        summand 2 3 x q n * gluingFunction 2 3 (x * q ^ (n + 1)) := by
      simp only [summand, prod_range_succ]
      norm_cast
    rw [hs, ih, gluingFunction, mul_comm x (q ^ (n + 1))]
    ring

end StateIntegral
