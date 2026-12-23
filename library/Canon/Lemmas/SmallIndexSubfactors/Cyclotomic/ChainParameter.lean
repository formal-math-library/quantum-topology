import Canon.Lemmas.PrincipalGraph.GapArithmetic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Chain weights in the parameter `q`

For `d > 2` there is `q > 1` with `d = q + q⁻¹`, and the Chebyshev values at `d` are then the
quotients `(q ^ (k + 1) - q ^ (-k - 1)) / (q - q⁻¹)`.

## Main results

* `SmallIndexSubfactors.exists_eq_add_inv_self`, `SmallIndexSubfactors.pow_mul_cheb`.
-/

open GapArithmetic

namespace SmallIndexSubfactors

/-- A number above two is `q + q⁻¹` with `q > 1`. -/
theorem exists_eq_add_inv_self {d : ℝ} (hd : 2 < d) : ∃ q : ℝ, 1 < q ∧ d = q + q⁻¹ := by
  have h0 : 0 < d ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt h0.le
  refine ⟨(d + √(d ^ 2 - 4)) / 2, by linarith [Real.sqrt_nonneg (d ^ 2 - 4)], ?_⟩
  have : 0 < (d + √(d ^ 2 - 4)) / 2 := by linarith [Real.sqrt_nonneg (d ^ 2 - 4)]
  field_simp
  linear_combination -hs

/-- The chain weights in the parameter `q`. -/
theorem pow_mul_cheb {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    q ^ (k + 1) * ((q - q⁻¹) * cheb (q + q⁻¹) k) = (q ^ 2) ^ (k + 1) - 1 := by
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  suffices ∀ k, q ^ (k + 1) * ((q - q⁻¹) * cheb (q + q⁻¹) k) = (q ^ 2) ^ (k + 1) - 1 ∧
      q ^ (k + 2) * ((q - q⁻¹) * cheb (q + q⁻¹) (k + 1)) = (q ^ 2) ^ (k + 2) - 1 from (this k).1
  intro k
  induction k with
  | zero =>
    rw [cheb_zero, cheb_one]
    constructor <;> field_simp <;> ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [cheb_add_two]
    simp only [pow_succ] at ih ⊢
    linear_combination (q * (q + q⁻¹)) * ih.2 - q * q * ih.1 + ((q * q) ^ k * q ^ 4 - 1) * hqq

end SmallIndexSubfactors
