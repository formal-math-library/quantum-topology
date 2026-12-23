/-
A Fourier integral of the quotient of two quantum dilogarithms which is not zero.
-/
import Canon.Lemmas.AndersenKashaev.Strip

/-!
# The quotient of two quantum dilogarithms at `b = 1`

## Main results

* `Published3.faddeevPhiC_one_div`: the quotient `Φ_1(x + i/2) / Φ_1(x - i/2)` is
  `1 / (1 + exp (2πx))`.
* `Published3.integral_logistic_ne_zero`: its integral against `exp (πx)` is not zero.
-/

open Complex MeasureTheory
open scoped Real

namespace Published3

/-- At `b = 1` the quotient of the values at `x + i/2` and `x - i/2` is `1 / (1 + exp (2πx))`. -/
theorem faddeevPhiC_one_div (x : ℝ) :
    faddeevPhiC 1 (x + I / 2) / faddeevPhiC 1 (x - I / 2) = (1 + exp (2 * π * x))⁻¹ := by
  have h := (AndersenKashaev.faddeevPhiC_sub_half (b := 1) (z := x) (by simp)).1 (by simp)
  have h0 : faddeevPhiC 1 ((x : ℂ) + I / 2) ≠ 0 := by
    rw [AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog (by simp)
      (by simp [AndersenKashaev.width, abs_of_pos]; norm_num)]
    exact exp_ne_zero _
  rw [show (1 : ℂ) / 2 * I = I / 2 by ring, mul_one] at h
  rw [h, div_mul_cancel_right₀ h0]

/-- The integral of `exp (πx) / (1 + exp (2πx))` over the line is not zero. -/
theorem integral_logistic_ne_zero :
    ∫ x : ℝ, (1 + exp (2 * π * x))⁻¹ * exp (π * x) ≠ 0 := by
  have he : ∀ x : ℝ, (1 + exp (2 * π * x))⁻¹ * exp (π * x) =
      (((1 + Real.exp (2 * π * x))⁻¹ * Real.exp (π * x) : ℝ) : ℂ) := fun x => by push_cast; rfl
  simp only [he, integral_complex_ofReal, ne_eq, ofReal_eq_zero]
  have hpos : ∀ x : ℝ, 0 < (1 + Real.exp (2 * π * x))⁻¹ * Real.exp (π * x) := fun x => by positivity
  have hint : Integrable fun x : ℝ => (1 + Real.exp (2 * π * x))⁻¹ * Real.exp (π * x) := by
    refine (StateIntegral.integrable_exp_neg_mul_abs Real.pi_pos).mono'
      (by fun_prop (disch := intros; positivity)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hpos x).le, inv_mul_le_iff₀ (by positivity), add_mul, one_mul,
      ← Real.exp_add]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
    · rw [abs_of_nonpos h]
      refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
  refine ((integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hint).2 ?_).ne'
  rw [show Function.support (fun x : ℝ => (1 + Real.exp (2 * π * x))⁻¹ * Real.exp (π * x)) =
    Set.univ from Set.eq_univ_of_forall fun x => (hpos x).ne']
  simp

end Published3
