import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting off a disc coordinate

A smooth map of the plane into a disc that is the identity near the centre, used to turn a tube
into a map defined on all of the plane.

## Main definitions

* `Canon.discCutoff`: nothing is changed up to half the radius, and the image lies inside it.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The disc coordinate cut off: nothing is changed up to the radius `ρ / 2`, and from the radius
`ρ` on it is zero. -/
def discCutoff (ρ : ℝ) (ζ : ℂ) : ℂ :=
  Real.smoothTransition ((ρ ^ 2 - ‖ζ‖ ^ 2) / (3 * ρ ^ 2 / 4)) • ζ

/-- The cut-off disc coordinate is smooth. -/
lemma contDiff_discCutoff (ρ : ℝ) : ContDiff ℝ ∞ (discCutoff ρ) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)).smul contDiff_id

/-- Up to half the radius the cut-off changes nothing. -/
lemma discCutoff_of_le {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ} (h : ‖ζ‖ ≤ ρ / 2) : discCutoff ρ ζ = ζ := by
  rw [discCutoff, Real.smoothTransition.one_of_one_le, one_smul]
  rw [one_le_div (by positivity)]
  nlinarith [norm_nonneg ζ]

/-- The cut-off disc coordinate stays inside the radius. -/
lemma norm_discCutoff_lt {ρ : ℝ} (hρ : 0 < ρ) (ζ : ℂ) : ‖discCutoff ρ ζ‖ < ρ := by
  rcases lt_or_ge ‖ζ‖ ρ with h | h
  · rw [discCutoff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
      _ < ρ := by rwa [one_mul]
  · rw [discCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)), zero_smul, norm_zero]
    exact hρ

end Canon

end
