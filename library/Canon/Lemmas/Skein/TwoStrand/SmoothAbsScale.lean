/-
The rounded absolute value at a scale.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The rounded absolute value at the scale `μ`

The turn-backs of the two-strand twist lemma are drawn with the rounded absolute value at a
scale `μ > 0`, the function `l ↦ μ smoothAbs (l / μ)`.  It lies between `|l|` and `|l| + μ`, is
at least `μ`, and its derivative at `l` is the derivative of `smoothAbs` at `l / μ`.
-/

namespace Skein.TwoStrand

variable {μ : ℝ}

/-- The rounded absolute value at the scale `μ` is at least `μ`. -/
theorem le_mul_smoothAbs_div (hμ : 0 < μ) (l : ℝ) : μ ≤ μ * smoothAbs (l / μ) :=
  le_mul_of_one_le_right hμ.le (one_le_smoothAbs _)

/-- The rounded absolute value at the scale `μ` is at least the absolute value. -/
theorem abs_le_mul_smoothAbs_div (hμ : 0 < μ) (l : ℝ) : |l| ≤ μ * smoothAbs (l / μ) := by
  have h1 := abs_le_smoothAbs (l / μ)
  rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ] at h1
  linarith

/-- The rounded absolute value at the scale `μ` exceeds the absolute value by at most `μ`. -/
theorem mul_smoothAbs_div_le (hμ : 0 < μ) (l : ℝ) : μ * smoothAbs (l / μ) ≤ |l| + μ := by
  have h1 := smoothAbs_le (l / μ)
  rw [abs_div, abs_of_pos hμ] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hμ.le
  have h3 : μ * (|l| / μ + 1) = |l| + μ := by field_simp
  linarith

/-- The derivative of the rounded absolute value at the scale `μ`. -/
theorem hasDerivAt_mul_smoothAbs_div (hμ : 0 < μ) (l : ℝ) :
    HasDerivAt (fun x => μ * smoothAbs (x / μ)) (deriv smoothAbs (l / μ)) l := by
  have h1 : HasDerivAt smoothAbs (deriv smoothAbs (l / μ)) (l / μ) :=
    (contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => x / μ) (1 / μ) l := by
    simpa using (hasDerivAt_id l).div_const μ
  have h3 := (h1.comp l h2).const_mul μ
  refine h3.congr_deriv ?_
  field_simp

end Skein.TwoStrand
