/-
A smooth odd step function.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth odd step

The function `Skein.Punctured.signStep` is smooth and odd, is the identity on `[-1/2, 1/2]` and
is the sign function outside `(-1, 1)`.  It is used to turn a curve round and to make it cross
another curve with a definite slope.

## Main definitions

* `Skein.Punctured.signStep`: the smooth odd step.
-/

open scoped ContDiff Topology

noncomputable section

namespace Skein.Punctured

/-- A smooth odd function which is the identity on `[-1/2, 1/2]`, is `1` on `[1, ∞)` and `-1`
on `(-∞, -1]`, and lies strictly between `0` and its limits elsewhere. -/
def signStep (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * x) * Real.smoothTransition (2 + 2 * x) * x +
    (1 - Real.smoothTransition (2 - 2 * x) * Real.smoothTransition (2 + 2 * x)) *
      (Real.smoothTransition (2 * x) - Real.smoothTransition (-(2 * x)))

/-- The step is smooth. -/
theorem contDiff_signStep : ContDiff ℝ ∞ signStep := by
  have h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun x => Real.smoothTransition (g x) :=
    fun g hg => Real.smoothTransition.contDiff.comp hg
  have h1 := h (fun x => 2 - 2 * x) (by fun_prop)
  have h2 := h (fun x => 2 + 2 * x) (by fun_prop)
  have h3 := h (fun x => 2 * x) (by fun_prop)
  have h4 := h (fun x => -(2 * x)) (by fun_prop)
  unfold signStep
  fun_prop

/-- The step is odd. -/
theorem signStep_neg (x : ℝ) : signStep (-x) = -signStep x := by
  unfold signStep
  rw [show 2 - 2 * -x = 2 + 2 * x by ring, show 2 + 2 * -x = 2 - 2 * x by ring,
    show 2 * -x = -(2 * x) by ring, neg_neg]
  ring

/-- The step is the identity on `[-1/2, 1/2]`. -/
theorem signStep_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : signStep x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  unfold signStep
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 - 2 * x),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 + 2 * x)]
  ring

/-- The step is `1` on `[1, ∞)`. -/
theorem signStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : signStep x = 1 := by
  unfold signStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * x ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * x),
    Real.smoothTransition.zero_of_nonpos (by linarith : -(2 * x) ≤ 0)]
  ring

/-- The step is `-1` on `(-∞, -1]`. -/
theorem signStep_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : signStep x = -1 := by
  rw [← neg_neg x, signStep_neg, signStep_of_one_le (by linarith)]

/-- The step is positive on the positive reals. -/
theorem signStep_pos {x : ℝ} (hx : 0 < x) : 0 < signStep x := by
  unfold signStep
  set χ := Real.smoothTransition (2 - 2 * x) * Real.smoothTransition (2 + 2 * x) with hχ
  have hχ0 : 0 ≤ χ := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : χ ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : -(2 * x) ≤ 0), sub_zero]
  have hs : 0 < Real.smoothTransition (2 * x) := Real.smoothTransition.pos_of_pos (by linarith)
  rcases eq_or_lt_of_le hχ0 with h | h
  · rw [← h]
    simpa using hs
  · have := mul_pos h hx
    have := mul_nonneg (sub_nonneg.2 hχ1) hs.le
    linarith

/-- The step is negative on the negative reals. -/
theorem signStep_neg_of_neg {x : ℝ} (hx : x < 0) : signStep x < 0 := by
  have h := signStep_pos (neg_pos.2 hx)
  rw [signStep_neg] at h
  linarith

/-- The step vanishes at the origin. -/
theorem signStep_zero : signStep 0 = 0 := by
  rw [signStep_of_abs_le (by norm_num)]

/-- The step vanishes only at the origin. -/
theorem signStep_eq_zero_iff {x : ℝ} : signStep x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact absurd h (signStep_neg_of_neg hx).ne
    · exact hx
    · exact absurd h (signStep_pos hx).ne'
  · rintro rfl
    exact signStep_zero

/-- The step is at most `1`. -/
theorem signStep_le_one (x : ℝ) : signStep x ≤ 1 := by
  rcases le_total 1 x with hx | hx
  · rw [signStep_of_one_le hx]
  · unfold signStep
    set χ := Real.smoothTransition (2 - 2 * x) * Real.smoothTransition (2 + 2 * x) with hχ
    have hχ0 : 0 ≤ χ :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hχ1 : χ ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    have h1 : Real.smoothTransition (2 * x) - Real.smoothTransition (-(2 * x)) ≤ 1 := by
      linarith [Real.smoothTransition.le_one (2 * x), Real.smoothTransition.nonneg (-(2 * x))]
    have h2 : χ * x ≤ χ * 1 := mul_le_mul_of_nonneg_left hx hχ0
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hχ1)
    linarith

/-- The step takes its values in `[-1, 1]`. -/
theorem abs_signStep_le_one (x : ℝ) : |signStep x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, signStep_le_one x⟩
  have h := signStep_le_one (-x)
  rw [signStep_neg] at h
  linarith


end Skein.Punctured
