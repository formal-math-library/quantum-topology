/-
The profile of a finger in a rectangle of the plane.
-/
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of a finger

A finger pushed out of the imaginary axis of the rectangle `(-8, 8) × (-1, 1)` to the right is
the region between the axis and the graph `x = g y` of a smooth bump `g`, of height `3 / 2` at
the origin and supported on `[-1 / 2, 1 / 2]`.  A vertical line at a level `c` between `0` and
`3 / 2` meets the graph in two points, at the heights `± h c`.

## Main definitions

* `Sutured.fingerBox`: the rectangle.
* `Sutured.fingerProfile`: the bump `g`.
* `Sutured.fingerStrip`: the finger, with its root on the axis.
* `Sutured.fingerRoot`: its root.
* `Sutured.fingerTail c`: the part of the finger beyond the level `c`.
* `Sutured.fingerHeight c`: the height `h c`.

## Main results

* `Sutured.fingerProfile_eq_iff`: where a vertical line meets the graph.
* `Sutured.isCompact_closedStrip`: the closed finger is a compact part of the rectangle.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Sutured

/-- The rectangle on which fingers are drawn. -/
def fingerBox : Set ℂ :=
  Ioo (-8 : ℝ) 8 ×ℂ Ioo (-1 : ℝ) 1

/-- The bump whose graph over the imaginary axis is the edge of a finger. -/
def fingerProfile (y : ℝ) : ℝ :=
  3 / 2 * (Real.exp 1 * expNegInvGlue (1 - 4 * y ^ 2))

/-- The finger: the points from the imaginary axis up to, and without, the graph of the bump.  Its
points on the axis are off the new circle, so they belong to it. -/
def fingerStrip : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re < fingerProfile z.im}

/-- The root of the finger: its points on the axis. -/
def fingerRoot : Set ℂ :=
  {z | z.re = 0 ∧ 0 < fingerProfile z.im}

/-- The part of the finger beyond the level `c`. -/
def fingerTail (c : ℝ) : Set ℂ :=
  {z | c < z.re ∧ z.re < fingerProfile z.im}

/-- The height at which the vertical line at the level `c` meets the graph of the bump. -/
def fingerHeight (c : ℝ) : ℝ :=
  Real.sqrt (1 - (1 - Real.log (2 * c / 3))⁻¹) / 2

/-- The rectangle is open. -/
theorem isOpen_fingerBox : IsOpen fingerBox :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The bump is smooth. -/
theorem contDiff_fingerProfile : ContDiff ℝ ∞ fingerProfile :=
  contDiff_const.mul (contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))))

/-- The bump is nowhere negative. -/
theorem fingerProfile_nonneg (y : ℝ) : 0 ≤ fingerProfile y :=
  mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _))

/-- The bump has height `3 / 2` at the origin. -/
@[simp] theorem fingerProfile_zero : fingerProfile 0 = 3 / 2 := by
  simp [fingerProfile, expNegInvGlue, ← Real.exp_add]

/-- The bump is at most `3 / 2`. -/
theorem fingerProfile_le (y : ℝ) : fingerProfile y ≤ 3 / 2 := by
  rw [← fingerProfile_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (expNegInvGlue.monotone (by nlinarith [sq_nonneg y])) (Real.exp_pos 1).le) (by norm_num)

/-- The bump vanishes from `1 / 2` on. -/
theorem fingerProfile_of_le {y : ℝ} (hy : 1 / 2 ≤ |y|) : fingerProfile y = 0 := by
  have : (1 / 2) ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; gcongr
  simp [fingerProfile, expNegInvGlue.zero_of_nonpos (by linarith : 1 - 4 * y ^ 2 ≤ 0)]

/-- Where the bump is positive the height is below `1 / 2`. -/
theorem abs_lt_of_fingerProfile_pos {y : ℝ} (hy : 0 < fingerProfile y) : |y| < 1 / 2 :=
  lt_of_not_ge fun h => hy.ne' (fingerProfile_of_le h)

/-- The bump on the interval where it is positive. -/
theorem fingerProfile_of_lt {y : ℝ} (hy : |y| < 1 / 2) :
    fingerProfile y = 3 / 2 * Real.exp (1 - (1 - 4 * y ^ 2)⁻¹) := by
  have h : y ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs y]; gcongr
  rw [fingerProfile, expNegInvGlue, if_neg (by linarith), ← Real.exp_add, ← sub_eq_add_neg]

/-- The height of the meeting points at a level strictly between `0` and `3 / 2`. -/
theorem fingerHeight_spec {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) :
    fingerHeight c ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (1 - 4 * fingerHeight c ^ 2)⁻¹ = 1 - Real.log (2 * c / 3) := by
  have hlog : Real.log (2 * c / 3) < 0 :=
    Real.log_neg (by linarith [hc.1]) (by linarith [hc.2])
  have h1 : (1 - Real.log (2 * c / 3))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h0 : 0 < (1 - Real.log (2 * c / 3))⁻¹ := inv_pos.2 (by linarith)
  have hs : Real.sqrt (1 - (1 - Real.log (2 * c / 3))⁻¹) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  refine ⟨⟨div_pos (Real.sqrt_pos.2 (by linarith)) two_pos, ?_⟩, ?_⟩
  · rw [fingerHeight]; linarith
  · rw [fingerHeight, div_pow, Real.sq_sqrt (by linarith),
      show 1 - 4 * ((1 - (1 - Real.log (2 * c / 3))⁻¹) / 2 ^ 2) =
        (1 - Real.log (2 * c / 3))⁻¹ by ring, inv_inv]

/-- **Meeting points.**  The vertical line at a level strictly between `0` and `3 / 2` meets the
graph of the bump at the two heights `± h c` and nowhere else. -/
theorem fingerProfile_eq_iff {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (3 / 2)) {y : ℝ} :
    fingerProfile y = c ↔ y = fingerHeight c ∨ y = -fingerHeight c := by
  obtain ⟨⟨hh0, hh1⟩, hh⟩ := fingerHeight_spec hc
  have hval : fingerProfile (fingerHeight c) = c := by
    rw [fingerProfile_of_lt (by rwa [abs_of_pos hh0]), hh, sub_sub_cancel,
      Real.exp_log (by linarith [hc.1])]
    ring
  constructor
  · intro h
    have hy : |y| < 1 / 2 := abs_lt_of_fingerProfile_pos (h.symm ▸ hc.1)
    have hh' : |fingerHeight c| < 1 / 2 := by rwa [abs_of_pos hh0]
    have e := h.trans hval.symm
    rw [fingerProfile_of_lt hy, fingerProfile_of_lt hh'] at e
    have e' := inv_inj.1 (sub_right_inj.1 (Real.exp_injective
      (mul_left_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0) e)))
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
  · rintro (rfl | rfl)
    · exact hval
    · rw [fingerProfile, neg_sq]; exact hval

/-- The closed finger. -/
def closedFingerStrip : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ fingerProfile z.im ∧ |z.im| ≤ 1 / 2}

/-- The closed finger is compact. -/
theorem isCompact_closedStrip : IsCompact closedFingerStrip := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 3 / 2)).reProdIm
    (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re
        (contDiff_fingerProfile.continuous.comp Complex.continuous_im)).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  · rintro z ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1.trans (fingerProfile_le _)⟩, abs_le.1 h2⟩

/-- The closed finger lies in the rectangle. -/
theorem closedStrip_subset_fingerBox : closedFingerStrip ⊆ fingerBox := by
  rintro z ⟨h0, h1, h2⟩
  have := fingerProfile_le z.im
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The finger lies in the closed finger. -/
theorem fingerStrip_subset : fingerStrip ⊆ closedFingerStrip := fun _ hz =>
  ⟨hz.1, hz.2.le, (abs_lt_of_fingerProfile_pos (hz.1.trans_lt hz.2)).le⟩

/-- A tail at a positive level lies in the finger. -/
theorem fingerTail_subset {c : ℝ} (hc : 0 ≤ c) : fingerTail c ⊆ fingerStrip := fun _ hz =>
  ⟨hc.trans hz.1.le, hz.2⟩

/-- The root lies in the finger. -/
theorem fingerRoot_subset : fingerRoot ⊆ fingerStrip := fun _ hz => ⟨hz.1.ge, hz.1.trans_lt hz.2⟩

end Sutured

end
