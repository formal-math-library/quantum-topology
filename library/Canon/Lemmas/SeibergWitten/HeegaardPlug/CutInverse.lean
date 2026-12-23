/-
A smooth function between zero and the inverse.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The inverse, cut off at zero

The points of the unit sphere of `ℂ²` have coordinates with `|z|² + |w|² = 1`. For `x + y = 1` the
numbers `cutInv x * x` and `cutInv y * y` have the sum one, too.

## Main definitions

* `SeibergWitten.HeegaardPlug.cutInv`: zero for `x ≤ 3 / 8`, and the inverse for `5 / 8 ≤ x`.
* `SeibergWitten.HeegaardPlug.cutPrim`: the primitive of `cutInv`.
* `SeibergWitten.HeegaardPlug.cutLog`: the primitive of `x⁻¹ - cutInv x`.
-/

open Real Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {T x y : ℝ}

/-- The inverse of `x`, cut off for `x ≤ 3 / 8`. -/
def cutInv (x : ℝ) : ℝ := smoothTransition (4 * x - 3 / 2) / x

theorem cutInv_of_le (hx : x ≤ 3 / 8) : cutInv x = 0 := by
  rw [cutInv, smoothTransition.zero_of_nonpos (by linarith), zero_div]

theorem cutInv_of_ge (hx : 5 / 8 ≤ x) : cutInv x = x⁻¹ := by
  rw [cutInv, smoothTransition.one_of_one_le (by linarith), one_div]

theorem cutInv_nonneg (x : ℝ) : 0 ≤ cutInv x := by
  rcases le_total x (3 / 8) with h | h
  · exact (cutInv_of_le h).ge
  · exact div_nonneg (smoothTransition.nonneg _) (by linarith)

theorem cutInv_mul_add (h : x + y = 1) : cutInv x * x + cutInv y * y = 1 := by
  have h1 (x : ℝ) : cutInv x * x = smoothTransition (4 * x - 3 / 2) := by
    rcases eq_or_ne x 0 with rfl | h
    · rw [mul_zero, smoothTransition.zero_of_nonpos (by norm_num)]
    · rw [cutInv, div_mul_cancel₀ _ h]
  have h2 := smoothTransition.pos_denom (4 * x - 3 / 2)
  rw [h1, h1, smoothTransition, smoothTransition,
    show 1 - (4 * y - 3 / 2) = 4 * x - 3 / 2 by linarith,
    show 1 - (4 * x - 3 / 2) = 4 * y - 3 / 2 by linarith] at *
  rw [add_comm (expNegInvGlue (4 * y - 3 / 2)), ← add_div, div_self h2.ne']

theorem contDiff_cutInv : ContDiff ℝ ∞ cutInv := contDiff_iff_contDiffAt.2 fun x => by
  rcases lt_or_ge x (3 / 8) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using cutInv_of_le hy.le
  · exact (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div contDiffAt_id
        (ne_of_gt (lt_of_lt_of_le (by norm_num) h))

/-- The area of the plane spanned by the frame of the ellipsoid of `T`, before it is scaled. -/
def frameArea (T x y : ℝ) : ℝ := cutInv y * y ^ 2 + T * (cutInv x * x ^ 2)

theorem frameArea_pos (hT : 0 < T) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) :
    0 < frameArea T x y := by
  have h1 := cutInv_mul_add h
  have h2 := mul_nonneg (cutInv_nonneg x) hx
  have h3 : frameArea T x y = cutInv y * y * y + T * (cutInv x * x * x) := by
    rw [frameArea]
    ring
  rw [h3]
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h4, zero_add] at h1
    rw [← h4, h1, zero_mul, mul_zero, add_zero, one_mul]
    exact hy.lt_of_ne fun h5 => zero_ne_one (α := ℝ) (by rwa [← h5, mul_zero] at h1)
  · have h5 : 0 < x := hx.lt_of_ne fun h5 => lt_irrefl (0 : ℝ) (by rwa [← h5, mul_zero] at h4)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (cutInv_nonneg y) hy) hy) (by positivity)

/-- The primitive of `cutInv`. -/
def cutPrim (x : ℝ) : ℝ := ∫ s in 0..x, cutInv s

theorem hasDerivAt_cutPrim (x : ℝ) : HasDerivAt cutPrim (cutInv x) x :=
  (contDiff_cutInv.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_cutPrim : ContDiff ℝ ∞ cutPrim := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_cutPrim x).differentiableAt, ?_⟩
  rw [funext fun x => (hasDerivAt_cutPrim x).deriv]
  exact contDiff_cutInv

theorem cutPrim_of_le (hx : x ≤ 3 / 8) : cutPrim x = 0 :=
  (intervalIntegral.integral_congr (g := fun _ => 0) fun _ hs =>
    cutInv_of_le (hs.2.trans (sup_le (by norm_num) hx))).trans intervalIntegral.integral_zero

theorem cutPrim_nonneg (hx : 0 ≤ x) : 0 ≤ cutPrim x :=
  intervalIntegral.integral_nonneg hx fun s _ => cutInv_nonneg s

/-- The primitive of `x⁻¹ - cutInv x`. -/
def cutLog (x : ℝ) : ℝ := log x + cutPrim 1 - cutPrim x

theorem hasDerivAt_cutLog (hx : x ≠ 0) : HasDerivAt cutLog (x⁻¹ - cutInv x) x :=
  ((hasDerivAt_log hx).add_const _).sub (hasDerivAt_cutPrim x)

theorem contDiffAt_cutLog (hx : x ≠ 0) : ContDiffAt ℝ ∞ cutLog x :=
  ((contDiffAt_log.2 hx).add contDiffAt_const).sub contDiff_cutPrim.contDiffAt

theorem cutLog_of_ge (hx : 5 / 8 ≤ x) : cutLog x = 0 := by
  have h1 (x : ℝ) : IntervalIntegrable cutInv MeasureTheory.volume 0 x :=
    contDiff_cutInv.continuous.intervalIntegrable 0 x
  have h2 : cutPrim x - cutPrim 1 = ∫ s in 1..x, s⁻¹ :=
    (intervalIntegral.integral_interval_sub_left (h1 x) (h1 1)).trans
      (intervalIntegral.integral_congr fun _ hs =>
        cutInv_of_ge ((le_inf (by norm_num) hx).trans hs.1))
  rw [integral_inv_of_pos one_pos (by linarith), div_one] at h2
  rw [cutLog]
  linarith

end SeibergWitten.HeegaardPlug
