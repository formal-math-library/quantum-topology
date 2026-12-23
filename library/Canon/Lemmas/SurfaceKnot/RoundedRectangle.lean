/-
The profile of the standard unknotted arc for twist spinning.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A rounded rectangle

Two smooth functions that round the corners of a rectangle: `xProfile` runs over `[-3, 3]`,
agrees with `2 p` for `p² ≤ 1/2` and is constant near `±1`; `zWeight` is `2` for small arguments
and `2 / √u` for `u ≥ 3/5`, so that `q * zWeight (q²)` is constant near `q = ±1`.

## Main definitions

* `SurfaceKnot.RoundedRectangle.xProfile`, `SurfaceKnot.RoundedRectangle.zWeight`.
-/

noncomputable section

namespace SurfaceKnot.RoundedRectangle

open Real Filter
open scoped Topology ContDiff

/-- The cut-off between `a` and `b`. -/
def cutOff (a b u : ℝ) : ℝ := smoothTransition ((u - a) / (b - a))

/-- A function `u ↦ w u / √u` made smooth by a cut-off vanishing near `0`. -/
def cutInvSqrt (a b u : ℝ) : ℝ := cutOff a b u * (√u)⁻¹

/-- The cut-off is smooth. -/
theorem contDiff_cutOff (a b : ℝ) : ContDiff ℝ ∞ (cutOff a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The cut-off is `0` below `a`. -/
theorem cutOff_eq_zero {a b u : ℝ} (hab : a < b) (hu : u ≤ a) : cutOff a b u = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The cut-off is `1` above `b`. -/
theorem cutOff_eq_one {a b u : ℝ} (hab : a < b) (hu : b ≤ u) : cutOff a b u = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- The cut-off is less than `1` below `b`. -/
theorem cutOff_lt_one {a b u : ℝ} (hab : a < b) (hu : u < b) : cutOff a b u < 1 :=
  smoothTransition.lt_one_of_lt_one (by rw [div_lt_iff₀ (by linarith)]; linarith)

/-- The cut-off increases. -/
theorem cutOff_deriv_nonneg {a b u : ℝ} (hab : a < b) : 0 ≤ deriv (cutOff a b) u :=
  Monotone.deriv_nonneg fun s t hst => smoothTransition.monotone (by
    rw [div_le_div_iff_of_pos_right (by linarith)]; linarith)

/-- The cut-off inverse square root is smooth. -/
theorem contDiff_cutInvSqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (cutInvSqrt a b) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge u a with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with s hs
    simp [cutInvSqrt, cutOff_eq_zero hab hs.le]
  · exact (contDiff_cutOff a b).contDiffAt.mul
      ((contDiffAt_id.sqrt (by simp; linarith)).inv (sqrt_pos.2 (by simp; linarith)).ne')

/-- The factor of the horizontal profile. -/
def xWeight (u : ℝ) : ℝ := 2 * (1 - cutOff (1 / 2) (9 / 10) u) + 3 * cutInvSqrt (1 / 2) (9 / 10) u

/-- The horizontal profile: `2 p` in the middle, `±3` near `±1`. -/
def xProfile (p : ℝ) : ℝ := p * xWeight (p ^ 2)

/-- The factor of the vertical profile: `2` near `0` and `2 / √u` from `3/5` on. -/
def zWeight (u : ℝ) : ℝ :=
  2 * (1 - cutOff (3 / 10) (3 / 5) u) + 2 * cutInvSqrt (3 / 10) (3 / 5) u

/-- The horizontal factor is smooth. -/
theorem contDiff_xWeight : ContDiff ℝ ∞ xWeight :=
  ((contDiff_const.sub (contDiff_cutOff _ _)).const_smul (2 : ℝ)).add
    ((contDiff_cutInvSqrt (by norm_num) (by norm_num)).const_smul (3 : ℝ))

/-- The horizontal profile is smooth. -/
theorem contDiff_xProfile : ContDiff ℝ ∞ xProfile :=
  contDiff_id.mul (contDiff_xWeight.comp (contDiff_id.pow 2))

/-- The vertical factor is smooth. -/
theorem contDiff_zWeight : ContDiff ℝ ∞ zWeight :=
  ((contDiff_const.sub (contDiff_cutOff _ _)).const_smul (2 : ℝ)).add
    ((contDiff_cutInvSqrt (by norm_num) (by norm_num)).const_smul (2 : ℝ))

/-- The horizontal profile is odd. -/
theorem xProfile_neg (p : ℝ) : xProfile (-p) = -xProfile p := by
  simp [xProfile]

/-- In the middle the horizontal profile is linear. -/
theorem xProfile_of_sq_le {p : ℝ} (h : p ^ 2 ≤ 1 / 2) : xProfile p = 2 * p := by
  rw [xProfile, xWeight, cutInvSqrt, cutOff_eq_zero (by norm_num) h]
  ring

/-- Near the ends the horizontal profile is constant. -/
theorem xProfile_of_le {p : ℝ} (h0 : 0 ≤ p) (h : 9 / 10 ≤ p ^ 2) : xProfile p = 3 := by
  rw [xProfile, xWeight, cutInvSqrt, cutOff_eq_one (by norm_num) h, sqrt_sq h0]
  have : p ≠ 0 := fun e => by rw [e] at h; norm_num at h
  field_simp
  ring

/-- The vertical factor near `0`. -/
theorem zWeight_of_le {u : ℝ} (h : u ≤ 3 / 10) : zWeight u = 2 := by
  rw [zWeight, cutInvSqrt, cutOff_eq_zero (by norm_num) h]
  ring

/-- The vertical factor from `3/5` on. -/
theorem mul_zWeight_of_le {q : ℝ} (h0 : 0 ≤ q) (h : 3 / 5 ≤ q ^ 2) : q * zWeight (q ^ 2) = 2 := by
  rw [zWeight, cutInvSqrt, cutOff_eq_one (by norm_num) h, sqrt_sq h0]
  have : q ≠ 0 := fun e => by rw [e] at h; norm_num at h
  field_simp
  ring

/-- The vertical factor is positive. -/
theorem zWeight_pos (u : ℝ) : 0 < zWeight u := by
  rcases le_or_gt (3 / 5) u with h | h
  · rw [zWeight, cutInvSqrt, cutOff_eq_one (by norm_num) h]
    have := inv_pos.2 (sqrt_pos.2 (show 0 < u by linarith))
    linarith
  · have h1 : cutOff (3 / 10) (3 / 5) u < 1 := cutOff_lt_one (by norm_num) h
    have h2 : 0 ≤ cutInvSqrt (3 / 10) (3 / 5) u :=
      mul_nonneg (smoothTransition.nonneg _) (inv_nonneg.2 (sqrt_nonneg u))
    rw [zWeight]
    linarith

/-- Outside the middle third of the window the horizontal profile is at least `1`. -/
theorem one_le_xProfile {p : ℝ} (hp : 1 / 2 ≤ p) : 1 ≤ xProfile p := by
  rw [xProfile, xWeight, cutInvSqrt, sqrt_sq (by linarith)]
  have h1 : cutOff (1 / 2) (9 / 10) (p ^ 2) ≤ 1 := smoothTransition.le_one _
  have h2 : 0 ≤ cutOff (1 / 2) (9 / 10) (p ^ 2) := smoothTransition.nonneg _
  generalize cutOff (1 / 2) (9 / 10) (p ^ 2) = w at h1 h2
  have e : p * (2 * (1 - w) + 3 * (w * p⁻¹)) = 2 * p * (1 - w) + 3 * w := by
    have : p ≠ 0 := by linarith
    field_simp
  rw [e]
  nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith) (show 0 ≤ 1 - w by linarith)]

/-- The horizontal profile increases strictly until it becomes constant. -/
theorem deriv_xProfile_pos {p : ℝ} (h : p ^ 2 < 9 / 10) : 0 < deriv xProfile p := by
  by_cases hp : p ^ 2 < 1 / 2
  · have e : xProfile =ᶠ[𝓝 p] fun s => 2 * s := by
      filter_upwards [(continuous_pow 2).continuousAt.eventually_lt continuousAt_const hp] with s hs
      exact xProfile_of_sq_le hs.le
    rw [e.deriv_eq, ((hasDerivAt_id' p).const_mul 2).deriv]
    norm_num
  · rw [not_lt] at hp
    have hu : (0 : ℝ) < p ^ 2 := by linarith
    have hw := ((contDiff_cutOff (1 / 2) (9 / 10)).differentiable (by simp) (p ^ 2)).hasDerivAt
    have hs := ((hasDerivAt_id' (p ^ 2)).sqrt hu.ne').inv (sqrt_pos.2 hu).ne'
    have hX : HasDerivAt xWeight _ (p ^ 2) :=
      ((hw.const_sub 1).const_mul 2).add ((hw.mul hs).const_mul 3)
    have hP := (hasDerivAt_id' p).mul (hX.comp_of_eq p (hasDerivAt_pow 2 p) rfl)
    rw [show deriv xProfile p = _ from hP.deriv]
    have h1 := cutOff_lt_one (a := (1 / 2 : ℝ)) (b := 9 / 10) (by norm_num) h
    have h2 := cutOff_deriv_nonneg (a := (1 / 2 : ℝ)) (b := 9 / 10) (u := p ^ 2) (by norm_num)
    have hr : √(p ^ 2) = |p| := sqrt_sq_eq_abs p
    simp only [Function.comp_apply, xWeight, cutInvSqrt, Pi.inv_apply, hr]
    generalize cutOff (1 / 2) (9 / 10) (p ^ 2) = w at h1
    generalize deriv (cutOff (1 / 2) (9 / 10)) (p ^ 2) = d at h2
    have ha : |p| < 1 := (sq_lt_one_iff_abs_lt_one p).1 (by linarith)
    have ha0 : 0 < |p| := abs_pos.2 fun e => by rw [e] at hu; norm_num at hu
    have hsq : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
    have hd : 0 ≤ d * (2 * |p| * (3 - 2 * |p|)) :=
      mul_nonneg h2 (mul_nonneg (by linarith) (by linarith))
    have e : ∀ Y : ℝ, p * (Y * (((2 : ℕ) : ℝ) * p ^ (2 - 1))) = 2 * |p| ^ 2 * Y := fun Y => by
      rw [sq_abs]
      push_cast
      ring
    rw [e]
    field_simp
    nlinarith [mul_pos (pow_pos ha0 3) (show (0 : ℝ) < 1 - w by linarith),
      mul_nonneg (pow_nonneg ha0.le 3) hd]

/-- Two parameters with the same horizontal profile are equal, or both lie at the same constant
end. -/
theorem eq_or_flat_of_xProfile_eq {p q : ℝ} (h : xProfile p = xProfile q) :
    p = q ∨ (9 / 10 ≤ p ^ 2 ∧ 9 / 10 ≤ q ^ 2 ∧ 0 < p * q) := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 9 / 10 :=
    ⟨√(9 / 10), sqrt_pos.2 (by norm_num), sq_sqrt (by norm_num)⟩
  have hmono : StrictMonoOn xProfile (Set.Icc (-r) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_xProfile.continuous.continuousOn
      fun s hs => deriv_xProfile_pos ?_
    rw [interior_Icc] at hs
    nlinarith [hs.1, hs.2]
  have hval : ∀ s, r ≤ s → xProfile s = 3 := fun s hs =>
    xProfile_of_le (by linarith) (by nlinarith)
  have hlow : ∀ s, s ≤ -r → xProfile s = -3 := fun s hs => by
    rw [← neg_neg s, xProfile_neg, hval (-s) (by linarith)]
  have hmid : ∀ s, -r < s → s < r → -3 < xProfile s ∧ xProfile s < 3 := fun s h1 h2 => by
    refine ⟨?_, ?_⟩
    · rw [← hlow (-r) le_rfl]
      exact hmono (Set.left_mem_Icc.2 (by linarith)) ⟨h1.le, h2.le⟩ h1
    · rw [← hval r le_rfl]
      exact hmono ⟨h1.le, h2.le⟩ (Set.right_mem_Icc.2 (by linarith)) h2
  rcases le_or_gt r p with hp | hp
  · rcases le_or_gt r q with hq | hq
    · exact .inr ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [hval p hp] at h
      rcases le_or_gt q (-r) with hq' | hq'
      · rw [hlow q hq'] at h; norm_num at h
      · linarith [(hmid q hq' hq).2]
  · rcases le_or_gt p (-r) with hp' | hp'
    · rcases le_or_gt q (-r) with hq' | hq'
      · exact .inr ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rw [hlow p hp'] at h
        rcases le_or_gt r q with hq | hq
        · rw [hval q hq] at h; norm_num at h
        · linarith [(hmid q hq' hq).1]
    · have hp3 := hmid p hp' hp
      rcases le_or_gt r q with hq | hq
      · rw [hval q hq] at h; linarith [hp3.2]
      · rcases le_or_gt q (-r) with hq' | hq'
        · rw [hlow q hq'] at h; linarith [hp3.1]
        · exact .inl (hmono.injOn ⟨hp'.le, hp.le⟩ ⟨hq'.le, hq.le⟩ h)

end SurfaceKnot.RoundedRectangle

end
