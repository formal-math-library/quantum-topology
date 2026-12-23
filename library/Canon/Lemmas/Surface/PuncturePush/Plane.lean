/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pushing a strip off a point

In the coordinates `(x, s)` of the plane, `x` along the lines `s = const`, the maps
`push t (x, s) = (x - t b(s) ν(x) (x - 1) / 2, s)` move every point along its line.  Here
`ν = 1` for `x ≤ 1` and `ν = 0` for `x ≥ 2`, and `b(0) = 1`, `b(s) = 0` for `|s| ≥ 1 / 2`, so the
maps are the identity where `x ≥ 2` or `|s| ≥ 1 / 2`.  For `t` in `[0, 1]` they are injective
with invertible differential, `push 0` is the identity, and `push 1` sends no point with `x > 0`
to the point `(1 / 4, 0)`: the strip `0 < x` is pushed off this point, to the right.

Read through a parametrisation of a cone at a puncture of a surface, by the distance `x` to the
puncture along the rays `s = const` from it, these maps push the surface off a point of the cone
without moving anything near the boundary.

## Main definitions

* `Surface.PuncturePush.profile β x`: the first coordinate of the image.
* `Surface.PuncturePush.push t`: the maps.

## Main statements

* `Surface.PuncturePush.contDiff_push`: smoothness in `t` and the point together.
* `Surface.PuncturePush.push_injective`, `Surface.PuncturePush.bijective_fderiv_push`: the maps
  are injective with invertible differential for `t` in `[0, 1]`.
* `Surface.PuncturePush.push_mem_rect`: they preserve the rectangle `(0, 3) × (-1, 1)`.
* `Surface.PuncturePush.push_one_ne`: the last one misses the point `(1 / 4, 0)`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Surface.PuncturePush

/-- The profile of the push along a line: `x - β ν(x) (x - 1) / 2`, where `ν` is the smooth
transition from `1` on `x ≤ 1` to `0` on `x ≥ 2` and `β` is the strength of the push. -/
def profile (β x : ℝ) : ℝ :=
  x - β * Real.smoothTransition (2 - x) * ((x - 1) / 2)

/-- The push of the plane along the lines `s = const`, with strength `t b(s)`, where `b` is a
smooth bump with `b(0) = 1` which vanishes for `|s| ≥ 1 / 2`. -/
def push (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (profile (t * Real.smoothTransition (1 - 4 * y.2 ^ 2)) y.1, y.2)

/-- With strength zero the profile is the identity. -/
theorem profile_zero (x : ℝ) : profile 0 x = x := by
  simp [profile]

/-- The profile is the identity from `x = 2` on. -/
theorem profile_of_two_le (β : ℝ) {x : ℝ} (hx : 2 ≤ x) : profile β x = x := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (show 2 - x ≤ 0 by linarith)]

/-- The profile increases at least with slope `1 / 2`, for a strength in `[0, 1]`. -/
theorem half_le_profile_sub {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {x x' : ℝ} (h : x ≤ x') :
    (x' - x) / 2 ≤ profile β x' - profile β x := by
  have hν : Real.smoothTransition (2 - x') ≤ Real.smoothTransition (2 - x) :=
    Real.smoothTransition.monotone (by linarith)
  have hν0 := Real.smoothTransition.nonneg (2 - x')
  have hν1 := Real.smoothTransition.le_one (2 - x')
  have hν0' := Real.smoothTransition.nonneg (2 - x)
  have hν1' := Real.smoothTransition.le_one (2 - x)
  -- the bracket `ν(x') (x' - 1) - ν(x) (x - 1)` is at most `x' - x`
  have key : Real.smoothTransition (2 - x') * (x' - 1) - Real.smoothTransition (2 - x) * (x - 1)
      ≤ x' - x := by
    rcases le_or_gt 1 x with hx | hx
    · nlinarith [mul_nonneg (sub_nonneg.2 hν) (sub_nonneg.2 hx),
        mul_nonneg (sub_nonneg.2 hν1) (sub_nonneg.2 h)]
    · have e1 : Real.smoothTransition (2 - x) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [e1]
      rcases le_or_gt x' 1 with hx' | hx'
      · have e2 : Real.smoothTransition (2 - x') = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        rw [e2]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hν1) (sub_nonneg.2 hx'.le)]
  unfold profile
  nlinarith [mul_le_mul_of_nonneg_left key h0, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

/-- The profile is strictly increasing, for a strength in `[0, 1]`. -/
theorem profile_strictMono {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : StrictMono (profile β) := by
  intro x x' h
  have := half_le_profile_sub h0 h1 h.le
  linarith

/-- The strength of the push at a point lies in `[0, 1]` for `t` in `[0, 1]`. -/
theorem strength_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 ≤ t * Real.smoothTransition (1 - 4 * s ^ 2) ∧
      t * Real.smoothTransition (1 - 4 * s ^ 2) ≤ 1 :=
  ⟨mul_nonneg ht.1 (Real.smoothTransition.nonneg _),
    mul_le_one₀ ht.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

/-- The push at time zero is the identity. -/
theorem push_zero (y : ℝ × ℝ) : push 0 y = y := by
  simp [push, profile_zero]

/-- A push fixes the points with `2 ≤ x`. -/
theorem push_of_two_le (t : ℝ) {y : ℝ × ℝ} (hy : 2 ≤ y.1) : push t y = y := by
  simp [push, profile_of_two_le _ hy]

/-- A push fixes the points with `1 / 2 ≤ |s|`. -/
theorem push_of_half_le_abs (t : ℝ) {y : ℝ × ℝ} (hy : 1 / 2 ≤ |y.2|) : push t y = y := by
  have h : 1 - 4 * y.2 ^ 2 ≤ 0 := by
    have : (1 / 2 : ℝ) ^ 2 ≤ |y.2| ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    rw [sq_abs] at this
    linarith
  simp [push, Real.smoothTransition.zero_of_nonpos h, profile_zero]

/-- The push is the identity off the part `x < 2`, `|s| < 1 / 2` of the plane. -/
theorem push_of_notMem (t : ℝ) {y : ℝ × ℝ} (hy : y ∉ Iio (2 : ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    push t y = y := by
  by_cases h1 : 2 ≤ y.1
  · exact push_of_two_le t h1
  · refine push_of_half_le_abs t ?_
    by_contra h2
    rw [not_le] at h1 h2
    exact hy ⟨h1, abs_lt.1 h2⟩

/-- A push is injective, for `t` in `[0, 1]`. -/
theorem push_injective {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Injective (push t) := by
  intro y y' h
  have h2 : y.2 = y'.2 := by
    have := congrArg Prod.snd h
    exact this
  have h1 : profile (t * Real.smoothTransition (1 - 4 * y.2 ^ 2)) y.1 =
      profile (t * Real.smoothTransition (1 - 4 * y.2 ^ 2)) y'.1 := by
    have := congrArg Prod.fst h
    simpa [push, ← h2] using this
  exact Prod.ext ((profile_strictMono (strength_mem ht _).1 (strength_mem ht _).2).injective h1) h2

/-- The push preserves the rectangle `(0, 3) × (-1, 1)`. -/
theorem push_mem_rect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 1) : push t y ∈ Ioo (0 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := strength_mem ht y.2
  refine ⟨⟨?_, ?_⟩, hy.2⟩
  · have h := half_le_profile_sub h0 h1 hy.1.1.le
    have h' : 0 ≤ profile (t * Real.smoothTransition (1 - 4 * y.2 ^ 2)) 0 := by
      have h3 := mul_nonneg h0 (Real.smoothTransition.nonneg (2 - 0))
      have h4 : profile (t * Real.smoothTransition (1 - 4 * y.2 ^ 2)) 0 =
          t * Real.smoothTransition (1 - 4 * y.2 ^ 2) * Real.smoothTransition (2 - 0) / 2 := by
        unfold profile
        ring
      rw [h4]
      exact div_nonneg h3 zero_le_two
    show 0 < profile _ y.1
    linarith [hy.1.1]
  · have h := half_le_profile_sub h0 h1 hy.1.2.le
    rw [profile_of_two_le _ (by norm_num : (2 : ℝ) ≤ 3)] at h
    show profile _ y.1 < 3
    linarith [hy.1.2]

/-- The last push sends no point with positive first coordinate to the point `(1 / 4, 0)`. -/
theorem push_one_ne {y : ℝ × ℝ} (hy : 0 < y.1) : push 1 y ≠ (1 / 4, 0) := by
  intro h
  have h2 : y.2 = 0 := by
    have := congrArg Prod.snd h
    exact this
  have h1 : profile (1 * Real.smoothTransition (1 - 4 * y.2 ^ 2)) y.1 = 1 / 4 := by
    have := congrArg Prod.fst h
    exact this
  rw [h2] at h1
  have e : Real.smoothTransition (1 - 4 * (0 : ℝ) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  rw [e, one_mul] at h1
  have h3 := half_le_profile_sub (β := 1) zero_le_one le_rfl hy.le
  have h4 : profile 1 0 = 1 / 2 := by
    unfold profile
    rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 0 by norm_num)]
    norm_num
  linarith

/-- The push is smooth in the time and the point together. -/
theorem contDiff_push : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => push p.1 p.2 := by
  have hst : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => Real.smoothTransition (f p) := fun hf =>
    Real.smoothTransition.contDiff.comp hf
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  refine ContDiff.prodMk ?_ hs
  unfold profile
  exact hx.sub (((ht.mul (hst (contDiff_const.sub (contDiff_const.mul (hs.pow 2))))).mul
    (hst (contDiff_const.sub hx))).mul ((hx.sub contDiff_const).div_const 2))

/-- Each push is smooth. -/
theorem contDiff_push_apply (t : ℝ) : ContDiff ℝ ∞ (push t) :=
  contDiff_push.comp (contDiff_const.prodMk contDiff_id)

/-- The differential of a push is invertible, for `t` in `[0, 1]`. -/
theorem bijective_fderiv_push {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : ℝ × ℝ) :
    Bijective (fderiv ℝ (push t) y) := by
  have hd : DifferentiableAt ℝ (push t) y :=
    (contDiff_push_apply t).differentiable (by simp) y
  have hinj : Injective (fderiv ℝ (push t) y) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- the second coordinate of the image of `v` is that of `v`
    have hsnd : (fderiv ℝ (push t) y v).2 = v.2 := by
      have h1 : HasFDerivAt (fun z : ℝ × ℝ => (push t z).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
        hasFDerivAt_snd
      have h2 : HasFDerivAt (fun z : ℝ × ℝ => (push t z).2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (push t) y)) y :=
        hasFDerivAt_snd.comp y hd.hasFDerivAt
      have h3 := h1.unique h2
      have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h3
      simpa using h4.symm
    have hv2 : v.2 = 0 := by rw [← hsnd, hv]; rfl
    -- along the line the image moves with speed at least `1 / 2`
    set β := t * Real.smoothTransition (1 - 4 * y.2 ^ 2) with hβ
    obtain ⟨h0, h1⟩ := strength_mem ht y.2
    have hline : HasDerivAt (fun x : ℝ => push t (x, y.2)) (fderiv ℝ (push t) y (1, 0)) y.1 := by
      have hc : HasDerivAt (fun x : ℝ => ((x, y.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) y.1 :=
        (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
      exact (show HasFDerivAt (push t) (fderiv ℝ (push t) y)
        ((fun x : ℝ => ((x, y.2) : ℝ × ℝ)) y.1) from hd.hasFDerivAt).comp_hasDerivAt y.1 hc
    have hfst : HasDerivAt (profile β) (fderiv ℝ (push t) y (1, 0)).1 y.1 := by
      have := hasFDerivAt_fst.comp_hasDerivAt y.1 hline
      exact this
    have hpos : (1 / 2 : ℝ) ≤ (fderiv ℝ (push t) y (1, 0)).1 := by
      refine ge_of_tendsto (hfst.tendsto_slope_zero_right) ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      have := half_le_profile_sub h0 h1 (show y.1 ≤ y.1 + h by linarith)
      rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hh']
      linarith
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [hv2]
    rw [hv', map_smul] at hv
    have h5 : v.1 * (fderiv ℝ (push t) y (1, 0)).1 = 0 := by
      have := congrArg Prod.fst hv
      simpa using this
    have h6 : v.1 = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact h
      · linarith
    exact Prod.ext h6 hv2
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (push t) y).toLinearMap)).1 hinj⟩

end Surface.PuncturePush
