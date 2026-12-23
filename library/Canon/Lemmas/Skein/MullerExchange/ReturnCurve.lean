/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossArcModel
import Canon.Lemmas.Skein.MullerExchange.Pinch

/-!
# The returning arc of a pinched crossing

The arc which one smoothing of the crossed strands leaves at the boundary becomes, pinched, an
arc with both ends over one point.  This file gives its curve in the half-plane and the heights
which decrease strictly along it.

## Main definitions and results

* `Skein.MullerExchange.arcFar`, `Skein.MullerExchange.arcSide`: the two coordinates of the
  curve before the pinch;
* `Skein.MullerExchange.arcSlope`: heights which decrease strictly;
* `Skein.MullerExchange.mem_crossArc_iff`: the picture `Skein.crossArc` with its parameter.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.MullerExchange

open HalfPlaneBand KRel

/-- The first coordinate of the returning arc before the pinch. -/
def arcFar (t : ℝ) : ℝ :=
  11 / 8 - smoothAbs (44 * t - 22) / 16

/-- The second coordinate of the returning arc before the pinch. -/
def arcSide (t : ℝ) : ℝ :=
  crossArcPlane (44 * t - 22)

/-- Heights which decrease strictly from `1` to `0` along the returning arc. -/
def arcSlope (t : ℝ) : ℝ :=
  1 - t + t * crossArcHeight t

/-- The point of the returning arc before the pinch. -/
def arcPoint (t : ℝ) : EuclideanHalfSpace 2 :=
  pt (arcFar t) (arcSide t)

/-- The first coordinate is smooth. -/
theorem contDiff_arcFar : ContDiff ℝ ∞ arcFar :=
  contDiff_const.sub ((contDiff_smoothAbs.comp (by fun_prop)).div_const 16)

/-- The second coordinate is smooth. -/
theorem contDiff_arcSide : ContDiff ℝ ∞ arcSide :=
  contDiff_crossArcPlane.comp (by fun_prop)

/-- The heights of the arc are smooth. -/
theorem contDiff_crossArcHeight : ContDiff ℝ ∞ crossArcHeight :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The decreasing heights are smooth. -/
theorem contDiff_arcSlope : ContDiff ℝ ∞ arcSlope :=
  (contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_crossArcHeight)

/-- The first coordinate lies in `[0, 21/16]`. -/
theorem arcFar_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ arcFar t ∧ arcFar t ≤ 21 / 16 := by
  have h2 := one_le_smoothAbs (44 * t - 22)
  have h1 : |44 * t - 22| ≤ 22 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [arcFar]
  rcases le_or_gt (3 / 2) |44 * t - 22| with h | h
  · rw [smoothAbs_eq_abs_of_le h] at h2 ⊢
    constructor <;> linarith
  · have := smoothAbs_le (44 * t - 22)
    constructor <;> linarith

/-- The first coordinate vanishes at the two ends only. -/
theorem arcFar_eq_zero_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcFar t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [arcFar]
  constructor
  · intro h
    have h3 : smoothAbs (44 * t - 22) = 22 := by linarith
    rcases le_or_gt (3 / 2) |44 * t - 22| with h' | h'
    · rw [smoothAbs_eq_abs_of_le h'] at h3
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 22)).1 h3 with h5 | h5
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have := smoothAbs_le (44 * t - 22)
      linarith
  · rintro (rfl | rfl) <;>
      rw [smoothAbs_eq_abs_of_le (by norm_num)] <;> norm_num

/-- The second coordinate lies in `[-1, 1]`. -/
theorem abs_arcSide_le (t : ℝ) : |arcSide t| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).1 (crossArcPlane_sq_le_one _)

/-- The two coordinates before the pinch determine the parameter. -/
theorem eq_of_arcFar_eq {t t' : ℝ} (h0 : arcFar t = arcFar t') (h1 : arcSide t = arcSide t') :
    t = t' := by
  have hs : smoothAbs (44 * t - 22) = smoothAbs (44 * t' - 22) := by
    simp only [arcFar] at h0
    linarith
  have e := crossArcPlane_mul_div (44 * t - 22)
  rw [hs, show crossArcPlane (44 * t - 22) = crossArcPlane (44 * t' - 22) from h1,
    crossArcPlane_mul_div] at e
  linarith

/-- At no parameter do both pinched coordinates stand still. -/
theorem deriv_arcFar_or_deriv_mul_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv arcFar t ≠ 0 ∨ deriv (fun s => arcFar s * arcSide s) t ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  obtain ⟨h0, h1⟩ := h
  have hX : HasDerivAt arcFar 0 t := h0 ▸ (contDiff_arcFar.differentiable (by simp) t).hasDerivAt
  have hP := (contDiff_arcSide.differentiable (by simp) t).hasDerivAt
  have hXP := hX.fun_mul hP
  rw [zero_mul, zero_add] at hXP
  have hval : arcFar t * deriv arcSide t = 0 := by
    rw [← h1, hXP.deriv]
  -- at the ends the first coordinate moves
  rcases eq_or_ne (arcFar t) 0 with hz | hz
  · rcases (arcFar_eq_zero_iff ht).1 hz with rfl | rfl
    · have he : arcFar =ᶠ[nhds (0 : ℝ)] fun s => 11 / 8 + (44 * s - 22) / 16 := by
        filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
        rw [arcFar, smoothAbs_eq_abs_of_le
          (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
        ring
      have hd : HasDerivAt (fun s : ℝ => 11 / 8 + (44 * s - 22) / 16) (44 / 16) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul 44).sub_const 22).div_const
          16).const_add (11 / 8)
      rw [he.deriv_eq, hd.deriv] at h0
      norm_num at h0
    · have he : arcFar =ᶠ[nhds (1 : ℝ)] fun s => 11 / 8 - (44 * s - 22) / 16 := by
        filter_upwards [lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)] with s hs
        rw [arcFar, smoothAbs_eq_abs_of_le
          (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
      have hd : HasDerivAt (fun s : ℝ => 11 / 8 - (44 * s - 22) / 16) (-(44 / 16)) 1 := by
        simpa using ((((hasDerivAt_id (1 : ℝ)).const_mul 44).sub_const 22).div_const
          16).const_sub (11 / 8)
      rw [he.deriv_eq, hd.deriv] at h0
      norm_num at h0
  · -- elsewhere the parameter is a function of the two coordinates
    have hP0 : deriv arcSide t = 0 := (mul_eq_zero.1 hval).resolve_left hz
    rw [hP0] at hP
    have hS : HasDerivAt (fun s : ℝ => smoothAbs (44 * s - 22)) 0 t := by
      have he : (fun s : ℝ => smoothAbs (44 * s - 22)) = fun s => (11 / 8 - arcFar s) * 16 := by
        funext s
        simp only [arcFar]
        ring
      rw [he]
      simpa using (hX.const_sub (11 / 8)).mul_const 16
    have hM : HasDerivAt (fun s : ℝ => smoothAbs (smoothAbs (44 * s - 22))) 0 t := by
      simpa [Function.comp_def] using
        ((contDiff_smoothAbs.differentiable (by simp) _).hasDerivAt).comp t hS
    have hne : √(2 - arcSide t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by
      have := crossArcPlane_sq_le_one (44 * t - 22)
      change 0 < 2 - crossArcPlane (44 * t - 22) ^ 2
      linarith)).ne'
    have hsq : HasDerivAt (fun s : ℝ => √(2 - arcSide s ^ 2)) 0 t := by
      have h2 := ((hP.pow 2).const_sub 2).sqrt (fun hh => hne (by
        rw [show (2 : ℝ) - arcSide t ^ 2 = 0 from hh, Real.sqrt_zero]))
      simpa using h2
    have hall : HasDerivAt
        (fun s : ℝ => arcSide s * smoothAbs (smoothAbs (44 * s - 22)) / √(2 - arcSide s ^ 2))
        0 t := by
      simpa using (hP.fun_mul hM).fun_div hsq hne
    have he : (fun s : ℝ =>
        arcSide s * smoothAbs (smoothAbs (44 * s - 22)) / √(2 - arcSide s ^ 2)) =
          fun s => 44 * s - 22 := funext fun s => crossArcPlane_mul_div (44 * s - 22)
    rw [he] at hall
    have h44 : HasDerivAt (fun s : ℝ => 44 * s - 22) 44 t := by
      simpa using ((hasDerivAt_id t).const_mul 44).sub_const 22
    exact absurd (hall.unique h44) (by norm_num)

/-- The heights of the arc lie in `[0, 1]`. -/
theorem crossArcHeight_mem (t : ℝ) : crossArcHeight t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The decreasing heights lie in `[0, 1]`. -/
theorem arcSlope_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arcSlope t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := crossArcHeight_mem t
  rw [arcSlope]
  constructor <;> nlinarith [ht.1, ht.2, mul_nonneg ht.1 h0,
    mul_nonneg ht.1 (sub_nonneg.2 h1)]

/-- The decreasing heights decrease strictly. -/
theorem strictAntiOn_arcSlope : StrictAntiOn arcSlope (Icc 0 1) := by
  intro t ht t' ht' hlt
  have hm : crossArcHeight t' ≤ crossArcHeight t :=
    Real.smoothTransition.monotone (by linarith)
  have h1 : crossArcHeight t' < 1 := by
    refine lt_of_le_of_ne (Real.smoothTransition.le_one _) fun h => ?_
    have hle : (1 : ℝ) ≤ -(3 / 8) - (44 * t' - 22) / 16 := by
      by_contra hc
      exact (Real.smoothTransition.lt_one_of_lt_one (not_le.1 hc)).ne h
    linarith [ht.1]
  simp only [arcSlope]
  nlinarith [mul_le_mul_of_nonneg_left hm ht.1]

/-- The decreasing heights have the values of the heights at the ends. -/
theorem arcSlope_end {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : arcSlope t = crossArcHeight t := by
  rcases ht with rfl | rfl
  · simp [arcSlope, crossArcHeight_zero]
  · simp [arcSlope, crossArcHeight_one]

/-- **The picture of the returning arc**, with its parameter. -/
theorem mem_crossArc_iff {q : EuclideanHalfSpace 2 × ℝ} :
    q ∈ crossArc ↔ ∃ t ∈ Icc (0 : ℝ) 1,
      q.1 = arcPoint t ∧ |q.2 - crossArcHeight t| ≤ 1 / 4 := by
  constructor
  · rintro ⟨s, h0, h1, h2⟩
    have h3 : 0 ≤ q.1.1 0 := q.1.2
    have h4 := abs_le.1 (show |s| ≤ 22 by linarith [abs_le_smoothAbs s])
    have e : 44 * ((s + 22) / 44) - 22 = s := by ring
    refine ⟨(s + 22) / 44, ⟨by linarith, by linarith⟩, PuncturedHalfPlane.ext_val ?_ ?_, ?_⟩
    · rw [arcPoint, pt_val_zero, arcFar, e, max_eq_left (by linarith [abs_le_smoothAbs s]), h0]
    · rw [arcPoint, pt_val_one, arcSide, e]
      exact h1
    · rw [crossArcHeight, e]
      exact h2
  · rintro ⟨t, ht, e, h2⟩
    refine ⟨44 * t - 22, ?_, ?_, h2⟩
    · rw [e, arcPoint, pt_val_zero, max_eq_left (arcFar_mem ht).1, arcFar]
    · rw [e, arcPoint, pt_val_one, arcSide]
      rfl

end Skein.MullerExchange
