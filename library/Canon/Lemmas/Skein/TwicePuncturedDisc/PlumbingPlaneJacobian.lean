/-
The Jacobian of the immersion of the plumbing of two bands in the plane.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingJacobian
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSmooth

/-!
# The Jacobian of the plumbing immersion

The map `Skein.TwicePuncturedDisc.Plumbing.planeMap` of the plane, which immerses the plumbing of
the band and the strip in the twice-punctured disc, has positive Jacobian on the band and on the
strip.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_planeMap_of_mem_band`: the Jacobian on the band.
* `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_planeMap_of_mem_strip`: the Jacobian on the
  strip off the band.
* `Skein.TwicePuncturedDisc.Plumbing.det_fderiv_planeMap_pos`: the Jacobian on the union of the
  band and the strip.
-/

open Real Filter
open scoped Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The first coordinate of the fold, written out. -/
theorem fold_apply_zero (p : ℝ × ℝ) :
    (!₂[foldX p.1 p.2, foldY p.1 p.2] : EuclideanSpace ℝ (Fin 2)) 0 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * sin p.2 / √(1 + 16 / 9 * sin p.2 ^ 2) := rfl

/-- The second coordinate of the fold, written out. -/
theorem fold_apply_one (p : ℝ × ℝ) :
    (!₂[foldX p.1 p.2, foldY p.1 p.2] : EuclideanSpace ℝ (Fin 2)) 1 =
      10 / 3 * √(1 + 16 / 9 * p.1 ^ 2) * p.1 * cos p.2 / √(1 + 16 / 9 * sin p.2 ^ 2) := rfl

/-- **The Jacobian on the band.**  The map of the plane has positive Jacobian at every point of
the band. -/
theorem det_fderiv_planeMap_of_mem_band {p : ℝ × ℝ} (hp : p ∈ band) :
    0 < fderiv ℝ planeMap p (1, 0) 0 * fderiv ℝ planeMap p (0, 1) 1 -
      fderiv ℝ planeMap p (1, 0) 1 * fderiv ℝ planeMap p (0, 1) 0 := by
  rw [mem_band] at hp
  have hoff := offHalf_eventuallyEq (x := p.2) (by linarith)
  set k : ℤ := round (p.2 - 1 / 2) with hk
  have hp2 : offHalf p.2 = p.2 - ((k : ℝ) + 1 / 2) := by
    rw [hoff.self_of_nhds]
    ring
  -- near `p` the second coordinate stays in the same band
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, offHalf q.2 = q.2 - ((k : ℝ) + 1 / 2) ∧ q ∈ band := by
    have h1 : ∀ᶠ y in 𝓝 p.2, offHalf y = y - ((k : ℝ) + 1 / 2) ∧ |offHalf y| < 1 / 4 := by
      have h2 : ∀ᶠ y in 𝓝 p.2, |y - ((k : ℝ) + 1 / 2)| < 1 / 4 := by
        have hc : Continuous fun y : ℝ => |y - ((k : ℝ) + 1 / 2)| := by fun_prop
        exact hc.continuousAt.eventually (gt_mem_nhds (by simp only; rwa [← hp2]))
      filter_upwards [hoff, h2] with y hy hy2
      have : offHalf y = y - ((k : ℝ) + 1 / 2) := by
        rw [hy]
        ring
      exact ⟨this, by rwa [this]⟩
    exact (continuous_snd.tendsto p).eventually h1
  refine det_fderiv_band_pos (G := fun p : ℝ × ℝ => !₂[foldX p.1 p.2, foldY p.1 p.2])
    fold_apply_zero fold_apply_one (sh := shear) (sh' := deriv shear (p.2 - ((k : ℝ) + 1 / 2)))
    (a := 1 / 40) (b := -π + 2 / 5) (v₀ := (k : ℝ) + 1 / 2)
    (contDiff_shear.differentiable (by simp)).differentiableAt.hasDerivAt (by norm_num)
    (by norm_num) ?_ ?_
  · rw [← hp2]
    have hpi := pi_pos
    have h := abs_lt.1 hp
    exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  · filter_upwards [hev] with q hq
    rw [planeMap_of_mem_band hq.2, bandMu, bandAngle, hq.1]
    have e : 2 * π * q.1 - π + 2 / 5 + π * shear (q.2 - ((k : ℝ) + 1 / 2)) =
        2 * π * q.1 + (-π + 2 / 5) + π * shear (q.2 - ((k : ℝ) + 1 / 2)) := by ring
    rw [e]

/-- **The Jacobian on the strip.**  The map of the plane has positive Jacobian at every point of
the strip off the band. -/
theorem det_fderiv_planeMap_of_mem_strip {p : ℝ × ℝ} (hp : p ∈ strip) (hpb : p ∉ band) :
    0 < fderiv ℝ planeMap p (1, 0) 0 * fderiv ℝ planeMap p (0, 1) 1 -
      fderiv ℝ planeMap p (1, 0) 1 * fderiv ℝ planeMap p (0, 1) 0 := by
  have h := planeMap_eventuallyEq_strip hpb
  rw [mem_strip] at hp
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  have hpi4 := pi_lt_four
  have hw := abs_offInt_le_of_notMem_band hpb
  have hoff1 := offHalf_eventuallyEq (x := p.1) (by linarith)
  have hoff2 := offInt_eventuallyEq (x := p.2) (by linarith)
  set k : ℤ := round (p.1 - 1 / 2) with hk
  set n : ℤ := round p.2 with hn
  have hp1 : offHalf p.1 = p.1 - ((k : ℝ) + 1 / 2) := by
    rw [hoff1.self_of_nhds]
    ring
  have hp2 : offInt p.2 = p.2 - n := hoff2.self_of_nhds
  -- the turning function and its derivative
  have hT : HasDerivAt (fun y : ℝ => -turn (sin (π * (y - n))))
      (-(deriv turn (sin (π * (p.2 - n))) * (cos (π * (p.2 - n)) * π))) p.2 := by
    have h1 : HasDerivAt (fun y : ℝ => π * (y - n)) π p.2 := by
      simpa using ((hasDerivAt_id p.2).sub_const (n : ℝ)).const_mul π
    have h2 := (hasDerivAt_sin _).comp p.2 h1
    exact ((contDiff_turn.differentiable (by simp)).differentiableAt.hasDerivAt.comp p.2 h2).neg
  have hcosw : 0 ≤ cos (π * (p.2 - n)) := by
    rw [← hp2]
    have h := abs_le.1 hw
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hshift : ∀ y : ℝ, π * (y - ((n : ℝ) + 1)) = π * (y - n) - π := fun y => by ring
  have hb : 2 * π * p.1 + (-(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5) = 2 * π * offHalf p.1 + 2 / 5 := by
    rw [hp1]
    ring
  have ho := abs_lt.1 hp
  refine det_fderiv_bridge_pos (G := fun p : ℝ × ℝ => !₂[foldX p.1 p.2, foldY p.1 p.2])
    fold_apply_zero fold_apply_one (a := 1 / 40) (b := -(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5)
    (v₁ := (n : ℝ) + 1) hT (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hb]
    nlinarith
  · rw [hb]
    nlinarith
  · rw [hshift, cos_sub_pi]
    linarith
  · have := deriv_turn_nonneg (sin (π * (p.2 - n)))
    have : 0 ≤ deriv turn (sin (π * (p.2 - n))) * (cos (π * (p.2 - n)) * π) := by positivity
    linarith
  · rw [hshift, sin_sub_pi, neg_mul_neg]
    exact turn_mul_self_nonneg _
  · by_cases hs : sin (π * (p.2 - n)) = 0
    · left
      have h0 : π * (p.2 - n) = 0 := by
        have h := abs_le.1 hw
        rw [hp2] at h
        exact (sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 hs
      rw [h0, sin_zero, cos_zero]
      have := deriv_turn_pos (x := 0) (by norm_num)
      nlinarith
    · right
      rw [hshift, sin_sub_pi, neg_mul_neg]
      exact lt_of_le_of_ne (turn_mul_self_nonneg _)
        (Ne.symm (mul_ne_zero (mt turn_eq_zero_iff.1 hs) hs))
  · have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, offHalf q.1 = q.1 - ((k : ℝ) + 1 / 2) ∧
        offInt q.2 = q.2 - n := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, offHalf q.1 = q.1 - 1 / 2 - k :=
        (continuous_fst.tendsto p).eventually hoff1
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, offInt q.2 = q.2 - n :=
        (continuous_snd.tendsto p).eventually hoff2
      filter_upwards [h1, h2] with q hq1 hq2
      exact ⟨by rw [hq1]; ring, hq2⟩
    filter_upwards [h, hev] with q hq hq'
    rw [hq, stripMu, stripAngle, stripBase, hq'.1, hq'.2, hshift, cos_sub_pi]
    have e : 2 * π * (q.1 - ((k : ℝ) + 1 / 2)) + 2 / 5 =
        2 * π * q.1 + (-(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5) := by ring
    rw [e]
    have e2 : sin (2 * π * q.1 + (-(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5)) +
        1 / 40 * cos (π * (q.2 - n)) =
        sin (2 * π * q.1 + (-(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5)) -
          1 / 40 * -cos (π * (q.2 - n)) := by ring
    have e3 : -((2 * π * q.1 + (-(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5)) *
        turn (sin (π * (q.2 - n)))) =
        (2 * π * q.1 + (-(2 * π * ((k : ℝ) + 1 / 2)) + 2 / 5)) *
          -turn (sin (π * (q.2 - n))) := by ring
    rw [e2, e3]

/-- **The Jacobian of the plumbing immersion.**  The map of the plane has positive Jacobian at
every point of the band and of the strip. -/
theorem det_fderiv_planeMap_pos {p : ℝ × ℝ} (hp : p ∈ band ∪ strip) :
    0 < fderiv ℝ planeMap p (1, 0) 0 * fderiv ℝ planeMap p (0, 1) 1 -
      fderiv ℝ planeMap p (1, 0) 1 * fderiv ℝ planeMap p (0, 1) 0 := by
  by_cases hb : p ∈ band
  · exact det_fderiv_planeMap_of_mem_band hb
  · exact det_fderiv_planeMap_of_mem_strip (hp.resolve_left hb) hb

end Skein.TwicePuncturedDisc.Plumbing
