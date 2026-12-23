import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Maps with zero derivative

A curve in a manifold whose derivative vanishes on a preconnected open set of times is constant
there, and so is a function on a connected manifold whose differential vanishes.

## Main results

* `Canon.eq_of_hasMFDerivAt_zero`
* `Canon.apply_eq_of_mfderiv_eq_zero`
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]

/-- A curve with derivative zero on a preconnected open set of times is constant there. -/
theorem eq_of_hasMFDerivAt_zero {g : ℝ → Y} {S : Set ℝ} (hS : IsOpen S) (hS' : IsPreconnected S)
    (hg : ∀ t ∈ S, HasMFDerivAt 𝓘(ℝ, ℝ) I g t 0) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    g a = g b := by
  refine hS'.induction₂ (fun s t ↦ g s = g t) (fun t ht ↦ ?_) (fun _ _ _ _ _ _ ↦ Eq.trans)
    (fun _ _ _ _ ↦ Eq.symm) ha hb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hg t ht).continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := I) (g t))).and
      (hS.eventually_mem ht))
  have hd : ∀ s ∈ Metric.ball t ε, HasFDerivAt (extChartAt I (g t) ∘ g) (0 : ℝ →L[ℝ] E) s := by
    intro s hs
    have hsrc : g s ∈ (chartAt H (g t)).source := by
      rw [← extChartAt_source (I := I)]
      exact (hball s hs).1
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I (g t) ∘ g) s (0 : ℝ →L[ℝ] E) := by
      have h' := (mdifferentiableAt_extChartAt (I := I) hsrc).hasMFDerivAt.comp s
        (hg s (hball s hs).2)
      exact h'.congr_mfderiv (ContinuousLinearMap.comp_zero _)
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  refine eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)) fun s hs ↦ ?_
  exact (extChartAt I (g t)).injOn (mem_extChartAt_source _) (hball s hs).1
    (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball t ε).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).fderiv) (Metric.mem_ball_self hε) hs)

/-- A function on a connected manifold, with corners allowed, whose differential vanishes is
constant. -/
theorem apply_eq_of_mfderiv_eq_zero [PreconnectedSpace Y] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Y → F} (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (h0 : ∀ y, mfderiv I 𝓘(ℝ, F) f y = 0) (a b : Y) : f a = f b := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq f).2 fun y ↦ ?_) a b
  set φ := extChartAt I y with hφ
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) y)
  have hd : ∀ z ∈ Metric.ball (φ y) ε ∩ range I,
      HasFDerivWithinAt (f ∘ φ.symm) (0 : E →L[ℝ] F) (Metric.ball (φ y) ε ∩ range I) z := by
    intro z hz
    have h := (hf (φ.symm z)).hasMFDerivAt.comp_hasMFDerivWithinAt z
      (mdifferentiableWithinAt_extChartAt_symm (hball hz)).hasMFDerivWithinAt
    rw [h0, ContinuousLinearMap.zero_comp] at h
    exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h).mono inter_subset_right
  filter_upwards [extChartAt_source_mem_nhds (I := I) y,
    (continuousAt_extChartAt (I := I) y).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)]
    with z hz hzb
  have hs : Convex ℝ (Metric.ball (φ y) ε ∩ range I) := (convex_ball _ _).inter I.convex_range
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd (fun _ _ ↦ norm_zero.le)
    ⟨Metric.mem_ball_self hε, extChartAt_target_subset_range y (mem_extChartAt_target y)⟩
    ⟨hzb, extChartAt_target_subset_range y (φ.map_source hz)⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  simpa only [Function.comp_apply, hφ, (extChartAt I y).left_inv hz, extChartAt_to_inv] using h

end Canon
