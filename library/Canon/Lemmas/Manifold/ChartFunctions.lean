/-
Functions read in charts of a vector space.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Functions read in charts of a vector space

Near a point of the range of a chart, a smooth function of the coordinates is a smooth function on
the vector space.  A function of the coordinates with compact support can be continued by zero.

## Main results

* `Manifold.exists_comp_eventuallyEq`: functions in a chart.
* `Manifold.contDiff_extend_zero`: the continuation by zero is smooth.
* `Manifold.tsupport_extend_zero_subset`: its support.
-/

open Set Filter Function Topology
open scoped ContDiff

namespace Manifold

/-- The support of the continuation by zero. -/
theorem tsupport_extend_zero_subset {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Zero α] {χ : X → Y} {f : X → α} (hχ : Continuous χ) (hinj : Injective χ)
    (hc : HasCompactSupport f) : tsupport (extend χ f (0 : Y → α)) ⊆ χ '' tsupport f := by
  refine closure_minimal (fun y hy => ?_) (hc.isCompact.image hχ).isClosed
  by_cases h : ∃ x, χ x = y
  · obtain ⟨x, rfl⟩ := h
    rw [mem_support, hinj.extend_apply] at hy
    exact mem_image_of_mem χ (subset_tsupport f hy)
  · exact absurd (extend_apply' f (0 : Y → α) y h) hy

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {χ : E → F} {f : E → G}

/-- **Functions in a chart.**  A smooth function of the coordinates is, near a point of the range of
the chart, a smooth function of the points. -/
theorem exists_comp_eventuallyEq {x₀ : E} (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ χ x₀)
    (hf : ContDiff ℝ ∞ f) {s : Set E} (hs : s ∈ 𝓝 x₀) : ∃ g : F → G, ∀ᶠ y in 𝓝 (χ x₀),
      ContDiffAt ℝ ∞ g y ∧ ∃ x ∈ s, χ x = y ∧ g ∘ χ =ᶠ[𝓝 x] f := by
  have h0 := hχ.localInverse_left_inv hχ.localInverse_mem_target
  refine ⟨f ∘ hχ.localInverse, ?_⟩
  have hc := (hχ.localInverse_contMDiffAt.continuousAt.tendsto.eventually
    (p := fun x => x ∈ s ∩ hχ.localInverse.target) ?_)
  · filter_upwards [hc, hχ.localInverse_open_source.mem_nhds hχ.localInverse_mem_source]
      with y hy hy'
    refine ⟨hf.contDiffAt.comp y (contMDiffAt_iff_contDiffAt.1
      (hχ.localInverse_contMDiffOn.contMDiffAt (hχ.localInverse_open_source.mem_nhds hy'))), _,
        hy.1, hχ.localInverse_right_inv hy', ?_⟩
    filter_upwards [hχ.localInverse.open_target.mem_nhds hy.2] with x hx
    exact congrArg f (hχ.localInverse_left_inv hx)
  · rw [h0]
    exact inter_mem hs (hχ.localInverse.open_target.mem_nhds hχ.localInverse_mem_target)

/-- **Continuation by zero.**  A smooth function of the coordinates with compact support, continued
by zero outside the range of the chart, is smooth. -/
theorem contDiff_extend_zero (hχ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ χ) (hinj : Injective χ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ContDiff ℝ ∞ (extend χ f (0 : F → G)) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases h : ∃ x, χ x = y
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨g, hg⟩ := exists_comp_eventuallyEq (hχ x) hf univ_mem
    refine hg.self_of_nhds.1.congr_of_eventuallyEq ?_
    filter_upwards [hg] with y ⟨_, x, _, hx, hgx⟩
    rw [← hx, hinj.extend_apply]
    exact hgx.self_of_nhds.symm
  · have h1 : y ∉ tsupport (extend χ f (0 : F → G)) := fun h1 => by
      obtain ⟨x, -, hx⟩ := tsupport_extend_zero_subset hχ.contMDiff.continuous hinj hc h1
      exact h ⟨x, hx⟩
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h1)

end Manifold
