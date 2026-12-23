/-
Manifolds with charts in another manifold.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Charts in a manifold

Let `N` be a smooth manifold and `P` a space with charts in `N` whose changes are smooth.  Followed
by the charts of `N` they make `P` a smooth manifold in which the charts in `N` are
diffeomorphisms onto open sets.

## Main results

* `Manifold.isManifold_comp`: the composed charts form a smooth atlas.
* `Manifold.contMDiffOn_of_mem_atlas_comp`, `Manifold.contMDiffOn_symm_of_mem_atlas_comp`: the
  charts in `N` and their inverses are smooth.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {P : Type*} [TopologicalSpace P] [ChartedSpace N P]

variable (I N) in
/-- Smooth maps between open sets of a manifold. -/
private def smoothMaps : Pregroupoid N where
  property f s := ContMDiffOn I I ∞ f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) inter_subset_right
  id_mem := contMDiffOn_id
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ h hf := hf.congr h

/-- Charts in a manifold with smooth changes make a space a manifold. -/
theorem isManifold_comp (h : ∀ e ∈ atlas N P, ∀ e' ∈ atlas N P,
    ContMDiffOn I I ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source) :
    letI := ChartedSpace.comp H N P
    IsManifold I ∞ P :=
  letI := ChartedSpace.comp H N P
  have : HasGroupoid P (smoothMaps I N).groupoid :=
    hasGroupoid_of_pregroupoid _ fun {e e'} he he' => h e he e' he'
  { StructureGroupoid.HasGroupoid.comp (smoothMaps I N).groupoid fun e he =>
      (isLocalStructomorphOn_contDiffGroupoid_iff e).2 (mem_groupoid_of_pregroupoid.1 he) with }

/-- The charts in the manifold are smooth. -/
theorem contMDiffOn_of_mem_atlas_comp (h : ∀ e ∈ atlas N P, ∀ e' ∈ atlas N P,
    ContMDiffOn I I ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source) {e : OpenPartialHomeomorph P N}
    (he : e ∈ atlas N P) :
    letI := ChartedSpace.comp H N P
    ContMDiffOn I I ∞ e e.source := by
  let _ := ChartedSpace.comp H N P
  have := isManifold_comp h
  intro x hx
  let ψ := chartAt H (e x)
  have hc : e ≫ₕ ψ ∈ atlas H P := ⟨e, he, ψ, chart_mem_atlas H (e x), rfl⟩
  have hx' : x ∈ (e ≫ₕ ψ).source := ⟨hx, mem_chart_source H (e x)⟩
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas (I := I) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (e x))).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source (mem_chart_source H (e x))))).comp x
    ((contMDiffOn_of_mem_maximalAtlas (I := I) (n := ∞)
      (IsManifold.subset_maximalAtlas hc)).contMDiffAt ((e ≫ₕ ψ).open_source.mem_nhds hx'))
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(e ≫ₕ ψ).open_source.mem_nhds hx'] with y hy using (ψ.left_inv hy.2).symm

/-- The inverses of the charts in the manifold are smooth. -/
theorem contMDiffOn_symm_of_mem_atlas_comp (h : ∀ e ∈ atlas N P, ∀ e' ∈ atlas N P,
    ContMDiffOn I I ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source) {e : OpenPartialHomeomorph P N}
    (he : e ∈ atlas N P) :
    letI := ChartedSpace.comp H N P
    ContMDiffOn I I ∞ e.symm e.target := by
  let _ := ChartedSpace.comp H N P
  have := isManifold_comp h
  intro z hz
  let ψ := chartAt H z
  have hc : e ≫ₕ ψ ∈ atlas H P := ⟨e, he, ψ, chart_mem_atlas H z, rfl⟩
  have hz' : ψ z ∈ (e ≫ₕ ψ).target :=
    ⟨ψ.map_source (mem_chart_source H z), by
      show ψ.symm (ψ z) ∈ e.target
      rwa [ψ.left_inv (mem_chart_source H z)]⟩
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas (I := I) (n := ∞)
    (IsManifold.subset_maximalAtlas hc)).contMDiffAt ((e ≫ₕ ψ).open_target.mem_nhds hz')).comp z
    ((contMDiffOn_of_mem_maximalAtlas (I := I) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas z)).contMDiffAt
        (ψ.open_source.mem_nhds (mem_chart_source H z)))
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [ψ.open_source.mem_nhds (mem_chart_source H z)] with y hy
  exact congrArg e.symm (ψ.left_inv hy).symm

end Manifold
