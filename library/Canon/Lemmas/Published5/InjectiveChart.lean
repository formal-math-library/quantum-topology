/-
Charts from injective local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Charts from injective local diffeomorphisms

* `Published5.exists_chart_of_injOn`: a map from the model space that is injective on an open set
  and a local diffeomorphism at its points is the inverse of a smooth chart.
-/

open Set
open scoped Manifold ContDiff

namespace Published5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- A map from the model space to a manifold that is injective on an open set and a local
diffeomorphism at its points is the inverse of a smooth chart. -/
theorem exists_chart_of_injOn {W : Set E} (hW : IsOpen W) {j : E → N}
    (hj : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j W) (hi : InjOn j W) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N, c.target = W ∧ c.source = j '' W ∧ ⇑c.symm = j ∧
      ∀ y ∈ W, c (j y) = y := by
  let d : OpenPartialHomeomorph E N := .ofContinuousOpenRestrict (hi.toPartialEquiv j W)
    hj.contMDiffOn.continuousOn (IsOpenMap.of_nhds_le fun y => by
      refine (hj.isLocalHomeomorphOn.map_nhds_eq y.2).symm.trans_le (le_of_eq ?_)
      rw [← hW.isOpenEmbedding_subtypeVal.map_nhds_eq y, Filter.map_map]
      rfl) hW
  have hd (y : E) (hy : y ∈ W) : d.symm (j y) = y := d.left_inv hy
  refine ⟨d.symm, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ hj.contMDiffOn, rfl,
    rfl, rfl, hd⟩
  rintro _ ⟨y, hy, rfl⟩
  refine (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hj ⟨y, hy⟩)
    ((Diffeomorph.refl 𝓘(ℝ, E) E ∞).isLocalDiffeomorph y) ?_).contMDiffAt.contMDiffWithinAt
  filter_upwards [hW.mem_nhds hy] with z hz using hd z hz

end Published5
