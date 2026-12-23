import Canon.Models.FramedOneTransfer.Header
import Mathlib.Geometry.Manifold.SmoothEmbedding

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff

/-- The model of `Cobordism` at `n = 0`. -/
local notation "𝓑0" => ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)
/-- Its model space. -/
local notation "ℍ0" => ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)

namespace FramedOneTransfer

section Zero

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y]

/-- The chart at `y` of a `0`-manifold has source `{y}`. -/
theorem chartAt_source_zero (y : Y) :
    (chartAt (EuclideanSpace ℝ (Fin 0)) y).source = {y} := by
  ext z
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · exact (chartAt (EuclideanSpace ℝ (Fin 0)) y).injOn hz (mem_chart_source _ y)
      (Subsingleton.elim _ _)
  · rw [mem_singleton_iff.mp hz]
    exact mem_chart_source _ y

/-- A `0`-manifold is discrete. -/
theorem discreteTopology_zero : DiscreteTopology Y := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun y => ?_
  rw [← chartAt_source_zero y]
  exact (chartAt (EuclideanSpace ℝ (Fin 0)) y).open_source

end Zero

/-- At a boundary point of a manifold on `𝓑 0`, the extended chart takes the value `0`. -/
theorem extChartAt_self_eq_zero_of_mem_boundary {V : Type} [TopologicalSpace V]
    [ChartedSpace ℍ0 V] {x : V} (hx : x ∈ (𝓑0).boundary V) : extChartAt 𝓑0 x x = 0 := by
  have h : extChartAt 𝓑0 x x ∈ frontier (range 𝓑0) := hx
  rw [ModelWithCorners.range_prod, frontier_prod_eq,
    ModelWithCorners.Boundaryless.range_eq_univ, frontier_univ, closure_univ,
    frontier_range_modelWithCornersEuclideanHalfSpace] at h
  obtain ⟨-, h2⟩ | ⟨h1, -⟩ := h
  · refine Prod.ext (Subsingleton.elim _ _) ?_
    ext i
    rw [Subsingleton.elim i 0]
    exact h2.symm
  · exact absurd h1 (notMem_empty _)

/-- F4e: an injective map of a compact `0`-manifold into the boundary of a Hausdorff manifold on
`𝓑 0` is a smooth embedding. -/
theorem f4e : F4e := by
  intro Y _ _ _ _ V _ _ _ _ ι hι hb
  have := discreteTopology_zero (Y := Y)
  have hc : Continuous ι := continuous_of_discreteTopology
  refine ⟨⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun y => ?_⟩,
    (hc.isClosedEmbedding hι).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    (ContinuousLinearEquiv.refl ℝ _) (chartAt _ y) (chartAt ℍ0 (ι y)) (mem_chart_source _ y)
    (mem_chart_source _ (ι y)) (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.chart_mem_maximalAtlas (ι y)) ?_
  intro u hu
  have hs := ((chartAt (EuclideanSpace ℝ (Fin 0)) y).extend (𝓡 0)).map_target hu
  rw [OpenPartialHomeomorph.extend_source, chartAt_source_zero] at hs
  rw [Function.comp_apply, Function.comp_apply, mem_singleton_iff.mp hs]
  change extChartAt 𝓑0 (ι y) (ι y) = _
  rw [extChartAt_self_eq_zero_of_mem_boundary (hb (mem_range_self y)), Subsingleton.elim u 0]
  rfl

end FramedOneTransfer
