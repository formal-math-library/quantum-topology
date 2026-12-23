import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The one-point manifold as a submanifold

The one-point space `EuclideanSpace ℝ (Fin 0)` is a manifold of dimension `0`. Its map to the
origin of a normed space and its map to the left endpoint of the interval `[0, 1]` are smooth
embeddings.
-/

open scoped Manifold ContDiff

open Set

namespace Manifold

/-- The map from the one-point manifold to the origin of a normed space is a smooth embedding. -/
theorem isSmoothEmbedding_const_zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, E) n
      (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : E)) := by
  refine ⟨(IsImmersionOfComplement.isImmersion (F := E) fun x => ?_), .of_subsingleton _⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuousAt_const
    (ContinuousLinearEquiv.uniqueProd ℝ _ _) (chartAt _ x) (chartAt _ 0)
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u _
  simp [chartAt_self_eq]

/-- The map from the one-point manifold to the left endpoint of the interval `[0, 1]` is a smooth
embedding. -/
theorem isSmoothEmbedding_const_bot_Icc {n : ℕ∞ω} :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1) n
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) := by
  refine ⟨(IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun u => ?_),
    .of_subsingleton _⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuousAt_const
    (ContinuousLinearEquiv.uniqueProd ℝ _ _) (chartAt _ u) (chartAt _ ⊥)
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_
  intro v _
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    Icc_chartedSpaceChartAt_of_le_top (by simp),
    IccLeftChart_extend_bot]
  simp

end Manifold
