/-
First lemmas: transversality for semilinear equations.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Fredholm

/-!
# Transversality for semilinear equations: first lemmas
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The smooth sections of an operator with compact inclusions form a separable completion. -/
theorem SolvableOperator.separableSpace_completion (hT : SolvableOperator T) :
    TopologicalSpace.SeparableSpace (Completion S) := by
  have hsep : TopologicalSpace.IsSeparable (Set.range hT.inclusion) := by
    have hc : Set.range hT.inclusion ⊆ ⋃ n : ℕ, hT.inclusion '' Metric.closedBall 0 n := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact Set.mem_iUnion.2 ⟨n, x, by simpa using hn, rfl⟩
    refine (TopologicalSpace.IsSeparable.iUnion fun n => ?_).mono hc
    exact ((hT.isCompactOperator_inclusion.isCompact_closure_image_closedBall
      (n : ℝ)).isSeparable).mono subset_closure
  have huniv : TopologicalSpace.IsSeparable (Set.univ : Set (Completion S)) := by
    refine hsep.closure.mono fun x _ => ?_
    refine closure_mono ?_ (hT.denseRange_embed 0 x)
    rintro _ ⟨u, rfl⟩
    exact ⟨hT.embed 1 u, hT.inclusion_embed 0 u⟩
  exact TopologicalSpace.isSeparable_univ_iff.1 huniv

end SpectralFlow
