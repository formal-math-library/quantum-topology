/-
A disjoint union of orientation-preserving homeomorphisms preserves orientation.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold.Orientation.Sum
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Disjoint unions of orientation-preserving homeomorphisms

The chart condition at a point of a summand is the one of that summand.
-/

open scoped Manifold Topology
open Module Set

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I 1 N']
  {oM : Orientation I M} {oM' : Orientation I M'} {oN : Orientation I N} {oN' : Orientation I N'}

/-- A disjoint union of orientation-preserving homeomorphisms of manifolds without boundary
preserves orientation. -/
theorem HomeomorphPreserves.sumCongr {f : M ≃ₜ N} {g : M' ≃ₜ N'}
    (hf : oM.HomeomorphPreserves oN f) (hg : oM'.HomeomorphPreserves oN' g) :
    (oM.sum oM').HomeomorphPreserves (oN.sum oN') (f.sumCongr g) := by
  rintro (x | x) -
  · have : Nonempty H := ⟨chartAt H x x⟩
    obtain ⟨A, U, G, hA, hU, hs, hm, hG, hv⟩ := hf x BoundarylessManifold.isInteriorPoint
    refine ⟨A, Sum.inl '' U, fun p => G (Sum.elim id (fun _ => x) p.1, p.2), hA,
      isOpenMap_inl.image_mem_nhds hU, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h := hs hy
      rw [extChartAt_source] at h ⊢
      rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨y, h, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h := hm hy
      rw [extChartAt_source] at h ⊢
      change (Sum.inl (f y) : N ⊕ N') ∈ (chartAt H (Sum.inl (f x) : N ⊕ N')).source
      rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨_, h, rfl⟩
    · refine hG.comp (((continuous_id.sumElim continuous_const).comp continuous_fst).prodMk
        continuous_snd).continuousOn ?_
      rintro ⟨_, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
      exact ⟨hy, ht⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨h0, h1, ht⟩ := hv y hy
      change G (y, 0) = extChartAt I (Sum.inl (f x)) (Sum.inl (f y) : N ⊕ N') ∧
        G (y, 1) - extChartAt I (Sum.inl (f x)) (Sum.inl (f x) : N ⊕ N') =
          A (extChartAt I (Sum.inl x) (Sum.inl y : M ⊕ M') -
            extChartAt I (Sum.inl x) (Sum.inl x : M ⊕ M')) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          G (y, t) = extChartAt I (Sum.inl (f x)) (Sum.inl (f x) : N ⊕ N') ↔
            (Sum.inl y : M ⊕ M') = Sum.inl x
      simp only [extChartAt_inl_apply]
      exact ⟨h0, h1, fun t htI => (ht t htI).trans Sum.inl_injective.eq_iff.symm⟩
  · have : Nonempty H := ⟨chartAt H x x⟩
    obtain ⟨A, U, G, hA, hU, hs, hm, hG, hv⟩ := hg x BoundarylessManifold.isInteriorPoint
    refine ⟨A, Sum.inr '' U, fun p => G (Sum.elim (fun _ => x) id p.1, p.2), hA,
      isOpenMap_inr.image_mem_nhds hU, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h := hs hy
      rw [extChartAt_source] at h ⊢
      rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨y, h, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h := hm hy
      rw [extChartAt_source] at h ⊢
      change (Sum.inr (g y) : N ⊕ N') ∈ (chartAt H (Sum.inr (g x) : N ⊕ N')).source
      rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact ⟨_, h, rfl⟩
    · refine hG.comp (((continuous_const.sumElim continuous_id).comp continuous_fst).prodMk
        continuous_snd).continuousOn ?_
      rintro ⟨_, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
      exact ⟨hy, ht⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨h0, h1, ht⟩ := hv y hy
      change G (y, 0) = extChartAt I (Sum.inr (g x)) (Sum.inr (g y) : N ⊕ N') ∧
        G (y, 1) - extChartAt I (Sum.inr (g x)) (Sum.inr (g x) : N ⊕ N') =
          A (extChartAt I (Sum.inr x) (Sum.inr y : M ⊕ M') -
            extChartAt I (Sum.inr x) (Sum.inr x : M ⊕ M')) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          G (y, t) = extChartAt I (Sum.inr (g x)) (Sum.inr (g x) : N ⊕ N') ↔
            (Sum.inr y : M ⊕ M') = Sum.inr x
      simp only [extChartAt_inr_apply]
      exact ⟨h0, h1, fun t htI => (ht t htI).trans Sum.inr_injective.eq_iff.symm⟩

end Manifold.Orientation
