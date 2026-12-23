/-
Fundamental cycles are rigid: multiples, the opposite orientation, compactness.
-/
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# Rigidity of fundamental cycles

A fundamental cycle of an oriented manifold of positive dimension represents, at every interior
point, a generator of the local homology group.  Hence, on a manifold with an interior point,

* the zero chain is not a fundamental cycle, and the only multiple of a fundamental cycle which
  is a fundamental cycle is the cycle itself (`Manifold.IsFundamentalCycle.zsmul_iff`);
* a fundamental cycle is not a fundamental cycle for the opposite orientation
  (`Manifold.IsFundamentalCycle.not_neg_orientation`);

and a manifold with a fundamental cycle is compact (`Manifold.IsFundamentalCycle.compactSpace`):
an interior point away from the simplices of a chain would see the chain as zero.
-/

open scoped Manifold
open Module AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Orientation I M} {d : ℕ} {z : singularChain M (d + 1)}

/-- A multiple `N z` of a fundamental cycle `z` of a manifold with an interior point is a
fundamental cycle, for the same orientation, only for `N = 1`. -/
theorem IsFundamentalCycle.zsmul_iff (hz : IsFundamentalCycle o z) {x : M}
    (hx : I.IsInteriorPoint x) {N : ℤ} : IsFundamentalCycle o (N • z) ↔ N = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]; exact hz⟩
  obtain ⟨w, u, hu, hw⟩ := IsLocalCycleAt.homologousRel hz.1 hx (h.2.2 x hx) (hz.2.2 x hx)
  by_contra hN
  refine IsLocalCycleAt.zsmul_not_homologousRel_zero hz.1 hx (hz.2.2 x hx) (N := N - 1)
    (sub_ne_zero.2 hN) ⟨w, u, hu, ?_⟩
  rw [hw]
  module

/-- A fundamental cycle of a manifold with an interior point is not the zero chain. -/
theorem IsFundamentalCycle.ne_zero (hz : IsFundamentalCycle o z) {x : M}
    (hx : I.IsInteriorPoint x) : z ≠ 0 := by
  rintro rfl
  exact IsLocalCycleAt.not_homologousRel_zero hz.1 hx (hz.2.2 x hx) (HomologousRel.refl _ _)

/-- A fundamental cycle of a manifold with an interior point is not a fundamental cycle for the
opposite orientation. -/
theorem IsFundamentalCycle.not_neg_orientation (hz : IsFundamentalCycle o z) {x : M}
    (hx : I.IsInteriorPoint x) : ¬ IsFundamentalCycle (-o) z := by
  intro h
  obtain ⟨w, u, hu, hw⟩ := IsLocalCycleAt.homologousRel h.1 hx (h.2.2 x hx) (hz.neg.2.2 x hx)
  refine IsLocalCycleAt.zsmul_not_homologousRel_zero hz.1 hx (hz.2.2 x hx) (N := 2)
    (by norm_num) ⟨w, u, hu, ?_⟩
  rw [hw]
  module

/-- **A manifold with a fundamental cycle is compact.**  The simplices of a fundamental cycle
cover the interior of the manifold, which is dense: at an interior point off the simplices the
cycle would be homologous to zero relative to the complement of the point. -/
theorem IsFundamentalCycle.compactSpace (hz : IsFundamentalCycle o z) : CompactSpace M := by
  have hK : IsCompact (⋃ σ ∈ z.support, Set.range (SingularSimplex.toMap σ)) :=
    z.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
  have hsub : I.interior M ⊆ ⋃ σ ∈ z.support, Set.range (SingularSimplex.toMap σ) := by
    intro x hx
    by_contra hxK
    refine IsLocalCycleAt.not_homologousRel_zero hz.1 hx (hz.2.2 x hx) (HomologousRel.of_mem ?_)
    exact (mem_singularChainsIn_iff z).2 fun σ hσ t hxt =>
      hxK (Set.mem_biUnion hσ ⟨t, hxt⟩)
  refine ⟨hK.of_isClosed_subset isClosed_univ ?_⟩
  rw [← (I.dense_interior (M := M)).closure_eq]
  exact closure_minimal hsub hK.isClosed

end Manifold
