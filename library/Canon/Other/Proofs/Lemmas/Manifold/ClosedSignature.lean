import Canon.Other.Proofs.Lemmas.Manifold.Cup.Evaluation
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClopenParts

/-!
# The signature of a closed four-manifold is unique

Two fundamental cycles of a closed oriented four-manifold differ by a boundary, so they give one
form on cocycles, and one signature.

## Main results

* `Canon.HasSignature.unique`
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [T2Space M] [CompactSpace M]

/-- All fundamental cycles of a closed four-manifold give one form on cocycles. -/
theorem IsFundamentalCycle.cupEvaluation_eq [IsManifold (𝓡 4) 1 M]
    {o : ManifoldOrientation (𝓡 4) M} {c c' : singularChains M 4} (hc : IsFundamentalCycle o c)
    (hc' : IsFundamentalCycle o c') {a b : SingularSimplex M 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles ((𝓡 4).boundary M))
    (hb : b ∈ relativeTwoCocycles ((𝓡 4).boundary M)) :
    cupEvaluation c a b = cupEvaluation c' a b := by
  have h1 : singularBoundary M 3 c = 0 := hc.isSingularCycle
  have h2 : singularBoundary M 3 c' = 0 := hc'.isSingularCycle
  have hz : singularBoundary M 3 (c' - c) = 0 := by rw [map_sub, h1, h2, sub_zero]
  obtain ⟨e, he⟩ := exists_boundary_eq_of_isNullAway (m := 3) hz fun q ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    refine ⟨x, rfl, ?_⟩
    obtain ⟨σ, s, p, hσ, hp⟩ := hc.2 x (BoundarylessManifold.isInteriorPoint)
    obtain ⟨σ', s', p', hσ', hp'⟩ := hc'.2 x (BoundarylessManifold.isInteriorPoint)
    have hn := hσ'.isNullAway_sub' (mem_interior_iff_mem_nhds.1
      (ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint)) hσ
    have h := (show IsNullAway ({x} : Set M) (c' - s' • σ'.toChain) from ⟨p', hp'⟩).add
      (hn.sub (show IsNullAway ({x} : Set M) (c - s • σ.toChain) from ⟨p, hp⟩))
    convert h using 1
    abel
  rw [← add_sub_cancel c c', ← he, cupEvaluation_add, cupEvaluation_singularBoundary ha hb,
    add_zero]

/-- A closed oriented four-manifold has at most one signature. -/
theorem HasSignature.unique [IsManifold (𝓡 4) ∞ M] {o : ManifoldOrientation (𝓡 4) M} {k k' : ℤ}
    (h : HasSignature o k) (h' : HasSignature o k') : k = k' := by
  obtain ⟨c, hc, V, _, hex, rfl⟩ := h
  obtain ⟨c', hc', V', _, hex', rfl⟩ := h'
  have e : relativeCupForm ((𝓡 4).boundary M) c' = relativeCupForm ((𝓡 4).boundary M) c :=
    LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ hc'.cupEvaluation_eq hc a.2 b.2
  simp only [e, formSignature] at hex' ⊢
  rw [le_antisymm (sigPos_le_of_exhausts _ hex') (sigPos_le_of_exhausts _ hex),
    le_antisymm (sigNeg_le_of_exhausts _ hex') (sigNeg_le_of_exhausts _ hex)]

end Canon

end
