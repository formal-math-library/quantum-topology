import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.TreeAction
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.OfAction
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Surfaces of ideal points

In an irreducible manifold the reduced surface of the action at a lift of an ideal point has no
sphere component, as every two-sided sphere bounds a ball.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff MatrixGroups

namespace Canon.CharacterVariety

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {P : Ideal (coordinateRing (FundamentalGroup M x₀))} [P.IsPrime]
  {x : ValuationSubring P.ResidueField} {Q : Ideal (representationRing (FundamentalGroup M x₀))}
  [Q.IsPrime] {y : ValuationSubring Q.ResidueField}

/-- At a lift of an ideal point of an irreducible manifold some surface whose pieces fix vertices
and edges has no compressing disc, no sphere component and no component parallel to the boundary;
it misses a labelled boundary. -/
theorem IsLift.exists_reduced_surface [CompactSpace M] (hM : Canon.IsIrreducible M)
    (h : IsLift P x Q y) {W₀ : Set M}
    (L₀ : Labelling (fun g (v : BassSerreTree.Vertex y) => tautologicalRepresentation Q g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = manifoldBoundary 3 M) :
    ∃ S : Set M, PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S ∧
      IsSmoothTwoSidedSurface S ∧ S.Nonempty ∧ S ∩ W₀ = ∅ ∧ ¬ IsCompressibleSurface S ∧
      ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S x) := by
  have := hM.1.t2Space
  have := h.isIdealPoint_lift.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨S, hfix, hS, hne, hd, hc, -, hred⟩ := BassSerreTree.exists_reduced_surface
    (tautologicalRepresentation Q) h.isNontrivialAction L₀ hW₀
  exact ⟨S, hfix, hS, hne, hd, hc, fun z hz => ⟨⟨fun e => (hred z hz).1 ⟨e⟩
    (hM.2 _ ⟨e⟩ (hS.component z).isTwoSided)⟩, (hred z hz).2⟩⟩

end Canon.CharacterVariety
