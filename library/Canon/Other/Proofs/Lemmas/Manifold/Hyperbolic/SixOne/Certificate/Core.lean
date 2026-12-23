import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.CoreData
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# The knot `6₁` in the join of two cycles

A grid diagram with nine columns has the four-strand word of `6₁` as its closed word, and stellar
moves make its arcs in the join of two cycles a full subcomplex of a smaller triangulation.
-/

namespace Canon.SixOne.Certificate

open FacetComplex

/-- A grid diagram of the knot `6₁`. -/
def grid : GridDiagram 9 where
  O := ⟨![4, 1, 3, 5, 6, 2, 8, 0, 7], ![7, 1, 5, 2, 0, 3, 4, 8, 6], by decide, by decide⟩
  X := ⟨![0, 6, 7, 8, 4, 5, 3, 2, 1], ![0, 8, 7, 6, 4, 5, 1, 2, 3], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word of the grid diagram is the word of `6₁`. -/
theorem closureDiagram_grid : grid.closureWord.closureDiagram = word.closureDiagram := by
  have key : ∀ {m : ℕ} (w : BraidWord m), m = 4 →
      w.map (Prod.map Fin.val id) = word.map (Prod.map Fin.val id) →
      w.closureDiagram = word.closureDiagram := by
    rintro m w rfl h
    rw [List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) h]
  exact key _ (by decide +kernel) (by decide +kernel)

/-- The moves are allowed and give this result. -/
theorem coreStep : applyMoves 192 coreMoves (joinFacets 9, grid.joinEdges) =
    some (fullFacets, fullEdges) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 192 fullFacets fullEdges (joinFacets 9) grid.joinEdges :=
  isPairHomeomorphic_of_applyMoves coreStep

end Canon.SixOne.Certificate
