import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.StateSum
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.CoreData
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# The knot `5₂` in the join of two cycles

A grid diagram with seven columns has the three-strand word of `5₂` as its closed word, and
stellar moves make its arcs in the join of two cycles a full subcomplex of another triangulation.
-/

namespace Canon.FiveTwo.Certificate

open FacetComplex

/-- A grid diagram of the knot `5₂`. -/
def grid : GridDiagram 7 where
  O := ⟨![0, 1, 6, 4, 5, 3, 2], ![0, 1, 6, 5, 3, 4, 2], by decide, by decide⟩
  X := ⟨![3, 5, 2, 1, 0, 6, 4], ![4, 3, 2, 0, 6, 1, 5], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word of the grid diagram is the word of `5₂`. -/
theorem closureDiagram_grid : grid.closureWord.closureDiagram = word.closureDiagram := by
  have key : ∀ {m : ℕ} (w : BraidWord m), m = 3 →
      w.map (Prod.map Fin.val id) = word.map (Prod.map Fin.val id) →
      w.closureDiagram = word.closureDiagram := by
    rintro m w rfl h
    rw [List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) h]
  exact key _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000 in -- the kernel follows nine hundred moves
/-- The moves are allowed and give this result. -/
theorem coreStep : applyMoves 192 coreMoves (joinFacets 7, grid.joinEdges) =
    some (fullFacets, fullEdges) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 192 fullFacets fullEdges (joinFacets 7) grid.joinEdges :=
  isPairHomeomorphic_of_applyMoves coreStep

end Canon.FiveTwo.Certificate
