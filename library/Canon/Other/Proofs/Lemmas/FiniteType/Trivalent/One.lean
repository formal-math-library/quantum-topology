import Canon.Other.Proofs.FiniteType.Jacobi.TrivalentAlgebra

/-!
# The empty trivalent graph

The empty graph has cross product weight one, so it is not zero.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram LeggedGraph

/-- The cross product weight of the empty graph is one. -/
theorem trivalentWeight_one (R : Type) [CommRing R] :
    trivalentWeight R (1 : TrivalentSpace R) = 1 := by
  show trivalentWeight R (TrivalentSpace.ofLegged (cls R emptyLegged)) = 1
  rw [cls, TrivalentSpace.ofLegged, weaken_mk, trivalentWeight_mk]
  have h : (emptyLegged.toDiagram).crossProductWeight = 1 := by
    have hv : IsEmpty (Fin (Fintype.card Empty)) := by
      rw [Fintype.card_empty]
      infer_instance
    have : IsEmpty emptyLegged.toDiagram.Ends :=
      ⟨fun a => by
        rcases a with ⟨w, _⟩ | ⟨x, p⟩ | j
        · exact hv.elim w
        · exact p.elim0
        · exact hv.elim j⟩
    simp [crossProductWeight, labelWeight]
  rw [h, Int.cast_one]

/-- The empty graph is not zero. -/
theorem trivalentSpace_one_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    (1 : TrivalentSpace R) ≠ 0 := fun h => by
  have := trivalentWeight_one R
  rw [h, map_zero] at this
  exact zero_ne_one this

end Canon.FiniteType
