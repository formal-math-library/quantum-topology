import Canon.Other.Proofs.Knot.Diagram.Unknotted
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents

/-!
# Knot codes without crossings

A knot code without crossings is one free circle, so it is unknotted.

## Main results

* `Canon.UnorientedDiagram.isUnknotted_of_numCrossings_eq_zero`
-/

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A knot code without crossings is unknotted: it is one free circle. -/
theorem isUnknotted_of_numCrossings_eq_zero (hK : D.IsKnotDiagram) (h : D.numCrossings = 0) :
    D.IsUnknotted := by
  have hz : numClassesUnder D.edge D.opposite = 0 :=
    Finset.card_eq_zero.2 (Finset.image_eq_empty.2 (Finset.univ_eq_empty_iff.2
      ⟨fun x => (h ▸ x.1 : Fin 0).elim0⟩))
  have hc : D.numFreeCircles = 1 := by
    simp only [IsKnotDiagram, numComponents, hz, zero_add] at hK
    exact hK
  have hiso : (LinkDiagram.circles 1).toUnorientedDiagram.IsIso D :=
    ⟨hc.symm, finCongr h.symm, fun _ => false, fun x => x.1.elim0⟩
  refine ⟨hK, Link.unlink 1, ⟨_, hiso, fun _ => false, Link.unlink 1, ?_,
    KnotExample.circles_isProjectionOf_unlink 1⟩, Link.isIsotopicUnoriented_refl _⟩
  rw [Link.reverseComponents_false]
  exact Link.isIsotopic_refl _

end Canon.UnorientedDiagram
