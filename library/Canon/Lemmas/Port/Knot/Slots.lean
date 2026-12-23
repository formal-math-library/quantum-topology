import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-!
# Slots of a diagram code

Passing straight through a crossing is an involution without fixed slots that exchanges incoming
and outgoing slots, as following an edge does.
-/

namespace Port

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

lemma opposite_involutive : Function.Involutive D.opposite := by
  rintro ⟨c, s⟩
  simp only [opposite, Prod.mk.injEq, true_and]
  revert s
  decide

lemma opposite_ne (x : Fin D.numCrossings × Fin 4) : D.opposite x ≠ x := by
  obtain ⟨c, s⟩ := x
  simp only [opposite, ne_eq, Prod.mk.injEq, true_and]
  revert s
  decide

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

lemma isOutgoing_edge (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (D.edge x) = !D.isOutgoing x :=
  D.edge_outgoing x

lemma isOutgoing_opposite (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (D.opposite x) = !D.isOutgoing x := by
  obtain ⟨c, s⟩ := x
  simp only [isOutgoing, UnorientedDiagram.opposite]
  generalize D.isPositive c = p
  revert p s
  decide

end LinkDiagram

end Port
