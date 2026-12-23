import Canon.Lemmas.Port.Knot.ClassesTransport
import Canon.Lemmas.Port.Knot.StateCircles
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Counting classes under two involutions

For two involutions the class of a point consists of the points met by applying them alternately,
so classes can be counted as the points that are least on their alternating path. This is how the
state circles of small diagrams are computed.
-/

open Finset Function

namespace Port

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- A diagram with a crossing or a free circle has a circle in every state. -/
theorem one_le_stateCircles (h : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0)
    (B : Finset (Fin D.numCrossings)) : 1 ≤ D.stateCircles B := by
  rcases h with h | h
  · have : 0 < numClassesUnder D.edge (D.smoothPartner B) :=
      card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (⟨0, Nat.pos_of_ne_zero h⟩, 0))⟩
    unfold stateCircles; omega
  · unfold stateCircles; omega

end UnorientedDiagram

end Port
