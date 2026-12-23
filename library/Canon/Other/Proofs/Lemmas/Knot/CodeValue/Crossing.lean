import Canon.Other.Proofs.Lemmas.Knot.CodeValue.State
import Canon.Other.Proofs.Knot.Diagram.Basic

/-!
# The state of a diagram code

Each crossing is a vertex whose diagram is one crossing with all four ends turned upwards, its
slots read clockwise; each free circle is a vertex without slots that holds a circle. The strands
and the free circles may carry colours; without any, all of them have the same one.
-/

namespace Canon.LinkDiagram

open SlicedTangle CodeValue

/-- A colour for the edge at each slot of a code, constant along every strand, and for each free
circle. -/
class Colouring (D : LinkDiagram) (κ : outParam Type) where
  /-- The colour of the edge at a slot. -/
  colour : Fin D.numCrossings × Fin 4 → κ
  colour_edge : ∀ x, colour (D.edge x) = colour x
  colour_opposite : ∀ x, colour (D.opposite x) = colour x
  /-- The colour of a free circle. -/
  circleColour : Fin D.numFreeCircles → κ

/-- An uncoloured code has one colour for everything. -/
instance (priority := low) Colouring.uncoloured (D : LinkDiagram) : D.Colouring Unit :=
  ⟨fun _ => (), fun _ => rfl, fun _ => rfl, fun _ => ()⟩

variable (D : LinkDiagram) {κ : Type} [D.Colouring κ]

/-- The colour of the edge at a slot. -/
abbrev colour (x : Fin D.numCrossings × Fin 4) : κ := Colouring.colour x

theorem colour_edge (x : Fin D.numCrossings × Fin 4) : D.colour (D.edge x) = D.colour x :=
  Colouring.colour_edge x

theorem colour_opposite (c : Fin D.numCrossings) (s : Fin 4) :
    D.colour (c, s + 2) = D.colour (c, s) :=
  Colouring.colour_opposite (c, s)

/-- The colours of the free circles. -/
def circleColours : Multiset κ := Finset.univ.val.map (Colouring.circleColour (D := D))

theorem card_circleColours : Multiset.card D.circleColours = D.numFreeCircles := by
  simp [circleColours]

theorem circleColours_uncoloured (D : LinkDiagram) :
    D.circleColours = Multiset.replicate D.numFreeCircles () :=
  Multiset.eq_replicate.2 ⟨D.card_circleColours, fun _ _ => rfl⟩

/-- The end at a slot: upward when the edge leaves the crossing there. -/
def slotEnd (x : Fin D.numCrossings × Fin 4) : End κ := (D.colour x, D.isOutgoing x)

/-- The slots of a crossing, read clockwise from the incoming one on the left. -/
def crossingSlots (c : Fin D.numCrossings) : List (Fin D.numCrossings × Fin 4) :=
  if D.isPositive c then [(c, 3), (c, 2), (c, 1), (c, 0)] else [(c, 0), (c, 3), (c, 2), (c, 1)]

/-- The colour of the strand from the lower left of a crossing drawn upwards. -/
abbrev leftColour (c : Fin D.numCrossings) : κ := D.colour (c, if D.isPositive c then 3 else 0)

/-- The colour of the strand from the lower right of a crossing drawn upwards. -/
abbrev rightColour (c : Fin D.numCrossings) : κ := D.colour (c, if D.isPositive c then 2 else 3)

theorem map_crossingSlots (c : Fin D.numCrossings) :
    (D.crossingSlots c).map D.slotEnd =
      [(D.leftColour c, false), (D.rightColour c, true), (D.leftColour c, true),
        (D.rightColour c, false)] := by
  have h₀ : D.colour (c, 2) = D.colour (c, 0) := D.colour_opposite c 0
  have h₁ : D.colour (c, 3) = D.colour (c, 1) := D.colour_opposite c 1
  unfold crossingSlots leftColour rightColour
  cases h : D.isPositive c <;> simp [slotEnd, isOutgoing, h, h₀, h₁]

/-- The vertex at a crossing. -/
def crossingVertex (c : Fin D.numCrossings) : Vertex D.slotEnd where
  slots := D.crossingSlots c
  word := [⟨[], .cup (D.leftColour c, false), []⟩,
    ⟨[(D.leftColour c, false), (D.leftColour c, true)], .cup (D.rightColour c, true), []⟩,
    ⟨[(D.leftColour c, false)],
      .crossing (D.leftColour c, true) (D.rightColour c, true) (D.isPositive c),
      [(D.rightColour c, false)]⟩]
  isPath := by
    rw [D.map_crossingSlots]
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

/-- A vertex without slots that holds a circle of colour `k`. -/
def circleVertex (k : κ) : Vertex D.slotEnd where
  slots := []
  word := [⟨[], .cup (k, true), []⟩, ⟨[], .cap (k, true), []⟩]
  isPath := by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- The edges of a diagram, reversing the ends. -/
def codeEdges : Edges D.slotEnd where
  partner := D.edge
  partner_partner := D.edge_edge
  partner_ne := D.edge_ne
  flip x := Prod.ext (D.colour_edge x) (D.edge_outgoing x)

/-- The state of a diagram. -/
def codeState : State D.slotEnd :=
  ↑((List.finRange D.numCrossings).map
      fun c => (⟦D.crossingVertex c⟧ : Quotient (rotSetoid D.slotEnd))) +
    D.circleColours.map fun k => (⟦D.circleVertex k⟧ : Quotient (rotSetoid D.slotEnd))

/-- The state of an uncoloured diagram as one list of vertices. -/
theorem codeState_uncoloured (D : LinkDiagram) :
    D.codeState = ↑(((List.finRange D.numCrossings).map D.crossingVertex ++
      List.replicate D.numFreeCircles (D.circleVertex ())).map
        fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) := by
  rw [codeState, circleColours_uncoloured, Multiset.map_replicate, List.map_append, List.map_map,
    List.map_replicate, ← Multiset.coe_add, Multiset.coe_replicate]
  rfl

/-- The word `w` is a value of the diagram. -/
def HasValue (w : Word κ) : Prop := Value D.codeEdges D.codeState w

end Canon.LinkDiagram
