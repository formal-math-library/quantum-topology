import Canon.Other.Proofs.Knot.Tangle.Diagram

/-!
# Codes of strands and kinks

Codes of one strand in either direction, of two upward strands and of an upward strand with one
curl of either sign.
-/

namespace Canon

namespace VirtualTangleDiagram

/-- One strand through the box; `up` says that it runs upwards. -/
def oneStrand (up : Bool) : VirtualTangleDiagram 2 where
  numCrossings := 0
  numFreeCircles := 0
  edge := ⟨Sum.map id ![1, 0], Sum.map id ![1, 0],
    by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := fun c => c.elim0
  isInward := ![up, !up]
  edge_outgoing := by revert up; decide

/-- Two strands running upwards side by side. -/
def twoStrands : VirtualTangleDiagram 4 where
  numCrossings := 0
  numFreeCircles := 0
  edge := ⟨Sum.map id ![3, 2, 1, 0], Sum.map id ![3, 2, 1, 0],
    by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := fun c => c.elim0
  isInward := ![true, true, false, false]
  edge_outgoing := by decide

/-- The edges of an upward strand with a loop on its right: for a positive crossing the first
visit is the upper one, for a negative one the lower. -/
def kinkEdge (p : Bool) : (Fin 1 × Fin 4) ⊕ Fin 2 → (Fin 1 × Fin 4) ⊕ Fin 2
  | .inl x => if p then ![.inl (0, 1), .inl (0, 0), .inr 1, .inr 0] x.2
      else ![.inr 0, .inl (0, 2), .inl (0, 1), .inr 1] x.2
  | .inr i => if p then ![.inl (0, 3), .inl (0, 2)] i else ![.inl (0, 0), .inl (0, 3)] i

/-- An upward strand with a curl of the given sign. -/
def kink (p : Bool) : VirtualTangleDiagram 2 where
  numCrossings := 1
  numFreeCircles := 0
  edge := ⟨kinkEdge p, kinkEdge p,
    by revert p; unfold Function.LeftInverse; decide,
    by revert p; unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by revert p; decide
  edge_ne := by revert p; decide
  isPositive := fun _ => p
  isInward := ![true, false]
  edge_outgoing := by revert p; decide

end VirtualTangleDiagram

end Canon
