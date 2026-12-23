import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fox colourings of a diagram

A colour is given to every edge-end, the same at both ends of an edge. The upper strand keeps its
colour through a crossing, so that colours are really given to the arcs of the diagram, and at
each crossing twice the upper colour is the sum of the two lower ones. A free circle is one arc
more, with a colour of its own.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The conditions of a Fox colouring at the crossings: edges and upper strands keep their colour,
and twice the upper colour is the sum of the two lower ones. -/
def IsCrossingColouring (p : ℕ) (f : Fin D.numCrossings × Fin 4 → ZMod p) : Prop :=
  (∀ x, f (D.edge x) = f x) ∧ (∀ c, f (c, 1) = f (c, 3)) ∧
    ∀ c, 2 * f (c, 1) = f (c, 0) + f (c, 2)

/-- A Fox `p`-colouring of a diagram: a colour modulo `p` on every arc, that is on every edge-end
and on every free circle, constant along edges and along the upper strand of each crossing, such
that at every crossing twice the upper colour is the sum of the two lower colours.

-/
def IsFoxColouring (p : ℕ)
    (f : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → ZMod p) : Prop :=
  D.IsCrossingColouring p (f ∘ Sum.inl)

/-- The number of Fox `p`-colourings of a diagram, constant ones included.

-/
noncomputable def numFoxColourings (p : ℕ) : ℕ :=
  Nat.card {f // D.IsFoxColouring p f}

end Canon.UnorientedDiagram
