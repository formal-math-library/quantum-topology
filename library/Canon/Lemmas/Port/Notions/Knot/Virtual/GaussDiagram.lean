import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation

/-!
# Gauss diagrams

A Gauss diagram records, on oriented circles, where a link diagram meets each of its crossings,
with an arrow from the upper visit to the lower one and the sign of the crossing. Only the cyclic
order of the end points on each circle matters, so it is given by a successor permutation.
-/

namespace Port

/-- A Gauss diagram on finitely many oriented circles: `next` sends an end of an arrow to the
following end on the same circle, the end `(a, true)` is the tail of the arrow `a` and
`(a, false)` its head, and every arrow has a sign.

-/
structure GaussDiagram where
  /-- The number of arrows. -/
  numArrows : ℕ
  /-- The number of circles that hold no end of an arrow. -/
  numEmptyCircles : ℕ
  /-- The next end point along the oriented circle. -/
  next : Equiv.Perm (Fin numArrows × Bool)
  /-- Whether an arrow has sign `+1`. -/
  isPositive : Fin numArrows → Bool

namespace GaussDiagram

variable (G : GaussDiagram)

/-- The sign of an arrow, `+1` or `-1`.
-/
def sign (a : Fin G.numArrows) : ℤ := if G.isPositive a then 1 else -1

/-- The slot by which the given visit leaves its crossing. -/
def outEnd (v : Fin G.numArrows × Bool) : Fin G.numArrows × Fin 4 :=
  (v.1, if v.2 then (if G.isPositive v.1 then 1 else 3) else 2)

/-- The slot by which the given visit enters its crossing. -/
def inEnd (v : Fin G.numArrows × Bool) : Fin G.numArrows × Fin 4 :=
  (v.1, if v.2 then (if G.isPositive v.1 then 3 else 1) else 0)

/-- Follows an edge of the crossings of a Gauss diagram, joined in their cyclic orders. -/
def edgeFun (x : Fin G.numArrows × Fin 4) : Fin G.numArrows × Fin 4 :=
  let v := (x.1, ![false, true, false, true] x.2)
  if x = G.outEnd v then G.inEnd (G.next v) else G.outEnd (G.next.symm v)

end GaussDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The visit of a crossing to which a slot belongs; `true` is the upper one. -/
def visitOfSlot (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  (x.1, ![false, true, false, true] x.2)

lemma isOutgoing_inSlot (c : Fin D.numCrossings) (b : Bool) :
    D.isOutgoing (c, D.inSlot c b) = false := by
  cases b <;> cases h : D.isPositive c <;> simp [isOutgoing, inSlot, h]

end LinkDiagram

end Port
