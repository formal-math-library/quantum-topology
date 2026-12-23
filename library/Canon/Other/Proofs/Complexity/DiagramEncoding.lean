import Canon.Other.Proofs.Complexity.Encoding
import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.List.FinRange

/-!
# Codes of link diagrams by bit strings

A diagram is written as a planar diagram code: the free circles in unary, then, crossing by
crossing and slot by slot, the slot at the other end of the edge. An oriented diagram also carries
one bit for the sign of each crossing. With `n` crossings and `k` free circles the code has
`O(k + n log (n + 1))` bits, so that its length measures the crossings and the free circles.

## Main definitions

* `Canon.UnorientedDiagram.code`: the code of an unoriented diagram.
* `Canon.LinkDiagram.code`: the code of an oriented diagram.
-/

namespace Canon

open Complexity Computability

/-- The code of a slot: the number of its crossing and its place round that crossing. -/
def slotCode {n : ℕ} (x : Fin n × Fin 4) : List Bool :=
  pairCode (encodeNat x.1) (encodeNat x.2)

namespace UnorientedDiagram

/-- The partners of the slots, listed crossing by crossing and slot by slot. -/
def partnerList (D : UnorientedDiagram) : List (Fin D.numCrossings × Fin 4) :=
  ((List.finRange D.numCrossings).flatMap fun c => (List.finRange 4).map fun s => (c, s)).map
    D.edge

/-- The string encoding of an unoriented diagram by its planar diagram code: the number of free
circles in unary, paired with the list of the partners of all the slots, each written by the
binary numbers of its crossing and of its place there.

-/
def code (D : UnorientedDiagram) : List Bool :=
  pairCode (unaryEncodeNat D.numFreeCircles) (listCode slotCode D.partnerList)

end UnorientedDiagram

namespace LinkDiagram

/-- The string encoding of an oriented diagram: the bits saying which crossings are positive, in
order, paired with the code of the underlying unoriented diagram.

-/
def code (D : LinkDiagram) : List Bool :=
  pairCode (List.ofFn D.isPositive) D.toUnorientedDiagram.code

end LinkDiagram

end Canon
