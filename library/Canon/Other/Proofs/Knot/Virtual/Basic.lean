import Canon.Other.Proofs.Knot.Virtual.GaussDiagram

/-!
# Virtual links

A virtual link is a Gauss diagram up to the moves that the three Reidemeister moves induce on
Gauss diagrams. The diagrams met on the way need not come from diagrams in the plane.
-/

namespace Canon

namespace GaussDiagram

variable (G G' : GaussDiagram)

/-- Two end points that follow one another on a circle, in either order. -/
def AreAdjacent (x y : Fin G.numArrows × Bool) : Prop := G.next x = y ∨ G.next y = x

/-- The diagram `G'` is `G` with the arrows in `S` rubbed out: the arrows left keep their signs
and their cyclic order, and no circle is lost or gained.
-/
def IsErasure (S : Finset (Fin G.numArrows)) : Prop :=
  G'.numCircles = G.numCircles ∧ ∃ e : Fin G'.numArrows ↪ Fin G.numArrows,
    (∀ a, a ∈ Set.range e ↔ a ∉ S) ∧ (∀ a, G'.isPositive a = G.isPositive (e a)) ∧
    ∀ x, ∃ k : ℕ, 0 < k ∧ G.next^[k] (Prod.map e id x) = Prod.map e id (G'.next x) ∧
      ∀ j : ℕ, 0 < j → j < k → (G.next^[j] (Prod.map e id x)).1 ∈ S

/-- The first virtual move, in its reducing direction: an arrow whose two ends are neighbours
on a circle is rubbed out.

-/
def IsFirstMove : Prop :=
  ∃ a b, G.next (a, b) = (a, !b) ∧ G.IsErasure G' {a}

/-- The second virtual move, in its reducing direction: two arrows of opposite signs whose tails
are neighbours and whose heads are neighbours are rubbed out.

-/
def IsSecondMove : Prop :=
  ∃ a a', a ≠ a' ∧ G.isPositive a ≠ G.isPositive a' ∧ G.AreAdjacent (a, true) (a', true) ∧
    G.AreAdjacent (a, false) (a', false) ∧ G.IsErasure G' {a, a'}

/-- The swap of the two neighbouring ends on each of the three strands in a third move whose
arrows are `tm` (top to middle), `tb` (top to bottom) and `mb` (middle to bottom). -/
def triangleSwap (tm tb mb : Fin G.numArrows) : Equiv.Perm (Fin G.numArrows × Bool) :=
  Equiv.swap (tm, true) (tb, true) * Equiv.swap (tm, false) (mb, true) *
    Equiv.swap (tb, false) (mb, false)

/-- The third virtual move: three strands, the top one holding two tails, the middle one a head
and a tail and the bottom one two heads, all in neighbouring pairs, get each pair interchanged.
The orders `oT`, `oM`, `oB` say whether the arrow named first in `tm, tb` on the top, in `tm, mb`
on the middle and in `tb, mb` on the bottom strand comes first, and the two conditions on them
are those met by three straight strands in the plane.

-/
def IsThirdMove : Prop :=
  ∃ tm tb mb, tm ≠ tb ∧ tb ≠ mb ∧ tm ≠ mb ∧ ∃ oT oM oB : Bool,
    (if oT then G.next (tm, true) = (tb, true) else G.next (tb, true) = (tm, true)) ∧
    (if oM then G.next (tm, false) = (mb, true) else G.next (mb, true) = (tm, false)) ∧
    (if oB then G.next (tb, false) = (mb, false) else G.next (mb, false) = (tb, false)) ∧
    (oM = oB ↔ G.isPositive tm = G.isPositive tb) ∧
    (oT = oM ↔ G.isPositive tb = G.isPositive mb) ∧
    IsIso { G with next := G.triangleSwap tm tb mb * G.next * G.triangleSwap tm tb mb } G'

/-- One step between Gauss diagrams: a homeomorphism of the circles or one of the three moves. -/
def VirtualStep : Prop :=
  G.IsIso G' ∨ G.IsFirstMove G' ∨ G.IsSecondMove G' ∨ G.IsThirdMove G'

/-- Equivalence of Gauss diagrams under finitely many moves, used in both directions.
-/
def IsVirtuallyEquivalent : Prop := Relation.EqvGen VirtualStep G G'

/-- Virtual equivalence as a setoid. -/
def virtualSetoid : Setoid GaussDiagram :=
  ⟨IsVirtuallyEquivalent, Relation.EqvGen.is_equivalence _⟩

end GaussDiagram

/-- A virtual link: a Gauss diagram, on any number of circles, up to the three moves.
-/
def VirtualLink : Type := Quotient GaussDiagram.virtualSetoid

/-- The virtual link of a Gauss diagram: its class under virtual equivalence, the equivalence of
Gauss diagrams that the three moves generate.
-/
def GaussDiagram.toVirtualLink (G : GaussDiagram) : VirtualLink :=
  Quotient.mk GaussDiagram.virtualSetoid G

/-- Whether a virtual link is given by a Gauss diagram on one circle.

-/
def VirtualLink.IsKnot (v : VirtualLink) : Prop :=
  ∃ G : GaussDiagram, G.toVirtualLink = v ∧ G.numCircles = 1

/-- A virtual knot: a virtual link given by a Gauss diagram on one circle.
-/
structure VirtualKnot where
  /-- The virtual link. -/
  toVirtualLink : VirtualLink
  isKnot : toVirtualLink.IsKnot

end Canon
