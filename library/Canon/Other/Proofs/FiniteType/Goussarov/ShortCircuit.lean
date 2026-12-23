import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Mathlib.GroupTheory.Perm.List

/-!
# The short-circuit closure of a pure braid to a knot

The short-circuit closure in the case of knots, one component: a pure braid on `2k + 1` strands
becomes a long knot when neighbouring ends are joined in turn at
the bottom and at the top; the knot is the closure of this long knot. We write down the diagram
of the result by listing the crossings in the order in which the knot meets them.
-/

namespace Canon

namespace BraidGroup

variable {n : ℕ}

/-- The passages through crossings made by the strand that starts at the top in position `p`,
listed from top to bottom; at a letter `σ i` the strand leaving position `i + 1` is the upper
one. -/
def strandPassages : (w : BraidWord n) → Fin n → List (Fin w.length × Bool)
  | [], _ => []
  | l :: w, p =>
    (if p = left l.1 then [(0, !l.2)] else if p = right l.1 then [(0, l.2)] else []) ++
      (strandPassages w (Equiv.swap (left l.1) (right l.1) p)).map (Prod.map Fin.succ id)

/-- The passages through crossings in the order of the short-circuit closure: down the strand in
position `0`, up the strand in position `1`, down the next one, and so on. -/
def closurePassages (w : BraidWord n) : List (Fin w.length × Bool) :=
  ((List.finRange n).map fun j : Fin n =>
    if Even (j : ℕ) then strandPassages w j else (strandPassages w j).reverse).flatten

/-- Whether a crossing of the short-circuit closure is positive: the sign of its letter, changed
when the two strands run in opposite directions, that is start in positions of unlike parity. -/
def closureSign (w : BraidWord n) (c : Fin w.length) : Bool :=
  let start := toPerm (ofWord (w.take c))
  (w.get c).2 == decide (Even ((start (left (w.get c).1) : ℕ) + (start (right (w.get c).1) : ℕ)))

/-- The diagram of the knot that is the short-circuit closure of a pure braid word on `2k + 1`
strands, in the case of one component: the ends in positions `2j - 1`, `2j` are joined at the top,
those in `2j`, `2j + 1` at the bottom, and the two remaining ends of this long knot are joined by
an arc round the outside.


-/
def knotShortCircuitDiagram {k : ℕ} (w : BraidWord (2 * k + 1)) : LinkDiagram :=
  GaussDiagram.toLinkDiagram
    { numArrows := w.length
      numEmptyCircles := if w.length = 0 then 1 else 0
      next := (closurePassages w).formPerm
      isPositive := closureSign w }

/-- The knot `K` is `S(β)`, the short-circuit closure in the case of knots of the pure braid `β` on
`2k + 1` strands: the short-circuit diagram of some word for `β` represents `K`.


-/
def IsKnotShortCircuitClosure {k : ℕ} (β : BraidGroup (2 * k + 1)) (K : Knot) : Prop :=
  β ∈ pureBraidGroup (2 * k + 1) ∧
    ∃ w : BraidWord (2 * k + 1), ofWord w = β ∧ (knotShortCircuitDiagram w).Represents K.1

end BraidGroup

end Canon
