import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation

/-!
# Gauss diagrams

A Gauss diagram records, on oriented circles, where a link diagram meets each of its crossings,
with an arrow from the upper visit to the lower one and the sign of the crossing. Only the cyclic
order of the end points on each circle matters, so it is given by a successor permutation.
-/

namespace Canon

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

/-- The number of circles of a Gauss diagram.
-/
def numCircles : ℕ := numClassesUnder G.next id + G.numEmptyCircles

/-- The sign of an arrow, `+1` or `-1`.
-/
def sign (a : Fin G.numArrows) : ℤ := if G.isPositive a then 1 else -1

/-- Two Gauss diagrams agree up to orientation-preserving homeomorphisms of the circles: a
bijection of the arrows keeps heads, tails and signs and respects the cyclic orders.
-/
def IsIso (G G' : GaussDiagram) : Prop :=
  G.numEmptyCircles = G'.numEmptyCircles ∧
    ∃ e : Fin G.numArrows ≃ Fin G'.numArrows,
      (∀ a, G'.isPositive (e a) = G.isPositive a) ∧
      ∀ x, G'.next (Prod.map e id x) = Prod.map e id (G.next x)

lemma isIso_refl : G.IsIso G := ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- The Gauss diagram of `n` circles without arrows.
-/
def circles (n : ℕ) : GaussDiagram where
  numArrows := 0
  numEmptyCircles := n
  next := Equiv.refl _
  isPositive a := a.elim0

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

lemma edgeFun_inEnd (v : Fin G.numArrows × Bool) :
    G.edgeFun (G.inEnd v) = G.outEnd (G.next.symm v) := by
  obtain ⟨a, b⟩ := v
  cases b <;> cases h : G.isPositive a <;> simp [edgeFun, inEnd, outEnd, h]

lemma edgeFun_outEnd (v : Fin G.numArrows × Bool) :
    G.edgeFun (G.outEnd v) = G.inEnd (G.next v) := by
  obtain ⟨a, b⟩ := v
  cases b <;> cases h : G.isPositive a <;> simp [edgeFun, outEnd, h]

lemma eq_inEnd_or_outEnd (x : Fin G.numArrows × Fin 4) :
    (∃ v, x = G.inEnd v) ∨ ∃ v, x = G.outEnd v := by
  obtain ⟨a, s⟩ := x
  fin_cases s <;> cases h : G.isPositive a <;> simp [inEnd, outEnd, h]

lemma inEnd_ne_outEnd (v w : Fin G.numArrows × Bool) : G.inEnd v ≠ G.outEnd w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  intro h
  obtain rfl : a = a' := congrArg Prod.fst h
  revert h
  cases b <;> cases b' <;> cases h : G.isPositive a <;> simp [inEnd, outEnd, h]

lemma edgeFun_edgeFun (x : Fin G.numArrows × Fin 4) : G.edgeFun (G.edgeFun x) = x := by
  rcases G.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
    simp [edgeFun_inEnd, edgeFun_outEnd]

/-- The oriented code with one crossing for each arrow, joined in the cyclic orders of the Gauss
diagram. It is in general not planar, so it is a diagram of a virtual link.
-/
def toLinkDiagram : LinkDiagram where
  numCrossings := G.numArrows
  numFreeCircles := G.numEmptyCircles
  edge := ⟨G.edgeFun, G.edgeFun, G.edgeFun_edgeFun, G.edgeFun_edgeFun⟩
  edge_edge := G.edgeFun_edgeFun
  edge_ne x h := by
    rcases G.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact G.inEnd_ne_outEnd v (G.next.symm v) ((G.edgeFun_inEnd v).symm.trans h).symm
    · exact G.inEnd_ne_outEnd (G.next v) v ((G.edgeFun_outEnd v).symm.trans h)
  isPositive := G.isPositive
  edge_outgoing x := by
    change ![false, G.isPositive (G.edgeFun x).1, true, !G.isPositive (G.edgeFun x).1]
      (G.edgeFun x).2 = !(![false, G.isPositive x.1, true, !G.isPositive x.1] x.2)
    rcases G.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [edgeFun_inEnd]
      obtain ⟨a, b⟩ := v
      generalize G.next.symm (a, b) = w
      obtain ⟨a', b'⟩ := w
      cases b <;> cases b' <;> cases h : G.isPositive a <;> cases h' : G.isPositive a' <;>
        simp [inEnd, outEnd, h, h']
    · rw [edgeFun_outEnd]
      obtain ⟨a, b⟩ := v
      generalize G.next (a, b) = w
      obtain ⟨a', b'⟩ := w
      cases b <;> cases b' <;> cases h : G.isPositive a <;> cases h' : G.isPositive a' <;>
        simp [inEnd, outEnd, h, h']

end GaussDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The visit of a crossing to which a slot belongs; `true` is the upper one. -/
def visitOfSlot (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  (x.1, ![false, true, false, true] x.2)

lemma isOutgoing_outSlot (c : Fin D.numCrossings) (b : Bool) :
    D.isOutgoing (c, D.outSlot c b) = true := by
  cases b <;> cases h : D.isPositive c <;> simp [isOutgoing, outSlot, h]

lemma isOutgoing_inSlot (c : Fin D.numCrossings) (b : Bool) :
    D.isOutgoing (c, D.inSlot c b) = false := by
  cases b <;> cases h : D.isPositive c <;> simp [isOutgoing, inSlot, h]

lemma eq_slot_of_isOutgoing (x : Fin D.numCrossings × Fin 4) :
    x = (x.1, if D.isOutgoing x then D.outSlot x.1 (D.visitOfSlot x).2
      else D.inSlot x.1 (D.visitOfSlot x).2) := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> cases h : D.isPositive c <;> simp [isOutgoing, outSlot, inSlot, visitOfSlot, h]

lemma visitOfSlot_outSlot (c : Fin D.numCrossings) (b : Bool) :
    D.visitOfSlot (c, D.outSlot c b) = (c, b) := by
  cases b <;> cases h : D.isPositive c <;> simp [visitOfSlot, outSlot, h]

lemma visitOfSlot_inSlot (c : Fin D.numCrossings) (b : Bool) :
    D.visitOfSlot (c, D.inSlot c b) = (c, b) := by
  cases b <;> cases h : D.isPositive c <;> simp [visitOfSlot, inSlot, h]

lemma edge_outSlot (c : Fin D.numCrossings) (b : Bool) :
    D.edge (c, D.outSlot c b) =
      ((D.visitOfSlot (D.edge (c, D.outSlot c b))).1,
        D.inSlot (D.visitOfSlot (D.edge (c, D.outSlot c b))).1
          (D.visitOfSlot (D.edge (c, D.outSlot c b))).2) := by
  have h : D.isOutgoing (D.edge (c, D.outSlot c b)) = false := by
    refine (D.edge_outgoing _).trans ?_
    show (!D.isOutgoing (c, D.outSlot c b)) = false
    rw [D.isOutgoing_outSlot]; rfl
  conv_lhs => rw [D.eq_slot_of_isOutgoing (D.edge (c, D.outSlot c b))]
  simp [h, visitOfSlot]

lemma edge_inSlot (c : Fin D.numCrossings) (b : Bool) :
    D.edge (c, D.inSlot c b) =
      ((D.visitOfSlot (D.edge (c, D.inSlot c b))).1,
        D.outSlot (D.visitOfSlot (D.edge (c, D.inSlot c b))).1
          (D.visitOfSlot (D.edge (c, D.inSlot c b))).2) := by
  have h : D.isOutgoing (D.edge (c, D.inSlot c b)) = true := by
    refine (D.edge_outgoing _).trans ?_
    show (!D.isOutgoing (c, D.inSlot c b)) = true
    rw [D.isOutgoing_inSlot]; rfl
  conv_lhs => rw [D.eq_slot_of_isOutgoing (D.edge (c, D.inSlot c b))]
  simp [h, visitOfSlot]

/-- The Gauss diagram of an oriented diagram: one arrow for each crossing, from its upper visit to
its lower one, with the sign of the crossing, in the order met along the components.

-/
def gaussDiagram : GaussDiagram where
  numArrows := D.numCrossings
  numEmptyCircles := D.numFreeCircles
  next :=
    { toFun p := D.visitOfSlot (D.edge (p.1, D.outSlot p.1 p.2))
      invFun p := D.visitOfSlot (D.edge (p.1, D.inSlot p.1 p.2))
      left_inv p := by
        have h := D.edge_outSlot p.1 p.2
        dsimp only
        rw [← h, D.edge_edge, D.visitOfSlot_outSlot]
      right_inv p := by
        have h := D.edge_inSlot p.1 p.2
        dsimp only
        rw [← h, D.edge_edge, D.visitOfSlot_inSlot] }
  isPositive := D.isPositive

end LinkDiagram

end Canon
