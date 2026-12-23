import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic

/-!
# Virtual and classical link diagrams as codes

A virtual link diagram, up to the moves of its virtual crossings, is the same as a diagram on an
oriented surface that it fills, and is recorded by a code. Each classical crossing has four
slots, numbered anticlockwise round the crossing; slots `0` and `2` lie on the lower strand, `1`
and `3` on the upper one. A fixed point free involution of all the slots says how the edges join
them, and components without crossings are counted separately as free circles. The classical
diagrams, those that fit in the plane, are the codes which satisfy `IsPlanar`.
-/

namespace Canon

section Closure

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The least set that contains `x` and is closed under `f` and `g`. -/
def closureUnder (f g : α → α) (x : α) : Finset α :=
  (fun S => S ∪ S.image f ∪ S.image g)^[Fintype.card α] {x}

/-- The number of classes into which the closures under `f` and `g` divide the type. -/
def numClassesUnder (f g : α → α) : ℕ := (Finset.univ.image (closureUnder f g)).card

end Closure

/-- An unoriented virtual link diagram, as a code: the classical crossings, the edges between
their slots, and free circles. Diagrams in the plane are the codes which satisfy `IsPlanar`.

-/
structure UnorientedDiagram where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The number of components that meet no crossing. -/
  numFreeCircles : ℕ
  /-- The edges, as an involution of the slots. -/
  edge : Equiv.Perm (Fin numCrossings × Fin 4)
  edge_edge : ∀ x, edge (edge x) = x
  edge_ne : ∀ x, edge x ≠ x

/-- An oriented virtual link diagram, as a code: a sign at each classical crossing, slot `0`
receiving the lower strand, each edge running from an outgoing slot to an incoming one. The upper
strand of a positive crossing enters at slot `3`, of a negative one at slot `1`. Diagrams in the
plane are the codes which satisfy `IsPlanar`.

-/
structure LinkDiagram extends UnorientedDiagram where
  /-- Whether a crossing is positive. -/
  isPositive : Fin numCrossings → Bool
  edge_outgoing : ∀ x, (![false, isPositive (edge x).1, true, !isPositive (edge x).1] (edge x).2)
    = !(![false, isPositive x.1, true, !isPositive x.1] x.2)

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- Moves a slot one step anticlockwise round its crossing. -/
def turn (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 := (x.1, x.2 + 1)

/-- Passes straight through a crossing. -/
def opposite (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 := (x.1, x.2 + 2)

/-- The number of components of the link that a diagram draws.
-/
def numComponents : ℕ := numClassesUnder D.edge D.opposite + D.numFreeCircles

/-- A virtual knot diagram: one with exactly one component. Knot diagrams in the plane are the
planar ones among these.

-/
def IsKnotDiagram : Prop := D.numComponents = 1

/-- The number of connected pieces of the picture, free circles included.
-/
def numPieces : ℕ := numClassesUnder D.edge D.turn + D.numFreeCircles

/-- A connected diagram: its picture is a non-empty connected set.
-/
def IsConnected : Prop := D.numPieces = 1

/-- The number of faces of the cellular surface that the code defines; each face is a cycle of
the map that follows an edge and then turns anticlockwise. -/
def numFaces : ℕ := numClassesUnder (fun x => D.turn (D.edge x)) id

/-- A planar code: every piece with crossings lies on a sphere, by Euler's formula.

-/
def IsPlanar : Prop := D.numFaces = D.numCrossings + 2 * numClassesUnder D.edge D.turn

/-- The two smoothings: the pairing of the slots at a crossing in a state, where `B` is the set
of crossings with the `B`-smoothing. The `A`-smoothing joins `0` to `1` and `2` to `3`. -/
def smoothPartner (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  (x.1, if x.1 ∈ B then ![3, 2, 1, 0] x.2 else ![1, 0, 3, 2] x.2)

/-- The number of circles left when the crossings in `B` get the `B`-smoothing and all others
the `A`-smoothing.

-/
def stateCircles (B : Finset (Fin D.numCrossings)) : ℕ :=
  numClassesUnder D.edge (D.smoothPartner B) + D.numFreeCircles

/-- An alternating diagram: each edge has one end over and one end under, so that over and under
crossings alternate along every component.

-/
def IsAlternating : Prop := ∀ x, (x.2 : ℕ) % 2 ≠ ((D.edge x).2 : ℕ) % 2

/-- Turns round every crossing except `c`, whose four edge-ends stay apart. -/
def turnExcept (c : Fin D.numCrossings) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if x.1 = c then x else D.turn x

/-- A nugatory crossing: cutting out a small neighbourhood of it disconnects the piece of the
diagram that holds it.

-/
def IsNugatory (c : Fin D.numCrossings) : Prop :=
  numClassesUnder D.edge D.turn < numClassesUnder D.edge (D.turnExcept c)

/-- A reduced diagram: no crossing is nugatory.

-/
def IsReduced : Prop := ∀ c, ¬ D.IsNugatory c

/-- `A`-adequacy: in the all-`A` state the two arcs at each crossing lie on different circles.
-/
def IsAAdequate : Prop := ∀ c, (c, 2) ∉ closureUnder D.edge (D.smoothPartner ∅) (c, 0)

/-- `B`-adequacy: in the all-`B` state the two arcs at each crossing lie on different circles.
-/
def IsBAdequate : Prop :=
  ∀ c, (c, 2) ∉ closureUnder D.edge (D.smoothPartner Finset.univ) (c, 0)

/-- An adequate diagram: one that is both `A`- and `B`-adequate.
-/
def IsAdequate : Prop := D.IsAAdequate ∧ D.IsBAdequate

/-- The crossingless diagram of `n` circles.
-/
def circles (n : ℕ) : UnorientedDiagram where
  numCrossings := 0
  numFreeCircles := n
  edge := Equiv.refl _
  edge_edge x := x.1.elim0
  edge_ne x := x.1.elim0

/-- Renumbers the slots at each crossing: slot `s` of the new diagram is slot `s + k c` of the
old one. -/
def rotateSlots (k : Fin D.numCrossings → Fin 4) : Equiv.Perm (Fin D.numCrossings × Fin 4) where
  toFun x := (x.1, x.2 + k x.1)
  invFun x := (x.1, x.2 - k x.1)
  left_inv x := by
    obtain ⟨c, s⟩ := x
    simp only [Prod.mk.injEq, true_and]
    generalize k c = j
    revert s j
    decide
  right_inv x := by
    obtain ⟨c, s⟩ := x
    simp only [Prod.mk.injEq, true_and]
    generalize k c = j
    revert s j
    decide

/-- The diagram with the slots at each crossing rotated. -/
def rotate (k : Fin D.numCrossings → Fin 4) : UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := (D.rotateSlots k).trans (D.edge.trans (D.rotateSlots k).symm)
  edge_edge x := by simp [D.edge_edge]
  edge_ne x h := D.edge_ne (D.rotateSlots k x) (by simpa [Equiv.symm_apply_eq] using h)

theorem rotate_edge (k : Fin D.numCrossings → Fin 4) (x : Fin D.numCrossings × Fin 4) :
    (D.rotate k).edge x = ((D.edge (x.1, x.2 + k x.1)).1,
      (D.edge (x.1, x.2 + k x.1)).2 - k (D.edge (x.1, x.2 + k x.1)).1) := rfl

/-- The mirror image of a diagram: every crossing is switched.

-/
def mirror : UnorientedDiagram := D.rotate fun _ => 1

/-- Isomorphism of codes: some renumbering of the crossings, together with half turns of the
slots at some of them, carries the edges of one to those of the other.

-/
def IsIso (D D' : UnorientedDiagram) : Prop :=
  D.numFreeCircles = D'.numFreeCircles ∧
    ∃ (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool),
      let φ := fun x : Fin D.numCrossings × Fin 4 => (e x.1, x.2 + if r x.1 then 2 else 0)
      ∀ x, φ (D.edge x) = D'.edge (φ x)

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- Whether an edge leaves the crossing at this slot. -/
def isOutgoing (x : Fin D.numCrossings × Fin 4) : Bool :=
  ![false, D.isPositive x.1, true, !D.isPositive x.1] x.2

/-- The local writhe of a crossing, `+1` or `-1`.
-/
def sign (c : Fin D.numCrossings) : ℤ := if D.isPositive c then 1 else -1

/-- The writhe: the sum of the local writhes.
-/
def writhe : ℤ := ∑ c, D.sign c

/-- The number of positive crossings.
-/
def numPositive : ℕ := (Finset.univ.filter fun c => D.isPositive c = true).card

/-- The number of negative crossings.
-/
def numNegative : ℕ := (Finset.univ.filter fun c => D.isPositive c = false).card

/-- The number of Seifert circles: circles left when every crossing is smoothed compatibly with
the orientation, that is by `A` at positive and by `B` at negative crossings.

-/
def numSeifertCircles : ℕ :=
  D.stateCircles (Finset.univ.filter fun c => D.isPositive c = false)

/-- A positive diagram: every crossing is positive.
-/
def IsPositiveDiagram : Prop := ∀ c, D.isPositive c = true

/-- The crossingless oriented diagram of `n` circles.

-/
def circles (n : ℕ) : LinkDiagram where
  toUnorientedDiagram := .circles n
  isPositive c := c.elim0
  edge_outgoing x := x.1.elim0

/-- The diagram with every component reversed; no crossing changes sign.
-/
def reverse : LinkDiagram where
  toUnorientedDiagram := D.rotate fun _ => 2
  isPositive := D.isPositive
  edge_outgoing x := by
    obtain ⟨c, s⟩ := x
    have h := D.edge_outgoing (c, s + 2)
    erw [UnorientedDiagram.rotate_edge]
    dsimp only
    generalize D.edge (c, s + 2) = y at h ⊢
    obtain ⟨c', s'⟩ := y
    simp only at h ⊢
    generalize D.isPositive c = p at h ⊢
    generalize D.isPositive c' = p' at h ⊢
    revert h
    revert s s' p p'
    decide

/-- The mirror image of a diagram: every crossing is switched and changes sign.

-/
def mirror : LinkDiagram where
  toUnorientedDiagram := D.rotate fun c => if D.isPositive c then 3 else 1
  isPositive c := !D.isPositive c
  edge_outgoing x := by
    obtain ⟨c, s⟩ := x
    let k : Fin 4 := if D.isPositive c then 3 else 1
    erw [UnorientedDiagram.rotate_edge]
    dsimp only
    have h := D.edge_outgoing (c, s + k)
    generalize D.edge (c, s + k) = y at h ⊢
    obtain ⟨c', s'⟩ := y
    simp only [k] at h ⊢
    generalize D.isPositive c = p at h ⊢
    generalize D.isPositive c' = p' at h ⊢
    revert h
    revert s s' p p'
    decide

/-- Two oriented codes are the same diagram: a renumbering of the crossings keeps the signs and
carries the edges of one to those of the other, slot by slot.

-/
def IsIso (D D' : LinkDiagram) : Prop :=
  D.numFreeCircles = D'.numFreeCircles ∧
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings,
      (∀ c, D'.isPositive (e c) = D.isPositive c) ∧
      ∀ x, Prod.map e id (D.edge x) = D'.edge (Prod.map e id x)

end LinkDiagram

end Canon
