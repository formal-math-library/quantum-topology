/-
Local moves on lists of handles in a group.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Group

/-!
# Moves on lists of handles

A handle is a pair `(a, b)` of elements of a group.  The moves are the actions of three kinds of
twists: `b ↦ b a⁻¹` and `a ↦ a b` on one handle, and on two neighbouring handles `(a, b)`,
`(c, d)`, with `u = a⁻¹ b⁻¹ c d`, the move `(a u⁻¹, u b)`, `(u c, d u⁻¹)`.  They need only the
multiplication and the inversion, so they can be computed on words.

## Main definitions

* `StableMappingClass.Generation.Move`: one move in a list.
* `StableMappingClass.Generation.Related`: the equivalence relation that it generates.
-/

namespace StableMappingClass.Generation

variable {G K : Type*}

section Operations

variable [Mul G] [Inv G]

/-- The twist about the first curve of a handle. -/
def moveA (h : G × G) : G × G := (h.1, h.2 * h.1⁻¹)

/-- The inverse of `moveA`. -/
def moveAInv (h : G × G) : G × G := (h.1, h.2 * h.1)

/-- The twist about the second curve of a handle. -/
def moveB (h : G × G) : G × G := (h.1 * h.2, h.2)

/-- The inverse of `moveB`. -/
def moveBInv (h : G × G) : G × G := (h.1 * h.2⁻¹, h.2)

/-- The loop about which two neighbouring handles are twisted. -/
def bridgeLoop (h h' : G × G) : G := h.1⁻¹ * h.2⁻¹ * h'.1 * h'.2

/-- The first handle after the twist about the bridge loop. -/
def moveLeft (u : G) (h : G × G) : G × G := (h.1 * u⁻¹, u * h.2)

/-- The second handle after the twist about the bridge loop. -/
def moveRight (u : G) (h : G × G) : G × G := (u * h.1, h.2 * u⁻¹)

end Operations

variable [Group G] [Group K]

/-- The bridge loop is fixed by its twist, to any power. -/
theorem bridgeLoop_move (u : G) (h h' : G × G) (hu : u * bridgeLoop h h' = bridgeLoop h h' * u) :
    bridgeLoop (moveLeft u h) (moveRight u h') = bridgeLoop h h' := by
  have e : bridgeLoop (moveLeft u h) (moveRight u h') = u * bridgeLoop h h' * u⁻¹ := by
    simp only [bridgeLoop, moveLeft, moveRight]
    group
  rw [e, hu, mul_inv_cancel_right]

/-- One move of a list of handles. -/
inductive Move : List (G × G) → List (G × G) → Prop
  /-- The first twist of one handle. -/
  | twistA (L R : List (G × G)) (h : G × G) : Move (L ++ h :: R) (L ++ moveA h :: R)
  /-- The second twist of one handle. -/
  | twistB (L R : List (G × G)) (h : G × G) : Move (L ++ h :: R) (L ++ moveB h :: R)
  /-- The twist of two neighbouring handles. -/
  | twistC (L R : List (G × G)) (h h' : G × G) : Move (L ++ h :: h' :: R)
      (L ++ moveLeft (bridgeLoop h h') h :: moveRight (bridgeLoop h h') h' :: R)

/-- Two lists of handles are related when moves and inverse moves lead from one to the other. -/
def Related : List (G × G) → List (G × G) → Prop := Relation.EqvGen Move

namespace Related

variable {H H' H'' : List (G × G)}

/-- The relation is reflexive. -/
theorem refl (H : List (G × G)) : Related H H := Relation.EqvGen.refl _

/-- The relation is symmetric. -/
theorem symm (h : Related H H') : Related H' H := Relation.EqvGen.symm _ _ h

/-- The relation is transitive. -/
theorem trans (h : Related H H') (h' : Related H' H'') : Related H H'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A move relates. -/
theorem of_move (h : Move H H') : Related H H' := Relation.EqvGen.rel _ _ h

/-- Handles may be put in front and behind. -/
theorem append (h : Related H H') (L R : List (G × G)) : Related (L ++ H ++ R) (L ++ H' ++ R) := by
  induction h with
  | rel H H' h =>
    refine of_move ?_
    cases h with
    | twistA P Q x => simpa using Move.twistA (L ++ P) (Q ++ R) x
    | twistB P Q x => simpa using Move.twistB (L ++ P) (Q ++ R) x
    | twistC P Q x y => simpa using Move.twistC (L ++ P) (Q ++ R) x y
  | refl H => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Handles may be put in front. -/
theorem prepend (h : Related H H') (L : List (G × G)) : Related (L ++ H) (L ++ H') := by
  simpa using h.append L []

/-- One handle may be put in front. -/
theorem cons (x : G × G) (h : Related H H') : Related (x :: H) (x :: H') :=
  h.prepend [x]

end Related

/-- Undoing the first twist. -/
theorem moveA_moveAInv (h : G × G) : moveA (moveAInv h) = h := by simp [moveA, moveAInv]

/-- Undoing the second twist. -/
theorem moveB_moveBInv (h : G × G) : moveB (moveBInv h) = h := by simp [moveB, moveBInv]

/-- Undoing the twist of two handles. -/
theorem bridgeLoop_inv (h h' : G × G) :
    bridgeLoop (moveLeft (bridgeLoop h h')⁻¹ h) (moveRight (bridgeLoop h h')⁻¹ h') =
      bridgeLoop h h' :=
  bridgeLoop_move _ _ _ (by rw [inv_mul_cancel, mul_inv_cancel])

/-- A backward move of two handles relates. -/
theorem related_inv (h h' : G × G) :
    Related [h, h'] [moveLeft (bridgeLoop h h')⁻¹ h, moveRight (bridgeLoop h h')⁻¹ h'] := by
  have key := Move.twistC [] [] (moveLeft (bridgeLoop h h')⁻¹ h)
    (moveRight (bridgeLoop h h')⁻¹ h')
  rw [bridgeLoop_inv] at key
  refine (Related.of_move ?_).symm
  simpa [moveLeft, moveRight] using key

end StableMappingClass.Generation
