import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Mathlib.Algebra.Group.Defs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Quot
import Mathlib.Tactic.Ring

/-!
# Sliced diagrams of unoriented framed tangles

A sliced diagram without directions on its strands is a word of slices, each with a crossing, a
minimum or a maximum between vertical strands. Only the numbers of strands are kept. Its moves are
the Turaev moves of sliced diagrams with the directions forgotten, and the classes of diagrams
are the morphisms of the category of framed tangles; those with as many ends at the top as at the
bottom form a monoid under stacking.
-/

namespace Canon

universe u

/-- An elementary unoriented tangle: a crossing, a minimum or a maximum.


-/
inductive UnorientedGenerator where
  /-- Two strands change places; the one from the lower left is on top when the flag is `true`. -/
  | crossing : Bool → UnorientedGenerator
  /-- A minimum. -/
  | cup
  /-- A maximum. -/
  | cap

namespace UnorientedGenerator

/-- The number of ends of an elementary tangle on its bottom line. -/
def src : UnorientedGenerator → ℕ
  | .crossing _ => 2
  | .cup => 0
  | .cap => 2

/-- The number of ends of an elementary tangle on its top line. -/
def tgt : UnorientedGenerator → ℕ
  | .crossing _ => 2
  | .cup => 2
  | .cap => 0

end UnorientedGenerator

/-- An unoriented simple tangle: an elementary tangle with vertical strands on both sides.


-/
@[ext]
structure UnorientedSlice where
  /-- The number of strands to the left. -/
  left : ℕ
  /-- The elementary tangle. -/
  gen : UnorientedGenerator
  /-- The number of strands to the right. -/
  right : ℕ

namespace UnorientedSlice

variable (x : UnorientedSlice)

/-- The number of ends of a slice on its bottom line. -/
def src : ℕ := x.left + (x.gen.src + x.right)

/-- The number of ends of a slice on its top line. -/
def tgt : ℕ := x.left + (x.gen.tgt + x.right)

/-- The slice with further vertical strands on both sides. -/
def whisker (l r : ℕ) : UnorientedSlice :=
  { x with left := l + x.left, right := x.right + r }

end UnorientedSlice

namespace SlicedTangle

variable {κ : Type u}

/-- The unoriented elementary tangle of an oriented one. -/
def Generator.forgetDirections : Generator κ (NoCoupon κ) → UnorientedGenerator
  | .crossing _ _ o => .crossing o
  | .cup _ => .cup
  | .cap _ => .cap
  | .coupon box => box.elim

/-- The unoriented slice of an oriented one. -/
def Slice.forgetDirections (x : Slice κ (NoCoupon κ)) : UnorientedSlice :=
  { left := x.left.length, gen := x.gen.forgetDirections, right := x.right.length }

theorem Slice.src_forgetDirections (x : Slice κ (NoCoupon κ)) :
    x.forgetDirections.src = x.src.length := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Slice.forgetDirections, Generator.forgetDirections, UnorientedSlice.src,
      UnorientedGenerator.src, Slice.src, Generator.src] <;> ring

theorem Slice.tgt_forgetDirections (x : Slice κ (NoCoupon κ)) :
    x.forgetDirections.tgt = x.tgt.length := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Slice.forgetDirections, Generator.forgetDirections, UnorientedSlice.tgt,
      UnorientedGenerator.tgt, Slice.tgt, Generator.tgt] <;> ring

end SlicedTangle

namespace UnorientedSlicedTangle

/-- The slices lead from `n` ends to `m` ends. -/
def IsPath : ℕ → List UnorientedSlice → ℕ → Prop
  | n, [], m => n = m
  | n, x :: w, m => x.src = n ∧ IsPath x.tgt w m

theorem IsPath.append {n m k : ℕ} {w w' : List UnorientedSlice}
    (h : IsPath n w m) (h' : IsPath m w' k) : IsPath n (w ++ w') k := by
  induction w generalizing n with
  | nil => exact h ▸ h'
  | cons x w ih => exact ⟨h.1, ih h.2⟩

end UnorientedSlicedTangle

open UnorientedSlicedTangle in
/-- A sliced diagram of an unoriented framed tangle with `n` ends on the bottom line and `m` on
the top line: a composable word of slices, the lowest first.


-/
@[ext]
structure UnorientedSlicedTangle (n m : ℕ) where
  /-- The slices, from the bottom to the top. -/
  slices : List UnorientedSlice
  isPath : IsPath n slices m

namespace UnorientedSlicedTangle

variable {n m k : ℕ}

/-- The diagram of vertical strands. -/
def id (n : ℕ) : UnorientedSlicedTangle n n := ⟨[], rfl⟩

/-- The product of two diagrams: the second is put on top of the first. -/
def comp (d : UnorientedSlicedTangle n m) (e : UnorientedSlicedTangle m k) :
    UnorientedSlicedTangle n k :=
  ⟨d.slices ++ e.slices, d.isPath.append e.isPath⟩

@[simp]
theorem slices_id : (id n).slices = [] := rfl

@[simp]
theorem slices_comp (d : UnorientedSlicedTangle n m) (e : UnorientedSlicedTangle m k) :
    (d.comp e).slices = d.slices ++ e.slices := rfl

/-- Framed Turaev moves without directions: pairs of short words that become one of the moves of
oriented framed tangle diagrams when the strands are given suitable directions.


-/
def Move (w w' : List UnorientedSlice) : Prop :=
  ∃ v v' : List (SlicedTangle.Slice Unit (SlicedTangle.NoCoupon Unit)),
    SlicedTangle.Move v v' ∧ v.map (·.forgetDirections) = w ∧ v'.map (·.forgetDirections) = w'

/-- One diagram becomes the other on replacing, somewhere in the word and with any vertical
strands on both sides, one word of a move by the other. -/
def Step (d d' : UnorientedSlicedTangle n m) : Prop :=
  ∃ (before after w w' : List UnorientedSlice) (l r : ℕ), Move w w' ∧
    d.slices = before ++ (w.map (·.whisker l r) ++ after) ∧
    d'.slices = before ++ (w'.map (·.whisker l r) ++ after)

/-- Isotopy of unoriented framed tangles, on their diagrams with blackboard framing: finitely
many framed Turaev moves, forwards or backwards, carry one to the other.


-/
def Equivalent : UnorientedSlicedTangle n m → UnorientedSlicedTangle n m → Prop :=
  Relation.EqvGen Step

theorem Equivalent.map {n' m' : ℕ}
    (f : UnorientedSlicedTangle n m → UnorientedSlicedTangle n' m')
    (hf : ∀ d d', Step d d' → Step (f d) (f d')) {d d' : UnorientedSlicedTangle n m}
    (h : Equivalent d d') : Equivalent (f d) (f d') := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem Equivalent.comp {d d' : UnorientedSlicedTangle n m} {e e' : UnorientedSlicedTangle m k}
    (hd : Equivalent d d') (he : Equivalent e e') : Equivalent (d.comp e) (d'.comp e') :=
  (hd.map (·.comp e) fun _ _ ⟨b, a, w, w', l, r, hR, h, h'⟩ =>
      ⟨b, a ++ e.slices, w, w', l, r, hR, by simp [h], by simp [h']⟩).trans _ _ _
    (he.map d'.comp fun _ _ ⟨b, a, w, w', l, r, hR, h, h'⟩ =>
      ⟨d'.slices ++ b, a, w, w', l, r, hR, by simp [h], by simp [h']⟩)

/-- Isotopy of framed tangles as a setoid. -/
def isotopySetoid (n m : ℕ) : Setoid (UnorientedSlicedTangle n m) :=
  ⟨Equivalent, Relation.EqvGen.is_equivalence _⟩

end UnorientedSlicedTangle

/-- The framed tangles with `n` ends below and `m` above, for any natural numbers `n` and `m`:
isotopy classes of unoriented framed tangles, given by their diagrams with blackboard framing up to
framed Turaev moves.


-/
def UnorientedFramedTangleClass (n m : ℕ) : Type :=
  Quotient (UnorientedSlicedTangle.isotopySetoid n m)

namespace UnorientedFramedTangleClass

open UnorientedSlicedTangle

variable {n m k : ℕ}

/-- The class of a diagram. -/
def mk (d : UnorientedSlicedTangle n m) : UnorientedFramedTangleClass n m := Quotient.mk _ d

/-- The composite of two classes, the second on top of the first. -/
def comp : UnorientedFramedTangleClass n m → UnorientedFramedTangleClass m k →
    UnorientedFramedTangleClass n k :=
  Quotient.map₂ (fun d e => d.comp e) fun _ _ h _ _ h' => h.comp h'

/-- The framed tangles with `n` ends below and `n` above form a monoid under stacking, with the
vertical strands as identity: it is the monoid of endomorphisms of `n` in the category of framed
tangles.


-/
instance instMonoid : Monoid (UnorientedFramedTangleClass n n) where
  mul x y := y.comp x
  one := mk (UnorientedSlicedTangle.id n)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ =>
    congrArg mk (UnorientedSlicedTangle.ext (by simp [List.append_assoc]))
  one_mul x := Quotient.inductionOn x fun _ => congrArg mk (UnorientedSlicedTangle.ext (by simp))
  mul_one x := Quotient.inductionOn x fun _ => congrArg mk (UnorientedSlicedTangle.ext (by simp))

theorem mk_mul_mk (d e : UnorientedSlicedTangle n n) : mk d * mk e = mk (e.comp d) := rfl

end UnorientedFramedTangleClass

/-- The objects of the category of unoriented framed tangles: numbers of ends. -/
def UnorientedFramedTangleCategory : Type := ℕ

namespace UnorientedFramedTangleCategory

/-- The object with `n` ends. -/
def of (n : ℕ) : UnorientedFramedTangleCategory := n

/-- The number of ends of an object. -/
def ends (X : UnorientedFramedTangleCategory) : ℕ := X

open CategoryTheory UnorientedSlicedTangle UnorientedFramedTangleClass

/-- The category of unoriented framed tangles: its objects are the natural numbers and its
morphisms from `n` to `m` the isotopy classes of tangles with `n` ends below and `m` above,
composed by stacking.


-/
instance category : Category UnorientedFramedTangleCategory where
  Hom X Y := UnorientedFramedTangleClass X.ends Y.ends
  id X := UnorientedFramedTangleClass.mk (UnorientedSlicedTangle.id X.ends)
  comp x y := x.comp y
  id_comp x := Quotient.inductionOn x fun _ =>
    congrArg UnorientedFramedTangleClass.mk (UnorientedSlicedTangle.ext (by simp))
  comp_id x := Quotient.inductionOn x fun _ =>
    congrArg UnorientedFramedTangleClass.mk (UnorientedSlicedTangle.ext (by simp))
  assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ =>
    congrArg UnorientedFramedTangleClass.mk
      (UnorientedSlicedTangle.ext (by simp [List.append_assoc]))

end UnorientedFramedTangleCategory

end Canon
