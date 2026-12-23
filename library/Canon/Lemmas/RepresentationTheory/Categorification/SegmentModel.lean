import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Segments of the natural numbers cut by a proposition

For a proposition `P` the ordered set `Seg P` is all of `ℕ` when `P` holds and the single point
`0` otherwise.  When `P` implies `Q` the inclusion of `Seg P` in `Seg Q` is left adjoint to the
truncation, which is the identity when `P` holds and the constant `0` otherwise.  These ordered
sets, taken as categories, give families of objects of `Cat` in which a 1-arrow in one direction
is a left adjoint and no 1-arrow in that direction is a right adjoint: from all of `ℕ` to a
point no functor has a right adjoint, because `ℕ` has no greatest element.
-/

namespace TwoKacMoody.SegmentModel

open CategoryTheory

/-- The natural numbers when `P` holds, and only `0` otherwise, with the order of `ℕ`. -/
abbrev Seg (P : Prop) : Type := {n : ℕ // P ∨ n = 0}

variable {P Q : Prop}

/-- The inclusion of `Seg P` in `Seg Q`, when `P` implies `Q`. -/
def incl (h : P → Q) (n : Seg P) : Seg Q := ⟨n.1, n.2.imp_left h⟩

/-- The truncation to `Seg P`: the identity when `P` holds, and the constant `0` otherwise. -/
def trunc (P : Prop) [Decidable P] (n : Seg Q) : Seg P :=
  ⟨if P then n.1 else 0, by by_cases hP : P <;> simp [hP]⟩

/-- The inclusion is left adjoint to the truncation. -/
theorem gc_incl_trunc (h : P → Q) [Decidable P] :
    GaloisConnection (incl h) (trunc P (Q := Q)) := by
  intro a b
  by_cases hP : P
  · simp [incl, trunc, hP, ← Subtype.coe_le_coe]
  · have ha : a.1 = 0 := a.2.resolve_left hP
    simp [incl, trunc, hP, ← Subtype.coe_le_coe, ha]

/-- The category of the ordered set `Seg P`, as an object of `Cat`. -/
abbrev segCat (P : Prop) : Cat.{0, 0} := Cat.of (Seg P)

/-- The inclusion of `Seg P` in `Seg Q` as a 1-arrow of `Cat`. -/
def inclHom (h : P → Q) [Decidable P] : segCat P ⟶ segCat Q :=
  (gc_incl_trunc h).monotone_l.functor.toCatHom

/-- The truncation of `Seg Q` to `Seg P` as a 1-arrow of `Cat`. -/
def truncHom (h : P → Q) [Decidable P] : segCat Q ⟶ segCat P :=
  (gc_incl_trunc h).monotone_u.functor.toCatHom

/-- The adjunction in `Cat` with the inclusion on the left and the truncation on the right. -/
def adjInclTrunc (h : P → Q) [Decidable P] : Bicategory.Adjunction (inclHom h) (truncHom h) :=
  (gc_incl_trunc h).adjunction.toCat

/-- The map on objects of a 1-arrow of `Cat` between two of the categories `Seg P`. -/
def objMap (F : segCat P ⟶ segCat Q) (n : Seg P) : Seg Q := F.toFunctor.obj n

theorem coe_objMap_inclHom (h : P → Q) [Decidable P] (n : Seg P) :
    (objMap (inclHom h) n).1 = n.1 :=
  rfl

theorem coe_objMap_truncHom (h : P → Q) [Decidable P] (n : Seg Q) :
    (objMap (truncHom h) n).1 = if P then n.1 else 0 :=
  rfl

/-- The 2-arrow between two 1-arrows to `Seg P` of which the first is pointwise below the
second. -/
def twoArrowOfLE {A : Cat.{0, 0}} {F G : A ⟶ segCat P}
    (h : ∀ a, (show Seg P from F.toFunctor.obj a).1 ≤ (show Seg P from G.toFunctor.obj a).1) :
    F ⟶ G :=
  ⟨{ app := fun a => @homOfLE (Seg P) _ _ _ (Subtype.coe_le_coe.1 (h a))
     naturality := fun _ _ _ => @Subsingleton.elim (@Quiver.Hom (Seg P) _ _ _) _ _ _ }⟩

/-- A 1-arrow of `Cat` with a right adjoint gives a Galois connection on objects. -/
theorem gc_of_adjunction {l : segCat Q ⟶ segCat P} {r : segCat P ⟶ segCat Q}
    (adj : Bicategory.Adjunction l r) : GaloisConnection (objMap l) (objMap r) :=
  @Adjunction.gc (Seg Q) (Seg P) _ _ l.toFunctor r.toFunctor (Adjunction.ofCat adj)

/-- From all of `ℕ` to a point no 1-arrow of `Cat` is a left adjoint: its right adjoint would
pick a greatest natural number. -/
theorem isEmpty_adjunction (hQ : Q) (hP : ¬P) (l : segCat Q ⟶ segCat P)
    (r : segCat P ⟶ segCat Q) : IsEmpty (Bicategory.Adjunction l r) :=
  ⟨fun adj => by
    let b : Seg P := ⟨0, Or.inr rfl⟩
    let a : Seg Q := ⟨(objMap r b).1 + 1, Or.inl hQ⟩
    have h1 : objMap l a ≤ b := Subtype.coe_le_coe.1 (((objMap l a).2.resolve_left hP).le)
    have h2 : a.1 ≤ (objMap r b).1 := Subtype.coe_le_coe.2 ((gc_of_adjunction adj a b).1 h1)
    exact absurd h2 (Nat.not_succ_le_self _)⟩

end TwoKacMoody.SegmentModel
