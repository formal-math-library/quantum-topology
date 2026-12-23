/-
An ordered monoid as a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.ThinCells
import Canon.StatementNotions.Dicategory.HomBicategory
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Ordered monoids as dicategory objects

A preordered monoid `M` gives a dicategory object of categories with one 0-cell, the elements
of `M` as 1-cells, composed by multiplication, and the inequalities as 2-cells.

## Main definitions and results

* `StatementNotions.Ordered.dicategory M`: the dicategory object.
* `StatementNotions.Ordered.element`: the element of a 1-morphism.
-/

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults ConcreteTwoCategory Dicategory ThinDicategory

namespace StatementNotions.Ordered

variable (M : Type) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The products and inequalities of `M`. -/
abbrev data : SubunitalSemigroup where
  carrier := M
  mul := (· * ·)
  le a b := a ≤ b
  e := 1
  mul_assoc := mul_assoc
  le_refl := le_refl
  le_trans := le_trans
  mul_le_left c h := mul_le_mul_left h c
  mul_le_right c _ _ h := mul_le_mul_right h c
  e_mul_le a := (one_mul a).le
  mul_e_le a := (mul_one a).le

/-- An ordered monoid as a dicategory object of categories. -/
def dicategory : Dicategory cat.{0, 0} :=
  ThinDicategory.dicategory (data M) (fun a => (one_mul a).ge) fun a => (mul_one a).ge

/-- Only equal 1-cells are isomorphic. -/
instance subsingleton_hom₁ (D E : (dicategory M).C₁.carrier) : Subsingleton (D ⟶ E) :=
  Discrete.instSubsingletonDiscreteHom (α := M) D E

/-- Only equal 2-cells are isomorphic. -/
instance subsingleton_hom₂ (h k : (dicategory M).C₂.carrier) : Subsingleton (h ⟶ k) :=
  Discrete.instSubsingletonDiscreteHom (α := Cell₂ (data M)) h k

section Cells

variable {M} {a b c : ZeroCell (dicategory M)} {D E : HomBicategory (dicategory M) a b}

/-- The 1-morphism of an element. -/
def ofElement (a b : ZeroCell (dicategory M)) (m : M) : HomBicategory (dicategory M) a b :=
  ⟨(⟨m⟩ : Discrete M), rfl, rfl⟩

/-- The element of a 1-morphism. -/
def element (D : HomBicategory (dicategory M) a b) : M := Discrete.as (α := M) D.1

@[simp] theorem element_ofElement (m : M) : element (ofElement a b m) = m := rfl

/-- The 2-morphism of an inequality. -/
def homOfLE (h : element D ≤ element E) : D ⟶ E :=
  ⟨(⟨⟨(element D, element E), h⟩⟩ : Discrete (Cell₂ (data M))), rfl, rfl⟩

/-- The inequality of a 2-morphism. -/
theorem le_of_hom (h : D ⟶ E) : element D ≤ element E :=
  (congrArg (Discrete.as (α := M)) h.2.1).symm.trans_le
    ((Subtype.property (Discrete.as (α := Cell₂ (data M)) h.1)).trans_eq
      (congrArg (Discrete.as (α := M)) h.2.2))

/-- Two 2-morphisms with the same ends have the same underlying cell. -/
theorem val_eq {a' b' : ZeroCell (dicategory M)} {D' E' : HomBicategory (dicategory M) a' b'}
    (h : D ⟶ E) (h' : D' ⟶ E') (hD : element D = element D') (hE : element E = element E') :
    h.1 = h'.1 :=
  Discrete.ext (Subtype.ext (Prod.ext
    (((congrArg (Discrete.as (α := M)) h.2.1).trans hD).trans
      (congrArg (Discrete.as (α := M)) h'.2.1).symm)
    (((congrArg (Discrete.as (α := M)) h.2.2).trans hE).trans
      (congrArg (Discrete.as (α := M)) h'.2.2).symm)))

/-- The 3-morphism between two 2-morphisms with the same ends. -/
instance uniqueHom (h k : D ⟶ E) : Unique (h ⟶ k) where
  default := ⟨eqToHom (val_eq h k rfl rfl), isEqToHom_discrete _, isEqToHom_discrete _⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- The isomorphism of two 2-morphisms with the same ends. -/
def isoOfHom (h k : D ⟶ E) : h ≅ k where
  hom := default
  inv := default

/-- The equivalence of two 1-morphisms with 2-morphisms in both directions. -/
def equivalenceOfHom (h : D ⟶ E) (k : E ⟶ D) : D ≌ E :=
  .mkOfAdjointifyCounit (f := h) (g := k) (isoOfHom _ _) (isoOfHom _ _)

end Cells

end StatementNotions.Ordered
