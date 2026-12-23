/-
The monad of acting by an algebra, and its algebras coming from modules over the algebra.
-/
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The monad of acting by an algebra

Let a monoidal category `B` act on a category `M` from the right and let `S` be a monoid
object of `B`. Then `m ↦ m ⊙ᵣ S` is a monad on `M` (`TensorCat.rightActionMonad M S`), with
unit and multiplication induced by those of `S`. Its algebras are the right `S`-modules in
`M`.

For an object `x` of `B` with a right action `r : x ⊗ S ⟶ x` of `S`, unital and associative,
every `m ⊙ᵣ x` is an algebra of this monad (`TensorCat.rightActionAlgebra`), functorially in
`m` (`TensorCat.rightActionAlgebraMapLeft`) and in the module `x`
(`TensorCat.rightActionAlgebraMapRight`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalRightAction

universe v u v₂ u₂

section Coherence

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The pentagon of a right action, for the inverses of the associators. -/
theorem actionAssocIso_inv_pentagon (m : M) (c₁ c₂ c₃ : B) :
    (αᵣ m c₁ c₂).inv ⊵ᵣ c₃ ≫ (αᵣ m (c₁ ⊗ c₂) c₃).inv =
      (αᵣ (m ⊙ᵣ c₁) c₂ c₃).inv ≫ (αᵣ m c₁ (c₂ ⊗ c₃)).inv ≫ m ⊴ᵣ (α_ c₁ c₂ c₃).inv := by
  have h := (IsIso.inv_eq_inv.mpr (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ m)).symm
  simpa only [IsIso.inv_comp, IsIso.Iso.inv_hom, MonoidalRightAction.inv_actionHomLeft,
    MonoidalRightAction.inv_actionHomRight, Category.assoc] using h

/-- The pentagon of a right action, solved for the associator acted on. -/
theorem actionAssocIso_hom_actionHomLeft_comp_inv (m : M) (c₁ c₂ c₃ : B) :
    (αᵣ m c₁ c₂).hom ⊵ᵣ c₃ ≫ (αᵣ (m ⊙ᵣ c₁) c₂ c₃).inv ≫ (αᵣ m c₁ (c₂ ⊗ c₃)).inv =
      (αᵣ m (c₁ ⊗ c₂) c₃).inv ≫ m ⊴ᵣ (α_ c₁ c₂ c₃).hom := by
  have h := MonoidalRightAction.actionHom_associator c₁ c₂ c₃ m
  rw [Iso.eq_inv_comp, ← reassoc_of% h]
  simp

/-- The inverse of the associator of a right action is natural in the first acting object. -/
@[reassoc]
theorem actionHomRight_actionHomLeft_assoc_inv (m : M) {c c' : B} (f : c ⟶ c') (d : B) :
    (m ⊴ᵣ f) ⊵ᵣ d ≫ (αᵣ m c' d).inv = (αᵣ m c d).inv ≫ m ⊴ᵣ (f ▷ d) := by
  rw [MonoidalRightAction.actionHomRight_whiskerRight]
  simp

/-- The inverse of the associator of a right action is natural in the second acting
object. -/
@[reassoc]
theorem action_actionHomRight_assoc_inv (m : M) (c : B) {d d' : B} (f : d ⟶ d') :
    (m ⊙ᵣ c) ⊴ᵣ f ≫ (αᵣ m c d').inv = (αᵣ m c d).inv ≫ m ⊴ᵣ (c ◁ f) := by
  rw [MonoidalRightAction.action_actionHomRight]
  simp

/-- The inverse of the associator of a right action is natural in the object acted on. -/
@[reassoc]
theorem actionHomLeft_actionHomLeft_assoc_inv {m m' : M} (f : m ⟶ m') (c d : B) :
    (f ⊵ᵣ c) ⊵ᵣ d ≫ (αᵣ m' c d).inv = (αᵣ m c d).inv ≫ f ⊵ᵣ (c ⊗ d) := by
  have h := MonoidalRightAction.actionAssocIso_inv_naturality f (𝟙 c) (𝟙 d)
  simpa only [MonoidalRightAction.actionHom_id, tensorHom_id, id_whiskerRight] using h

end Coherence

section Monad

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] (M : Type u₂) [Category.{v₂} M]
  [MonoidalRightAction B M] (S : B) [MonObj S]

/-- The monad `m ↦ m ⊙ᵣ S` on a category `M` with a right action of a monoidal category, for
a monoid object `S` of the acting category: the unit is `m ≅ m ⊙ᵣ 𝟙 ⟶ m ⊙ᵣ S` and the
multiplication is `(m ⊙ᵣ S) ⊙ᵣ S ≅ m ⊙ᵣ (S ⊗ S) ⟶ m ⊙ᵣ S`. -/
def rightActionMonad : Monad M where
  toFunctor := MonoidalRightAction.actionRight M S
  η :=
    { app := fun m => (ρᵣ m).inv ≫ m ⊴ᵣ (MonObj.one : 𝟙_ B ⟶ S)
      naturality := fun m m' f => by
        change f ≫ (ρᵣ m').inv ≫ m' ⊴ᵣ (MonObj.one : 𝟙_ B ⟶ S) =
          ((ρᵣ m).inv ≫ m ⊴ᵣ (MonObj.one : 𝟙_ B ⟶ S)) ≫ f ⊵ᵣ S
        rw [← MonoidalRightAction.actionUnitIso_inv_naturality_assoc, Category.assoc,
          MonoidalRightAction.action_exchange] }
  μ :=
    { app := fun m => (αᵣ m S S).inv ≫ m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S)
      naturality := fun m m' f => by
        change (f ⊵ᵣ S) ⊵ᵣ S ≫ (αᵣ m' S S).inv ≫ m' ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S) =
          ((αᵣ m S S).inv ≫ m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S)) ≫ f ⊵ᵣ S
        rw [actionHomLeft_actionHomLeft_assoc_inv_assoc, Category.assoc,
          MonoidalRightAction.action_exchange] }
  assoc := fun m => by
    change (((αᵣ m S S).inv ≫ m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S)) ⊵ᵣ S) ≫ (αᵣ m S S).inv ≫
        m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S) =
      ((αᵣ (m ⊙ᵣ S) S S).inv ≫ (m ⊙ᵣ S) ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S)) ≫ (αᵣ m S S).inv ≫
        m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S)
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      actionHomRight_actionHomLeft_assoc_inv_assoc, action_actionHomRight_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
      MonObj.mul_assoc, MonoidalRightAction.actionHomRight_comp,
      reassoc_of% (actionAssocIso_inv_pentagon m S S S),
      MonoidalRightAction.actionHomRight_inv_hom_assoc]
  left_unit := fun m => by
    change ((ρᵣ (m ⊙ᵣ S)).inv ≫ (m ⊙ᵣ S) ⊴ᵣ (MonObj.one : 𝟙_ B ⟶ S)) ≫ (αᵣ m S S).inv ≫
      m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S) = 𝟙 _
    rw [Category.assoc, action_actionHomRight_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp, MonObj.mul_one]
    simp
  right_unit := fun m => by
    change (((ρᵣ m).inv ≫ m ⊴ᵣ (MonObj.one : 𝟙_ B ⟶ S)) ⊵ᵣ S) ≫ (αᵣ m S S).inv ≫
      m ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S) = 𝟙 _
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      actionHomRight_actionHomLeft_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp, MonObj.one_mul]
    simp

end Monad

section Algebra

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M] {S : B} [MonObj S]

/-- For an object `x` of `B` with a unital and associative right action `r : x ⊗ S ⟶ x` of a
monoid object `S`, the object `m ⊙ᵣ x` is an algebra of the monad of acting by `S`, with
structure map `(m ⊙ᵣ x) ⊙ᵣ S ≅ m ⊙ᵣ (x ⊗ S) ⟶ m ⊙ᵣ x`. -/
def rightActionAlgebra (m : M) (x : B) (r : x ⊗ S ⟶ x)
    (hunit : x ◁ (MonObj.one : 𝟙_ B ⟶ S) ≫ r = (ρ_ x).hom)
    (hassoc : r ▷ S ≫ r = (α_ x S S).hom ≫ x ◁ (MonObj.mul : S ⊗ S ⟶ S) ≫ r) :
    (rightActionMonad M S).Algebra where
  A := m ⊙ᵣ x
  a := (αᵣ m x S).inv ≫ m ⊴ᵣ r
  unit := by
    change ((ρᵣ (m ⊙ᵣ x)).inv ≫ (m ⊙ᵣ x) ⊴ᵣ (MonObj.one : 𝟙_ B ⟶ S)) ≫ (αᵣ m x S).inv ≫
      m ⊴ᵣ r = 𝟙 _
    rw [Category.assoc, action_actionHomRight_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp, hunit]
    simp
  assoc := by
    change ((αᵣ (m ⊙ᵣ x) S S).inv ≫ (m ⊙ᵣ x) ⊴ᵣ (MonObj.mul : S ⊗ S ⟶ S)) ≫ (αᵣ m x S).inv ≫
        m ⊴ᵣ r =
      ((αᵣ m x S).inv ≫ m ⊴ᵣ r) ⊵ᵣ S ≫ (αᵣ m x S).inv ≫ m ⊴ᵣ r
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      actionHomRight_actionHomLeft_assoc_inv_assoc, action_actionHomRight_assoc_inv_assoc,
      ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
      hassoc, reassoc_of% (actionAssocIso_inv_pentagon m x S S)]
    simp only [MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_inv_hom_assoc]

/-- A morphism `f : m ⟶ m'` induces a morphism of algebras `m ⊙ᵣ x ⟶ m' ⊙ᵣ x`. -/
def rightActionAlgebraMapLeft {m m' : M} (f : m ⟶ m') (x : B) (r : x ⊗ S ⟶ x)
    (hunit : x ◁ (MonObj.one : 𝟙_ B ⟶ S) ≫ r = (ρ_ x).hom)
    (hassoc : r ▷ S ≫ r = (α_ x S S).hom ≫ x ◁ (MonObj.mul : S ⊗ S ⟶ S) ≫ r) :
    rightActionAlgebra m x r hunit hassoc ⟶ rightActionAlgebra m' x r hunit hassoc where
  f := f ⊵ᵣ x
  h := by
    change (f ⊵ᵣ x) ⊵ᵣ S ≫ (αᵣ m' x S).inv ≫ m' ⊴ᵣ r = ((αᵣ m x S).inv ≫ m ⊴ᵣ r) ≫ f ⊵ᵣ x
    rw [actionHomLeft_actionHomLeft_assoc_inv_assoc, Category.assoc,
      MonoidalRightAction.action_exchange]

/-- A morphism `g : x ⟶ x'` that commutes with the actions of `S` induces a morphism of
algebras `m ⊙ᵣ x ⟶ m ⊙ᵣ x'`. -/
def rightActionAlgebraMapRight (m : M) {x x' : B} (g : x ⟶ x') (r : x ⊗ S ⟶ x)
    (hunit : x ◁ (MonObj.one : 𝟙_ B ⟶ S) ≫ r = (ρ_ x).hom)
    (hassoc : r ▷ S ≫ r = (α_ x S S).hom ≫ x ◁ (MonObj.mul : S ⊗ S ⟶ S) ≫ r)
    (r' : x' ⊗ S ⟶ x')
    (hunit' : x' ◁ (MonObj.one : 𝟙_ B ⟶ S) ≫ r' = (ρ_ x').hom)
    (hassoc' : r' ▷ S ≫ r' = (α_ x' S S).hom ≫ x' ◁ (MonObj.mul : S ⊗ S ⟶ S) ≫ r')
    (hg : r ≫ g = g ▷ S ≫ r') :
    rightActionAlgebra m x r hunit hassoc ⟶ rightActionAlgebra m x' r' hunit' hassoc' where
  f := m ⊴ᵣ g
  h := by
    change (m ⊴ᵣ g) ⊵ᵣ S ≫ (αᵣ m x' S).inv ≫ m ⊴ᵣ r' = ((αᵣ m x S).inv ≫ m ⊴ᵣ r) ≫ m ⊴ᵣ g
    rw [actionHomRight_actionHomLeft_assoc_inv_assoc, Category.assoc,
      ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp, hg]

end Algebra

end TensorCat
