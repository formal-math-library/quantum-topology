/-
Componentwise actions of a product of monoidal categories on a product of categories.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Products.Basic

/-!
# Componentwise actions on a product of categories

Let the monoidal categories `A₁` and `A₂` act on the left on the categories `M` and `N`.
Then the product monoidal category `A₁ × A₂` acts on the product category `M × N`
componentwise: `(a₁, a₂) ⊙ₗ (m, n) = (a₁ ⊙ₗ m, a₂ ⊙ₗ n)`.

* `TensorCat.prodLeftAction`: the componentwise left action.
* `TensorCat.prodRightAction`: the componentwise right action.
* `TensorCat.prodBimoduleCategory`: the product of two bimodule categories is a bimodule
  category for the componentwise actions, with the componentwise middle associator.

These are definitions and not instances: a product of two monoidal categories acting on
themselves would otherwise act on itself in two ways.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Left

variable {A₁ : Type u₁} [Category.{v₁} A₁] [MonoidalCategory A₁]
  {A₂ : Type u₂} [Category.{v₂} A₂] [MonoidalCategory A₂]
  {M : Type u₃} [Category.{v₃} M] {N : Type u₄} [Category.{v₄} N]
  [MonoidalLeftAction A₁ M] [MonoidalLeftAction A₂ N]

/-- The componentwise left action of a product of monoidal categories on a product of
categories: `(a₁, a₂) ⊙ₗ (m, n) = (a₁ ⊙ₗ m, a₂ ⊙ₗ n)`. -/
@[instance_reducible]
def prodLeftAction : MonoidalLeftAction (A₁ × A₂) (M × N) where
  actionObj a m := (a.1 ⊙ₗ m.1, a.2 ⊙ₗ m.2)
  actionHomLeft f m := Prod.mkHom (f.1 ⊵ₗ m.1) (f.2 ⊵ₗ m.2)
  actionHomRight a _ _ g := Prod.mkHom (a.1 ⊴ₗ g.1) (a.2 ⊴ₗ g.2)
  actionHom f g := Prod.mkHom (f.1 ⊙ₗₘ g.1) (f.2 ⊙ₗₘ g.2)
  actionAssocIso a a' m := (αₗ a.1 a'.1 m.1).prod (αₗ a.2 a'.2 m.2)
  actionUnitIso m := (λₗ m.1).prod (λₗ m.2)
  actionHom_def f g :=
    Prod.ext (MonoidalLeftAction.actionHom_def f.1 g.1) (MonoidalLeftAction.actionHom_def f.2 g.2)
  actionHomRight_id a m :=
    Prod.ext (MonoidalLeftAction.actionHomRight_id a.1 m.1)
      (MonoidalLeftAction.actionHomRight_id a.2 m.2)
  id_actionHomLeft a m :=
    Prod.ext (MonoidalLeftAction.id_actionHomLeft a.1 m.1)
      (MonoidalLeftAction.id_actionHomLeft a.2 m.2)
  actionHom_comp f₁ f₂ g₁ g₂ :=
    Prod.ext (MonoidalLeftAction.actionHom_comp f₁.1 f₂.1 g₁.1 g₂.1)
      (MonoidalLeftAction.actionHom_comp f₁.2 f₂.2 g₁.2 g₂.2)
  actionAssocIso_hom_naturality f g h :=
    Prod.ext (MonoidalLeftAction.actionAssocIso_hom_naturality f.1 g.1 h.1)
      (MonoidalLeftAction.actionAssocIso_hom_naturality f.2 g.2 h.2)
  actionUnitIso_hom_naturality f :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_hom_naturality f.1)
      (MonoidalLeftAction.actionUnitIso_hom_naturality f.2)
  whiskerLeft_actionHomLeft a _ _ f m :=
    Prod.ext (MonoidalLeftAction.whiskerLeft_actionHomLeft a.1 f.1 m.1)
      (MonoidalLeftAction.whiskerLeft_actionHomLeft a.2 f.2 m.2)
  whiskerRight_actionHomLeft a f m :=
    Prod.ext (MonoidalLeftAction.whiskerRight_actionHomLeft a.1 f.1 m.1)
      (MonoidalLeftAction.whiskerRight_actionHomLeft a.2 f.2 m.2)
  associator_actionHom a b c m :=
    Prod.ext (MonoidalLeftAction.associator_actionHom a.1 b.1 c.1 m.1)
      (MonoidalLeftAction.associator_actionHom a.2 b.2 c.2 m.2)
  leftUnitor_actionHom a m :=
    Prod.ext (MonoidalLeftAction.leftUnitor_actionHom a.1 m.1)
      (MonoidalLeftAction.leftUnitor_actionHom a.2 m.2)
  rightUnitor_actionHom a m :=
    Prod.ext (MonoidalLeftAction.rightUnitor_actionHom a.1 m.1)
      (MonoidalLeftAction.rightUnitor_actionHom a.2 m.2)

end Left

section Right

variable {B₁ : Type u₁} [Category.{v₁} B₁] [MonoidalCategory B₁]
  {B₂ : Type u₂} [Category.{v₂} B₂] [MonoidalCategory B₂]
  {M : Type u₃} [Category.{v₃} M] {N : Type u₄} [Category.{v₄} N]
  [MonoidalRightAction B₁ M] [MonoidalRightAction B₂ N]

/-- The componentwise right action of a product of monoidal categories on a product of
categories: `(m, n) ⊙ᵣ (b₁, b₂) = (m ⊙ᵣ b₁, n ⊙ᵣ b₂)`. -/
@[instance_reducible]
def prodRightAction : MonoidalRightAction (B₁ × B₂) (M × N) where
  actionObj m b := (m.1 ⊙ᵣ b.1, m.2 ⊙ᵣ b.2)
  actionHomRight m _ _ f := Prod.mkHom (m.1 ⊴ᵣ f.1) (m.2 ⊴ᵣ f.2)
  actionHomLeft g b := Prod.mkHom (g.1 ⊵ᵣ b.1) (g.2 ⊵ᵣ b.2)
  actionHom g f := Prod.mkHom (g.1 ⊙ᵣₘ f.1) (g.2 ⊙ᵣₘ f.2)
  actionAssocIso m b b' := (αᵣ m.1 b.1 b'.1).prod (αᵣ m.2 b.2 b'.2)
  actionUnitIso m := (ρᵣ m.1).prod (ρᵣ m.2)
  actionHom_def g f :=
    Prod.ext (MonoidalRightAction.actionHom_def g.1 f.1)
      (MonoidalRightAction.actionHom_def g.2 f.2)
  actionHomRight_id b m :=
    Prod.ext (MonoidalRightAction.actionHomRight_id b.1 m.1)
      (MonoidalRightAction.actionHomRight_id b.2 m.2)
  id_actionHomLeft b m :=
    Prod.ext (MonoidalRightAction.id_actionHomLeft b.1 m.1)
      (MonoidalRightAction.id_actionHomLeft b.2 m.2)
  actionHom_comp f₁ f₂ g₁ g₂ :=
    Prod.ext (MonoidalRightAction.actionHom_comp f₁.1 f₂.1 g₁.1 g₂.1)
      (MonoidalRightAction.actionHom_comp f₁.2 f₂.2 g₁.2 g₂.2)
  actionAssocIso_hom_naturality f g h :=
    Prod.ext (MonoidalRightAction.actionAssocIso_hom_naturality f.1 g.1 h.1)
      (MonoidalRightAction.actionAssocIso_hom_naturality f.2 g.2 h.2)
  actionUnitIso_hom_naturality f :=
    Prod.ext (MonoidalRightAction.actionUnitIso_hom_naturality f.1)
      (MonoidalRightAction.actionUnitIso_hom_naturality f.2)
  actionHomRight_whiskerRight f b m :=
    Prod.ext (MonoidalRightAction.actionHomRight_whiskerRight f.1 b.1 m.1)
      (MonoidalRightAction.actionHomRight_whiskerRight f.2 b.2 m.2)
  whiskerRight_actionHomLeft b _ _ f m :=
    Prod.ext (MonoidalRightAction.whiskerRight_actionHomLeft b.1 f.1 m.1)
      (MonoidalRightAction.whiskerRight_actionHomLeft b.2 f.2 m.2)
  actionHom_associator a b c m :=
    Prod.ext (MonoidalRightAction.actionHom_associator a.1 b.1 c.1 m.1)
      (MonoidalRightAction.actionHom_associator a.2 b.2 c.2 m.2)
  actionHom_leftUnitor b m :=
    Prod.ext (MonoidalRightAction.actionHom_leftUnitor b.1 m.1)
      (MonoidalRightAction.actionHom_leftUnitor b.2 m.2)
  actionHom_rightUnitor b m :=
    Prod.ext (MonoidalRightAction.actionHom_rightUnitor b.1 m.1)
      (MonoidalRightAction.actionHom_rightUnitor b.2 m.2)

end Right

section Bimodule

universe v u

variable {A₁ A₂ B₁ B₂ M N : Type u} [Category.{v} A₁] [MonoidalCategory A₁] [Category.{v} A₂]
  [MonoidalCategory A₂] [Category.{v} B₁] [MonoidalCategory B₁] [Category.{v} B₂]
  [MonoidalCategory B₂] [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction A₁ M] [MonoidalRightAction B₁ M] [BimoduleCategory A₁ B₁ M]
  [MonoidalLeftAction A₂ N] [MonoidalRightAction B₂ N] [BimoduleCategory A₂ B₂ N]

attribute [local instance] prodLeftAction prodRightAction

/-- The product of two bimodule categories is a bimodule category for the componentwise
actions, with the componentwise middle associator. -/
@[instance_reducible]
def prodBimoduleCategory : BimoduleCategory (A₁ × A₂) (B₁ × B₂) (M × N) where
  middleAssocIso a m b :=
    (BimoduleCategory.middleAssocIso a.1 m.1 b.1).prod
      (BimoduleCategory.middleAssocIso a.2 m.2 b.2)
  middleAssocIso_hom_naturality f g h :=
    Prod.ext (BimoduleCategory.middleAssocIso_hom_naturality f.1 g.1 h.1)
      (BimoduleCategory.middleAssocIso_hom_naturality f.2 g.2 h.2)
  pentagon_left a a' m b :=
    Prod.ext (BimoduleCategory.pentagon_left a.1 a'.1 m.1 b.1)
      (BimoduleCategory.pentagon_left a.2 a'.2 m.2 b.2)
  pentagon_right a m b b' :=
    Prod.ext (BimoduleCategory.pentagon_right a.1 m.1 b.1 b'.1)
      (BimoduleCategory.pentagon_right a.2 m.2 b.2 b'.2)
  triangle_left m b :=
    Prod.ext (BimoduleCategory.triangle_left m.1 b.1) (BimoduleCategory.triangle_left m.2 b.2)
  triangle_right a m :=
    Prod.ext (BimoduleCategory.triangle_right a.1 m.1) (BimoduleCategory.triangle_right a.2 m.2)

end Bimodule

end TensorCat
