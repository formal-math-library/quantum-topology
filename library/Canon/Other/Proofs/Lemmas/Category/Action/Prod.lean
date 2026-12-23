import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Componentwise actions

A pair of categories acted on by two monoidal categories is acted on by their product,
componentwise, and by either of them on its own factor.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]
  {N : Type u₄} [Category.{v₄} N] [MonoidalLeftAction D N]

variable (C D M N) in
/-- The componentwise action of a pair of monoidal categories on a pair of categories, as a local
instance. -/
@[implicit_reducible]
def prodLeftAction : MonoidalLeftAction (C × D) (M × N) where
  actionObj x y := (x.1 ⊙ₗ y.1, x.2 ⊙ₗ y.2)
  actionHom f g := (f.1 ⊙ₗₘ g.1) ×ₘ (f.2 ⊙ₗₘ g.2)
  actionHomLeft f y := (f.1 ⊵ₗ y.1) ×ₘ (f.2 ⊵ₗ y.2)
  actionHomRight x _ _ g := (x.1 ⊴ₗ g.1) ×ₘ (x.2 ⊴ₗ g.2)
  actionAssocIso x x' y := Iso.prod (αₗ x.1 x'.1 y.1) (αₗ x.2 x'.2 y.2)
  actionUnitIso y := Iso.prod (λₗ y.1) (λₗ y.2)
  actionHom_def _ _ := Prod.ext (MonoidalLeftAction.actionHom_def _ _)
    (MonoidalLeftAction.actionHom_def _ _)
  actionHomRight_id _ _ := Prod.ext (MonoidalLeftAction.actionHomRight_id _ _)
    (MonoidalLeftAction.actionHomRight_id _ _)
  id_actionHomLeft _ _ := Prod.ext (MonoidalLeftAction.id_actionHomLeft _ _)
    (MonoidalLeftAction.id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Prod.ext (MonoidalLeftAction.actionHom_comp _ _ _ _)
    (MonoidalLeftAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ :=
    Prod.ext (MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _)
      (MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_hom_naturality _)
      (MonoidalLeftAction.actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft _ _ _ _ _ :=
    Prod.ext (MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _)
      (MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _)
  whiskerRight_actionHomLeft _ _ _ :=
    Prod.ext (MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _)
      (MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _)
  associator_actionHom _ _ _ _ := Prod.ext (MonoidalLeftAction.associator_actionHom _ _ _ _)
    (MonoidalLeftAction.associator_actionHom _ _ _ _)
  leftUnitor_actionHom _ _ := Prod.ext (MonoidalLeftAction.leftUnitor_actionHom _ _)
    (MonoidalLeftAction.leftUnitor_actionHom _ _)
  rightUnitor_actionHom _ _ := Prod.ext (MonoidalLeftAction.rightUnitor_actionHom _ _)
    (MonoidalLeftAction.rightUnitor_actionHom _ _)

variable (C D) in
/-- The componentwise right action of a pair of monoidal categories on a pair of categories, as a
local instance. -/
@[implicit_reducible]
def prodRightAction {M' : Type u₃} [Category.{v₃} M'] [MonoidalRightAction C M']
    {N' : Type u₄} [Category.{v₄} N']
    [MonoidalRightAction D N'] :
    MonoidalRightAction (C × D) (M' × N') where
  actionObj y x := (y.1 ⊙ᵣ x.1, y.2 ⊙ᵣ x.2)
  actionHom g f := (g.1 ⊙ᵣₘ f.1) ×ₘ (g.2 ⊙ᵣₘ f.2)
  actionHomLeft g x := (g.1 ⊵ᵣ x.1) ×ₘ (g.2 ⊵ᵣ x.2)
  actionHomRight y _ _ f := (y.1 ⊴ᵣ f.1) ×ₘ (y.2 ⊴ᵣ f.2)
  actionAssocIso y x x' := Iso.prod (αᵣ y.1 x.1 x'.1) (αᵣ y.2 x.2 x'.2)
  actionUnitIso y := Iso.prod (ρᵣ y.1) (ρᵣ y.2)
  actionHom_def _ _ := Prod.ext (MonoidalRightAction.actionHom_def _ _)
    (MonoidalRightAction.actionHom_def _ _)
  actionHomRight_id _ _ := Prod.ext (MonoidalRightAction.actionHomRight_id _ _)
    (MonoidalRightAction.actionHomRight_id _ _)
  id_actionHomLeft _ _ := Prod.ext (MonoidalRightAction.id_actionHomLeft _ _)
    (MonoidalRightAction.id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Prod.ext (MonoidalRightAction.actionHom_comp _ _ _ _)
    (MonoidalRightAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ :=
    Prod.ext (MonoidalRightAction.actionAssocIso_hom_naturality _ _ _)
    (MonoidalRightAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ := Prod.ext (MonoidalRightAction.actionUnitIso_hom_naturality _)
    (MonoidalRightAction.actionUnitIso_hom_naturality _)
  actionHomRight_whiskerRight _ _ _ :=
    Prod.ext (MonoidalRightAction.actionHomRight_whiskerRight _ _ _)
    (MonoidalRightAction.actionHomRight_whiskerRight _ _ _)
  whiskerRight_actionHomLeft _ _ _ _ _ :=
    Prod.ext (MonoidalRightAction.whiskerRight_actionHomLeft _ _ _)
    (MonoidalRightAction.whiskerRight_actionHomLeft _ _ _)
  actionHom_associator _ _ _ _ := Prod.ext (MonoidalRightAction.actionHom_associator _ _ _ _)
    (MonoidalRightAction.actionHom_associator _ _ _ _)
  actionHom_leftUnitor _ _ := Prod.ext (MonoidalRightAction.actionHom_leftUnitor _ _)
    (MonoidalRightAction.actionHom_leftUnitor _ _)
  actionHom_rightUnitor _ _ := Prod.ext (MonoidalRightAction.actionHom_rightUnitor _ _)
    (MonoidalRightAction.actionHom_rightUnitor _ _)

variable (C M N) in
/-- A left action on the first of two categories, as one on pairs, as a local instance. -/
@[implicit_reducible]
def fstFactorLeftAction : MonoidalLeftAction C (M × N) where
  actionObj x y := (x ⊙ₗ y.1, y.2)
  actionHom f g := (f ⊙ₗₘ g.1) ×ₘ g.2
  actionHomLeft f y := (f ⊵ₗ y.1) ×ₘ 𝟙 y.2
  actionHomRight x _ _ g := (x ⊴ₗ g.1) ×ₘ g.2
  actionAssocIso x x' y := Iso.prod (αₗ x x' y.1) (Iso.refl y.2)
  actionUnitIso y := Iso.prod (λₗ y.1) (Iso.refl y.2)
  actionHom_def _ _ := Prod.ext (MonoidalLeftAction.actionHom_def _ _) (by simp)
  actionHomRight_id _ _ := Prod.ext (MonoidalLeftAction.actionHomRight_id _ _) (by simp)
  id_actionHomLeft _ _ := Prod.ext (MonoidalLeftAction.id_actionHomLeft _ _) (by simp)
  actionHom_comp _ _ _ _ := Prod.ext (MonoidalLeftAction.actionHom_comp _ _ _ _) (by simp)
  actionAssocIso_hom_naturality _ _ _ :=
    Prod.ext (MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _) (by simp)
  actionUnitIso_hom_naturality _ :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_hom_naturality _) (by simp)
  whiskerLeft_actionHomLeft _ _ _ _ _ :=
    Prod.ext (MonoidalLeftAction.whiskerLeft_actionHomLeft _ _ _) (by simp)
  whiskerRight_actionHomLeft _ _ _ :=
    Prod.ext (MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _) (by simp)
  associator_actionHom _ _ _ _ :=
    Prod.ext (MonoidalLeftAction.associator_actionHom _ _ _ _) (by simp)
  leftUnitor_actionHom _ _ := Prod.ext (MonoidalLeftAction.leftUnitor_actionHom _ _) (by simp)
  rightUnitor_actionHom _ _ := Prod.ext (MonoidalLeftAction.rightUnitor_actionHom _ _) (by simp)

variable (C) in
/-- A right action on the second of two categories, as one on pairs, as a local instance. -/
@[implicit_reducible]
def sndFactorRightAction (M' : Type u₃) [Category.{v₃} M'] (N' : Type u₄) [Category.{v₄} N']
    [MonoidalRightAction C N'] : MonoidalRightAction C (M' × N') where
  actionObj y x := (y.1, y.2 ⊙ᵣ x)
  actionHom g f := g.1 ×ₘ (g.2 ⊙ᵣₘ f)
  actionHomLeft g x := g.1 ×ₘ (g.2 ⊵ᵣ x)
  actionHomRight y _ _ f := 𝟙 y.1 ×ₘ (y.2 ⊴ᵣ f)
  actionAssocIso y x x' := Iso.prod (Iso.refl y.1) (αᵣ y.2 x x')
  actionUnitIso y := Iso.prod (Iso.refl y.1) (ρᵣ y.2)
  actionHom_def _ _ := Prod.ext (by simp) (MonoidalRightAction.actionHom_def _ _)
  actionHomRight_id _ _ := Prod.ext (by simp) (MonoidalRightAction.actionHomRight_id _ _)
  id_actionHomLeft _ _ := Prod.ext (by simp) (MonoidalRightAction.id_actionHomLeft _ _)
  actionHom_comp _ _ _ _ := Prod.ext (by simp) (MonoidalRightAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality _ _ _ :=
    Prod.ext (by simp) (MonoidalRightAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ :=
    Prod.ext (by simp) (MonoidalRightAction.actionUnitIso_hom_naturality _)
  actionHomRight_whiskerRight _ _ _ :=
    Prod.ext (by simp) (MonoidalRightAction.actionHomRight_whiskerRight _ _ _)
  whiskerRight_actionHomLeft _ _ _ _ _ :=
    Prod.ext (by simp) (MonoidalRightAction.whiskerRight_actionHomLeft _ _ _)
  actionHom_associator _ _ _ _ :=
    Prod.ext (by simp) (MonoidalRightAction.actionHom_associator _ _ _ _)
  actionHom_leftUnitor _ _ := Prod.ext (by simp) (MonoidalRightAction.actionHom_leftUnitor _ _)
  actionHom_rightUnitor _ _ := Prod.ext (by simp) (MonoidalRightAction.actionHom_rightUnitor _ _)

end Canon
