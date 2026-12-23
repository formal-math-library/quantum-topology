import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Actions through the factors of a product

An action of either factor of a product of monoidal categories gives one of the product.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M]

/-- A left action of the first factor, as one of the product. -/
@[instance_reducible]
def fstLeftAction [MonoidalLeftAction C M] : MonoidalLeftAction (C × D) M where
  actionObj p m := p.1 ⊙ₗ m
  actionHomLeft f m := f.1 ⊵ₗ m
  actionHomRight p _ _ g := p.1 ⊴ₗ g
  actionHom f g := f.1 ⊙ₗₘ g
  actionAssocIso p q m := αₗ p.1 q.1 m
  actionUnitIso m := λₗ m
  actionHom_def f g := MonoidalLeftAction.actionHom_def f.1 g
  actionHomRight_id p m := MonoidalLeftAction.actionHomRight_id p.1 m
  id_actionHomLeft p m := MonoidalLeftAction.id_actionHomLeft p.1 m
  actionHom_comp f f' g g' := MonoidalLeftAction.actionHom_comp f.1 f'.1 g g'
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality f.1 g.1 h
  actionUnitIso_hom_naturality f := MonoidalLeftAction.actionUnitIso_hom_naturality f
  whiskerLeft_actionHomLeft p _ _ f m :=
    MonoidalLeftAction.whiskerLeft_actionHomLeft p.1 f.1 m
  whiskerRight_actionHomLeft p f m :=
    MonoidalLeftAction.whiskerRight_actionHomLeft p.1 f.1 m
  associator_actionHom p q r m := MonoidalLeftAction.associator_actionHom p.1 q.1 r.1 m
  leftUnitor_actionHom p m := MonoidalLeftAction.leftUnitor_actionHom p.1 m
  rightUnitor_actionHom p m := MonoidalLeftAction.rightUnitor_actionHom p.1 m

/-- A left action of the second factor, as one of the product. -/
@[instance_reducible]
def sndLeftAction [MonoidalLeftAction D M] : MonoidalLeftAction (C × D) M where
  actionObj p m := p.2 ⊙ₗ m
  actionHomLeft f m := f.2 ⊵ₗ m
  actionHomRight p _ _ g := p.2 ⊴ₗ g
  actionHom f g := f.2 ⊙ₗₘ g
  actionAssocIso p q m := αₗ p.2 q.2 m
  actionUnitIso m := λₗ m
  actionHom_def f g := MonoidalLeftAction.actionHom_def f.2 g
  actionHomRight_id p m := MonoidalLeftAction.actionHomRight_id p.2 m
  id_actionHomLeft p m := MonoidalLeftAction.id_actionHomLeft p.2 m
  actionHom_comp f f' g g' := MonoidalLeftAction.actionHom_comp f.2 f'.2 g g'
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality f.2 g.2 h
  actionUnitIso_hom_naturality f := MonoidalLeftAction.actionUnitIso_hom_naturality f
  whiskerLeft_actionHomLeft p _ _ f m :=
    MonoidalLeftAction.whiskerLeft_actionHomLeft p.2 f.2 m
  whiskerRight_actionHomLeft p f m :=
    MonoidalLeftAction.whiskerRight_actionHomLeft p.2 f.2 m
  associator_actionHom p q r m := MonoidalLeftAction.associator_actionHom p.2 q.2 r.2 m
  leftUnitor_actionHom p m := MonoidalLeftAction.leftUnitor_actionHom p.2 m
  rightUnitor_actionHom p m := MonoidalLeftAction.rightUnitor_actionHom p.2 m

/-- A right action of the first factor, as one of the product. -/
@[instance_reducible]
def fstRightAction [MonoidalRightAction C M] : MonoidalRightAction (C × D) M where
  actionObj m p := m ⊙ᵣ p.1
  actionHomLeft g p := g ⊵ᵣ p.1
  actionHomRight m _ _ f := m ⊴ᵣ f.1
  actionHom g f := g ⊙ᵣₘ f.1
  actionAssocIso m p q := αᵣ m p.1 q.1
  actionUnitIso m := ρᵣ m
  actionHom_def g f := MonoidalRightAction.actionHom_def g f.1
  actionHomRight_id p m := MonoidalRightAction.actionHomRight_id p.1 m
  id_actionHomLeft p m := MonoidalRightAction.id_actionHomLeft p.1 m
  actionHom_comp g g' f f' := MonoidalRightAction.actionHom_comp g g' f.1 f'.1
  actionAssocIso_hom_naturality g f f' :=
    MonoidalRightAction.actionAssocIso_hom_naturality g f.1 f'.1
  actionUnitIso_hom_naturality g := MonoidalRightAction.actionUnitIso_hom_naturality g
  actionHomRight_whiskerRight f p m :=
    MonoidalRightAction.actionHomRight_whiskerRight f.1 p.1 m
  whiskerRight_actionHomLeft p _ _ f m :=
    MonoidalRightAction.whiskerRight_actionHomLeft p.1 f.1 m
  actionHom_associator p q r m := MonoidalRightAction.actionHom_associator p.1 q.1 r.1 m
  actionHom_leftUnitor p m := MonoidalRightAction.actionHom_leftUnitor p.1 m
  actionHom_rightUnitor p m := MonoidalRightAction.actionHom_rightUnitor p.1 m

/-- A right action of the second factor, as one of the product. -/
@[instance_reducible]
def sndRightAction [MonoidalRightAction D M] : MonoidalRightAction (C × D) M where
  actionObj m p := m ⊙ᵣ p.2
  actionHomLeft g p := g ⊵ᵣ p.2
  actionHomRight m _ _ f := m ⊴ᵣ f.2
  actionHom g f := g ⊙ᵣₘ f.2
  actionAssocIso m p q := αᵣ m p.2 q.2
  actionUnitIso m := ρᵣ m
  actionHom_def g f := MonoidalRightAction.actionHom_def g f.2
  actionHomRight_id p m := MonoidalRightAction.actionHomRight_id p.2 m
  id_actionHomLeft p m := MonoidalRightAction.id_actionHomLeft p.2 m
  actionHom_comp g g' f f' := MonoidalRightAction.actionHom_comp g g' f.2 f'.2
  actionAssocIso_hom_naturality g f f' :=
    MonoidalRightAction.actionAssocIso_hom_naturality g f.2 f'.2
  actionUnitIso_hom_naturality g := MonoidalRightAction.actionUnitIso_hom_naturality g
  actionHomRight_whiskerRight f p m :=
    MonoidalRightAction.actionHomRight_whiskerRight f.2 p.2 m
  whiskerRight_actionHomLeft p _ _ f m :=
    MonoidalRightAction.whiskerRight_actionHomLeft p.2 f.2 m
  actionHom_associator p q r m := MonoidalRightAction.actionHom_associator p.2 q.2 r.2 m
  actionHom_leftUnitor p m := MonoidalRightAction.actionHom_leftUnitor p.2 m
  actionHom_rightUnitor p m := MonoidalRightAction.actionHom_rightUnitor p.2 m

end Canon
