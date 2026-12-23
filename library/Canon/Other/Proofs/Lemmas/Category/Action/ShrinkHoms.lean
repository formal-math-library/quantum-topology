import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Actions on a copy with small spaces of morphisms

An action of a monoidal category on a locally small category gives one on its copy with small
spaces of morphisms, to be switched on as a local instance where it is used.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v v' u u'

variable {X : Type u} [Category.{v} X] [LocallySmall.{w} X]

open ShrinkHoms (toShrinkHoms fromShrinkHoms)

attribute [-simp] ShrinkHoms.inverse_map ShrinkHoms.functor_map ShrinkHoms.id_def
  ShrinkHoms.comp_def ShrinkHoms.inverse_obj

@[simp]
theorem shrinkHoms_inverse_map_functor_map {a b : X} (f : a ⟶ b) :
    (ShrinkHoms.inverse X).map ((ShrinkHoms.functor X).map f) = f :=
  (equivShrink _).symm_apply_apply f

/-- Two morphisms of the small copy are equal if their images are. -/
theorem shrinkHoms_hom_ext {a b : ShrinkHoms X} {f g : a ⟶ b}
    (h : (ShrinkHoms.inverse X).map f = (ShrinkHoms.inverse X).map g) : f = g :=
  (ShrinkHoms.inverse X).map_injective h

variable {E : Type u'} [Category.{v'} E] [MonoidalCategory E]

/-- A left action, transferred to the copy with small spaces of morphisms. -/
@[instance_reducible]
noncomputable def shrinkHomsLeftActionStruct [MonoidalLeftAction E X] :
    MonoidalLeftActionStruct E (ShrinkHoms X) where
  actionObj e a := toShrinkHoms (e ⊙ₗ fromShrinkHoms a)
  actionHomLeft f a := (ShrinkHoms.functor X).map (f ⊵ₗ fromShrinkHoms a)
  actionHomRight e {_ _} g := (ShrinkHoms.functor X).map (e ⊴ₗ (ShrinkHoms.inverse X).map g)
  actionAssocIso e e' a := (ShrinkHoms.functor X).mapIso (αₗ e e' (fromShrinkHoms a))
  actionUnitIso a := (ShrinkHoms.functor X).mapIso (λₗ (fromShrinkHoms a))

attribute [local instance] shrinkHomsLeftActionStruct

@[simp]
theorem shrinkHoms_inverse_actionHomLeft [MonoidalLeftAction E X] {e e' : E} (f : e ⟶ e')
    (a : ShrinkHoms X) :
    (ShrinkHoms.inverse X).map (f ⊵ₗ a) = f ⊵ₗ (ShrinkHoms.inverse X).obj a :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_actionHomRight [MonoidalLeftAction E X] (e : E) {a b : ShrinkHoms X}
    (g : a ⟶ b) :
    (ShrinkHoms.inverse X).map (e ⊴ₗ g) = e ⊴ₗ (ShrinkHoms.inverse X).map g :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_actionHom [MonoidalLeftAction E X] {e e' : E} (f : e ⟶ e')
    {a b : ShrinkHoms X} (g : a ⟶ b) :
    (ShrinkHoms.inverse X).map (f ⊙ₗₘ g) = f ⊙ₗₘ (ShrinkHoms.inverse X).map g := by
  rw [MonoidalLeftAction.actionHom_def]
  change (ShrinkHoms.inverse X).map (f ⊵ₗ a ≫ e' ⊴ₗ g) = _
  rw [Functor.map_comp, shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_actionHomRight]
  rfl

@[simp]
theorem shrinkHoms_inverse_leftAssoc_hom [MonoidalLeftAction E X] (e e' : E) (a : ShrinkHoms X) :
    (ShrinkHoms.inverse X).map (αₗ e e' a).hom = (αₗ e e' ((ShrinkHoms.inverse X).obj a)).hom :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_leftAssoc_inv [MonoidalLeftAction E X] (e e' : E) (a : ShrinkHoms X) :
    (ShrinkHoms.inverse X).map (αₗ e e' a).inv = (αₗ e e' ((ShrinkHoms.inverse X).obj a)).inv :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_leftUnit_hom [MonoidalLeftAction E X] (a : ShrinkHoms X) :
    (ShrinkHoms.inverse X).map (λₗ[E] a).hom = (λₗ[E] ((ShrinkHoms.inverse X).obj a)).hom :=
  shrinkHoms_inverse_map_functor_map _

/-- A left action on a category gives one on its copy with small spaces of morphisms. -/
@[instance_reducible]
noncomputable def shrinkHomsLeftAction [MonoidalLeftAction E X] :
    MonoidalLeftAction E (ShrinkHoms X) where
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  id_actionHomLeft _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  actionHom_comp _ _ _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  actionAssocIso_hom_naturality _ _ _ :=
    shrinkHoms_hom_ext (by simp; exact MonoidalLeftAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ :=
    shrinkHoms_hom_ext (by
      rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_leftUnit_hom,
        shrinkHoms_inverse_leftUnit_hom, shrinkHoms_inverse_actionHomRight]
      exact MonoidalLeftAction.actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft _ {_ _} _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  whiskerRight_actionHomLeft _ _ _ :=
    shrinkHoms_hom_ext (by simp; exact MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _)
  associator_actionHom _ _ _ _ :=
    shrinkHoms_hom_ext (by simp; exact MonoidalLeftAction.associator_actionHom _ _ _ _)
  leftUnitor_actionHom _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  rightUnitor_actionHom _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)

attribute [local instance] shrinkHomsLeftAction

/-- A right action, transferred to the copy with small spaces of morphisms. -/
@[instance_reducible]
noncomputable def shrinkHomsRightActionStruct [MonoidalRightAction E X] :
    MonoidalRightActionStruct E (ShrinkHoms X) where
  actionObj a e := toShrinkHoms (fromShrinkHoms a ⊙ᵣ e)
  actionHomRight a {_ _} f := (ShrinkHoms.functor X).map (fromShrinkHoms a ⊴ᵣ f)
  actionHomLeft {_ _} g e := (ShrinkHoms.functor X).map ((ShrinkHoms.inverse X).map g ⊵ᵣ e)
  actionAssocIso a e e' := (ShrinkHoms.functor X).mapIso (αᵣ (fromShrinkHoms a) e e')
  actionUnitIso a := (ShrinkHoms.functor X).mapIso (ρᵣ (fromShrinkHoms a))

attribute [local instance] shrinkHomsRightActionStruct

@[simp]
theorem shrinkHoms_inverse_rightActionHomRight [MonoidalRightAction E X] (a : ShrinkHoms X)
    {e e' : E} (f : e ⟶ e') :
    (ShrinkHoms.inverse X).map (a ⊴ᵣ f) = (ShrinkHoms.inverse X).obj a ⊴ᵣ f :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_rightActionHomLeft [MonoidalRightAction E X] {a b : ShrinkHoms X}
    (g : a ⟶ b) (e : E) :
    (ShrinkHoms.inverse X).map (g ⊵ᵣ e) = (ShrinkHoms.inverse X).map g ⊵ᵣ e :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_rightActionHom [MonoidalRightAction E X] {a b : ShrinkHoms X}
    (g : a ⟶ b) {e e' : E} (f : e ⟶ e') :
    (ShrinkHoms.inverse X).map (g ⊙ᵣₘ f) = (ShrinkHoms.inverse X).map g ⊙ᵣₘ f := by
  rw [MonoidalRightAction.actionHom_def]
  change (ShrinkHoms.inverse X).map (g ⊵ᵣ e ≫ b ⊴ᵣ f) = _
  rw [Functor.map_comp, shrinkHoms_inverse_rightActionHomLeft,
    shrinkHoms_inverse_rightActionHomRight]
  rfl

@[simp]
theorem shrinkHoms_inverse_rightAssoc_hom [MonoidalRightAction E X] (a : ShrinkHoms X) (e e' : E) :
    (ShrinkHoms.inverse X).map (αᵣ a e e').hom = (αᵣ ((ShrinkHoms.inverse X).obj a) e e').hom :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_rightAssoc_inv [MonoidalRightAction E X] (a : ShrinkHoms X) (e e' : E) :
    (ShrinkHoms.inverse X).map (αᵣ a e e').inv = (αᵣ ((ShrinkHoms.inverse X).obj a) e e').inv :=
  shrinkHoms_inverse_map_functor_map _

@[simp]
theorem shrinkHoms_inverse_rightUnit_hom [MonoidalRightAction E X] (a : ShrinkHoms X) :
    (ShrinkHoms.inverse X).map (MonoidalRightAction.actionUnitIso (C := E) a).hom =
      (MonoidalRightAction.actionUnitIso (C := E) ((ShrinkHoms.inverse X).obj a)).hom :=
  shrinkHoms_inverse_map_functor_map _

/-- A right action on a category gives one on its copy with small spaces of morphisms. -/
@[instance_reducible]
noncomputable def shrinkHomsRightAction [MonoidalRightAction E X] :
    MonoidalRightAction E (ShrinkHoms X) where
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  id_actionHomLeft _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  actionHom_comp _ _ _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  actionAssocIso_hom_naturality _ _ _ :=
    shrinkHoms_hom_ext (by simp; exact MonoidalRightAction.actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality _ :=
    shrinkHoms_hom_ext (by
      rw [Functor.map_comp, Functor.map_comp, shrinkHoms_inverse_rightUnit_hom,
        shrinkHoms_inverse_rightUnit_hom, shrinkHoms_inverse_rightActionHomLeft]
      exact MonoidalRightAction.actionUnitIso_hom_naturality _)
  actionHomRight_whiskerRight _ _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  whiskerRight_actionHomLeft _ {_ _} _ _ :=
    shrinkHoms_hom_ext (by simp; exact MonoidalRightAction.whiskerRight_actionHomLeft _ _ _)
  actionHom_associator _ _ _ _ :=
    shrinkHoms_hom_ext (by simp; exact MonoidalRightAction.actionHom_associator _ _ _ _)
  actionHom_leftUnitor _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)
  actionHom_rightUnitor _ _ :=
    shrinkHoms_hom_ext (by simp; rfl)

attribute [local instance] shrinkHomsRightAction

end Canon
