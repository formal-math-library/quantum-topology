import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Actions restricted along monoidal functors

A monoidal functor `F : A ⥤ C` turns a category acted on by `C` into one acted on by `A`.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  (F : A ⥤ C) [F.Monoidal] (M : Type u₃) [Category.{v₃} M]

/-- The right action of `A` on `M` through a monoidal functor `F : A ⥤ C`: an object `a` acts as
`F a`. -/
@[instance_reducible]
def restrictRightAction [MonoidalRightAction C M] : MonoidalRightAction A M where
  actionObj m a := m ⊙ᵣ F.obj a
  actionHomLeft f a := f ⊵ᵣ F.obj a
  actionHomRight m _ _ g := m ⊴ᵣ F.map g
  actionHom f g := f ⊙ᵣₘ F.map g
  actionAssocIso m a b :=
    { hom := m ⊴ᵣ δ F a b ≫ (MonoidalRightAction.actionAssocIso m (F.obj a) (F.obj b)).hom
      inv := (MonoidalRightAction.actionAssocIso m (F.obj a) (F.obj b)).inv ≫ m ⊴ᵣ μ F a b
      hom_inv_id := by simp [← MonoidalRightAction.actionHomRight_comp]
      inv_hom_id := by simp [← MonoidalRightAction.actionHomRight_comp_assoc] }
  actionUnitIso m :=
    { hom := m ⊴ᵣ η F ≫ (MonoidalRightAction.actionUnitIso m).hom
      inv := (MonoidalRightAction.actionUnitIso m).inv ≫ m ⊴ᵣ ε F
      hom_inv_id := by simp [← MonoidalRightAction.actionHomRight_comp]
      inv_hom_id := by simp [← MonoidalRightAction.actionHomRight_comp_assoc] }
  actionHom_def f g := MonoidalRightAction.actionHom_def f _
  actionHomRight_id a m := by simp
  id_actionHomLeft a m := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [MonoidalRightAction.actionHom_comp]
  actionAssocIso_hom_naturality {d₁ d₂ a b c e} f g h := by
    change (f ⊙ᵣₘ F.map (g ⊗ₘ h)) ≫ d₂ ⊴ᵣ δ F b e ≫ _ =
      (d₁ ⊴ᵣ δ F a c ≫ _) ≫ ((f ⊙ᵣₘ F.map g) ⊙ᵣₘ F.map h)
    rw [Category.assoc, ← MonoidalRightAction.actionAssocIso_hom_naturality,
      ← MonoidalRightAction.id_actionHom, ← MonoidalRightAction.id_actionHom,
      ← MonoidalRightAction.actionHom_comp_assoc, ← MonoidalRightAction.actionHom_comp_assoc,
      δ_natural, Category.id_comp, Category.comp_id]
  actionUnitIso_hom_naturality {d d'} f := by
    change (d ⊴ᵣ η F ≫ _) ≫ f = f ⊵ᵣ F.obj (𝟙_ A) ≫ d' ⊴ᵣ η F ≫ _
    rw [Category.assoc, MonoidalRightAction.actionUnitIso_hom_naturality,
      MonoidalRightAction.action_exchange_assoc]
  actionHomRight_whiskerRight f c d := by
    simp only [Functor.Monoidal.map_whiskerRight, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc]
  whiskerRight_actionHomLeft c _ _ f d := by
    simp only [Functor.Monoidal.map_whiskerLeft, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.action_actionHomRight, Category.assoc, Iso.hom_inv_id_assoc]
  actionHom_associator a b c m := by
    have h := congrArg (m ⊴ᵣ ·) (Functor.OplaxMonoidal.associativity (F := F) a b c)
    simp only [MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc] at h
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.action_actionHomRight,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% h]
    simp
  actionHom_leftUnitor a m := by
    simp only [Functor.Monoidal.map_leftUnitor, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_whiskerRight,
      MonoidalRightAction.actionHom_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc]
  actionHom_rightUnitor a m := by
    simp only [Functor.Monoidal.map_rightUnitor, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.action_actionHomRight, MonoidalRightAction.actionHom_rightUnitor,
      Category.assoc, Iso.hom_inv_id_assoc]

/-- The left action of `A` on `M` through a monoidal functor `F : A ⥤ C`: an object `a` acts as
`F a`. -/
@[instance_reducible]
def restrictLeftAction [MonoidalLeftAction C M] : MonoidalLeftAction A M where
  actionObj a m := F.obj a ⊙ₗ m
  actionHomLeft f m := F.map f ⊵ₗ m
  actionHomRight a _ _ g := F.obj a ⊴ₗ g
  actionHom f g := F.map f ⊙ₗₘ g
  actionAssocIso a b m :=
    { hom := δ F a b ⊵ₗ m ≫ (MonoidalLeftAction.actionAssocIso (F.obj a) (F.obj b) m).hom
      inv := (MonoidalLeftAction.actionAssocIso (F.obj a) (F.obj b) m).inv ≫ μ F a b ⊵ₗ m
      hom_inv_id := by simp [← MonoidalLeftAction.comp_actionHomLeft]
      inv_hom_id := by simp [← MonoidalLeftAction.comp_actionHomLeft_assoc] }
  actionUnitIso m :=
    { hom := η F ⊵ₗ m ≫ (MonoidalLeftAction.actionUnitIso m).hom
      inv := (MonoidalLeftAction.actionUnitIso m).inv ≫ ε F ⊵ₗ m
      hom_inv_id := by simp [← MonoidalLeftAction.comp_actionHomLeft]
      inv_hom_id := by simp [← MonoidalLeftAction.comp_actionHomLeft_assoc] }
  actionHom_def f g := MonoidalLeftAction.actionHom_def _ g
  actionHomRight_id a m := by simp
  id_actionHomLeft a m := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [MonoidalLeftAction.actionHom_comp]
  actionAssocIso_hom_naturality {a b c e d₁ d₂} f g h := by
    change (F.map (f ⊗ₘ g) ⊙ₗₘ h) ≫ δ F b e ⊵ₗ d₂ ≫ _ =
      (δ F a c ⊵ₗ d₁ ≫ _) ≫ (F.map f ⊙ₗₘ F.map g ⊙ₗₘ h)
    rw [Category.assoc, ← MonoidalLeftAction.actionAssocIso_hom_naturality,
      ← MonoidalLeftAction.actionHom_id, ← MonoidalLeftAction.actionHom_id,
      ← MonoidalLeftAction.actionHom_comp_assoc, ← MonoidalLeftAction.actionHom_comp_assoc,
      δ_natural, Category.id_comp, Category.comp_id]
  actionUnitIso_hom_naturality {d d'} f := by
    change (η F ⊵ₗ d ≫ _) ≫ f = F.obj (𝟙_ A) ⊴ₗ f ≫ η F ⊵ₗ d' ≫ _
    rw [Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.action_exchange_assoc]
  whiskerLeft_actionHomLeft c _ _ f d := by
    simp only [Functor.Monoidal.map_whiskerLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc]
  whiskerRight_actionHomLeft c f d := by
    simp only [Functor.Monoidal.map_whiskerRight, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc]
  associator_actionHom a b c m := by
    have h := congrArg (· ⊵ₗ m) (Functor.OplaxMonoidal.associativity (F := F) a b c)
    simp only [MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft] at h
    simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomLeft_action,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalLeftAction.associator_actionHom, reassoc_of% h]
    simp
  leftUnitor_actionHom a m := by
    simp only [Functor.Monoidal.map_leftUnitor, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomLeft_action, MonoidalLeftAction.leftUnitor_actionHom,
      Category.assoc, Iso.hom_inv_id_assoc]
  rightUnitor_actionHom a m := by
    simp only [Functor.Monoidal.map_rightUnitor, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.whiskerLeft_actionHomLeft,
      MonoidalLeftAction.rightUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc]

end Canon
