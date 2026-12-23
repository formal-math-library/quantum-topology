import Canon.Other.Proofs.Category.Fusion.DualCategory
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Actions of rigid categories and the dual category

Acting by an object with a dual is left adjoint to acting by the dual, hence right exact. The
tensor product of the dual category is bilinear on morphisms.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ExactPairing

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

theorem actionHomRight_unitIso_inv (Y : C) (m : M) :
    Y ⊴ₗ (λₗ m).inv = (ρ_ Y).inv ⊵ₗ m ≫ (αₗ Y (𝟙_ C) m).hom := by
  rw [← cancel_mono (Y ⊴ₗ (λₗ m).hom), actionHomRight_inv_hom, Category.assoc,
    ← rightUnitor_actionHom, inv_hom_actionHomLeft]

theorem unitIso_hom_actionObj (Y : C) (m : M) :
    (λₗ (Y ⊙ₗ m : M)).hom = (αₗ (𝟙_ C) Y m).inv ≫ (λ_ Y).hom ⊵ₗ m := by
  simp

theorem actionHomRight_assocIso_hom_comp_inv (a b c : C) (m : M) :
    a ⊴ₗ (αₗ b c m).hom ≫ (αₗ a b (c ⊙ₗ m)).inv =
      (αₗ a (b ⊗ c) m).inv ≫ (α_ a b c).inv ⊵ₗ m ≫ (αₗ (a ⊗ b) c m).hom := by
  rw [← cancel_epi (αₗ a (b ⊗ c) m).hom, ← cancel_epi ((α_ a b c).hom ⊵ₗ m),
    ← cancel_mono (αₗ a b (c ⊙ₗ m)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, associator_actionHom,
    Iso.hom_inv_id_assoc, hom_inv_actionHomLeft_assoc]

theorem actionHomRight_assocIso_inv_comp (a b c : C) (m : M) :
    (αₗ a b (c ⊙ₗ m)).hom ≫ a ⊴ₗ (αₗ b c m).inv =
      (αₗ (a ⊗ b) c m).inv ≫ (α_ a b c).hom ⊵ₗ m ≫ (αₗ a (b ⊗ c) m).hom := by
  rw [← cancel_mono (a ⊴ₗ (αₗ b c m).hom)]
  simp only [Category.assoc, actionHomRight_inv_hom, Category.comp_id, associator_actionHom,
    Iso.inv_hom_id_assoc]

/-- Acting by the second member of an exact pairing is left adjoint to acting by the first. -/
noncomputable def actionLeftAdjunction (X Y : C) [ExactPairing X Y] :
    actionLeft M Y ⊣ actionLeft M X where
  unit :=
    { app := fun m => (λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom
      naturality := fun m m' f => by
        show f ≫ (λₗ m').inv ≫ η_ X Y ⊵ₗ m' ≫ (αₗ X Y m').hom =
          ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫ X ⊴ₗ Y ⊴ₗ f
        rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, tensor_actionHomRight]
        simp }
  counit :=
    { app := fun m => (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom
      naturality := fun m m' f => by
        show Y ⊴ₗ X ⊴ₗ f ≫ (αₗ Y X m').inv ≫ ε_ X Y ⊵ₗ m' ≫ (λₗ m').hom =
          ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) ≫ f
        have h₁ : Y ⊴ₗ X ⊴ₗ f ≫ (αₗ Y X m').inv = (αₗ Y X m).inv ≫ (Y ⊗ X) ⊴ₗ f := by simp
        rw [reassoc_of% h₁, action_exchange_assoc, ← actionUnitIso_hom_naturality]
        simp }
  left_triangle_components m := by
    show Y ⊴ₗ ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ ε_ X Y ⊵ₗ (Y ⊙ₗ m : M) ≫ (λₗ (Y ⊙ₗ m : M)).hom = 𝟙 (Y ⊙ₗ m)
    rw [actionHomRight_comp, actionHomRight_comp, actionHomRight_unitIso_inv,
      unitIso_hom_actionObj, actionHomLeft_action]
    simp only [Category.assoc]
    rw [reassoc_of% (actionHomRight_assocIso_hom_comp_inv Y X Y m)]
    have h : (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ _ _ _).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
      simp
    have h' := congrArg (· ⊵ₗ m) h
    simp only [comp_actionHomLeft, id_actionHomLeft, whiskerLeft_actionHomLeft,
      Category.assoc] at h'
    simpa using h'
  right_triangle_components m := by
    show ((λₗ (X ⊙ₗ m : M)).inv ≫ η_ X Y ⊵ₗ (X ⊙ₗ m : M) ≫ (αₗ X Y (X ⊙ₗ m)).hom) ≫
      X ⊴ₗ ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) = 𝟙 (X ⊙ₗ m)
    have hl : (λₗ (X ⊙ₗ m : M)).inv = (λ_ X).inv ⊵ₗ m ≫ (αₗ (𝟙_ C) X m).hom := by
      rw [← cancel_mono (λₗ (X ⊙ₗ m : M)).hom, Iso.inv_hom_id, unitIso_hom_actionObj,
        Category.assoc, Iso.hom_inv_id_assoc, inv_hom_actionHomLeft]
    have hr : X ⊴ₗ (λₗ m).hom = (αₗ X (𝟙_ C) m).inv ≫ (ρ_ X).hom ⊵ₗ m := by simp
    rw [hl, actionHomRight_comp, actionHomRight_comp, hr, actionHomLeft_action]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% (actionHomRight_assocIso_inv_comp X Y X m)]
    have h : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
      simp
    have h' := congrArg (· ⊵ₗ m) h
    simp only [comp_actionHomLeft, id_actionHomLeft, whiskerLeft_actionHomLeft,
      Category.assoc] at h'
    simpa using h'

/-- In a rigid category acting by an object is right exact. -/
theorem preservesFiniteColimits_actionLeft [RigidCategory C] (X : C) :
    PreservesFiniteColimits (actionLeft M X) := by
  have := (actionLeftAdjunction (M := M) (ᘁX) X).leftAdjoint_preservesColimits
  infer_instance

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [Preadditive M] [Linear k M]
  [IsBilinearAction k C M]

instance : MonoidalPreadditive (ModuleFunctor k C M M) where
  whiskerLeft_zero {X _ _} := by ext; exact X.functor.map_zero _ _
  zero_whiskerRight := by intros; ext; rfl
  whiskerLeft_add {X _ _} _ _ := by ext; exact X.functor.map_add
  add_whiskerRight := by intros; ext; rfl

instance : MonoidalLinear k (ModuleFunctor k C M M) where
  whiskerLeft_smul X _ _ r f := by ext; exact X.functor.map_smul r _
  smul_whiskerRight := by intros; ext; rfl

end Canon
