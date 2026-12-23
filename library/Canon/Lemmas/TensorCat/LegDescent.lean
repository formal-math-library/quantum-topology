import Canon.Lemmas.TensorCat.LegFamily
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Morphisms out of a noetherian quotient of the coend of `X ⊗ X∨`

Let the morphisms `i_X : X ⊗ X∨ ⟶ F` be dinatural and jointly epimorphic, in an abelian category
with duals, and `F` a noetherian object.  Then one of them is an epimorphism, and the dinatural
families that kill what the `i_X` kill are those that factor through `F`.

* `TensorCat.IsLegFamily.exists_epi`: one of the legs is an epimorphism.
* `TensorCat.IsLegFamily.eq_zero_of_lift`: morphisms to `F` are tested on the legs.
* `TensorCat.IsLegFamily.exists_comp_eq`, `TensorCat.IsLegFamily.exists_tensorHom_comp_eq`:
  morphisms out of `F` and out of `F ⊗ F`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- In a dinatural family the component of a retract factors through that of the whole, in a way
that does not depend on the family. -/
theorem exists_comp_eq_of_retract {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] {A B : C} {s : A ⟶ B} {r : B ⟶ A} (h : s ≫ r = 𝟙 A) :
    ∃ t : A ⊗ (ᘁA : C) ⟶ B ⊗ (ᘁB : C), ∀ {Z : C} {g : ∀ X : C, X ⊗ (ᘁX : C) ⟶ Z},
      (∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ g B = A ◁ (ᘁf) ≫ g A) → t ≫ g B = g A :=
  ⟨A ◁ (ᘁr) ≫ s ▷ (ᘁB : C), fun {Z g} hg => by
    rw [Category.assoc, hg, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_leftAdjointMate, h,
      leftAdjointMate_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]⟩

namespace IsLegFamily

section LeftRigid

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [LeftRigidCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hi : IsLegFamily i) [IsNoetherianObject F]
include hi

/-- Some leg to a noetherian object is an epimorphism. -/
theorem exists_epi : ∃ X : C, Epi (i X) := by
  obtain ⟨-, ⟨X, rfl⟩, hX⟩ := (wellFounded_gt (α := Subobject F)).has_min
    (Set.range fun X : C => imageSubobject (i X)) ⟨_, 𝟙_ C, rfl⟩
  refine ⟨X, Preadditive.epi_of_cancel_zero _ fun {Z} c hc => hi.hom_ext fun Y => ?_⟩
  obtain ⟨t, ht⟩ := exists_comp_eq_of_retract (biprod.inl_fst (X := X) (Y := Y))
  obtain ⟨u, hu⟩ := exists_comp_eq_of_retract (biprod.inr_snd (X := X) (Y := Y))
  have heq : imageSubobject (i X) = imageSubobject (i (X ⊞ Y)) :=
    eq_of_le_of_not_lt (by rw [← ht hi.dinatural]; exact imageSubobject_comp_le _ _) (hX _ ⟨_, rfl⟩)
  rw [← hu hi.dinatural, ← imageSubobject_arrow_comp (i (X ⊞ Y)), ← Subobject.ofLE_arrow heq.ge]
  simp only [Category.assoc, imageSubobject_arrow_comp_eq_zero hc, comp_zero]

/-- A morphism to `F` is zero if it is so wherever it lifts to a leg. -/
theorem eq_zero_of_lift {A : C} {a : A ⟶ F}
    (h : ∀ {X B : C} (p : B ⟶ X ⊗ (ᘁX : C)) (q : B ⟶ A), p ≫ i X = q ≫ a → p ≫ i X = 0) :
    a = 0 := by
  obtain ⟨X, hX⟩ := hi.exists_epi
  rw [← cancel_epi (pullback.snd (i X) a), ← pullback.condition, comp_zero]
  exact h _ _ pullback.condition

/-- A dinatural family that kills what the legs kill factors through them. -/
theorem exists_comp_eq {Z : C} {g : ∀ X : C, X ⊗ (ᘁX : C) ⟶ Z}
    (hg : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ≫ g B = A ◁ (ᘁf) ≫ g A)
    (hk : ∀ {X A : C} (a : A ⟶ X ⊗ (ᘁX : C)), a ≫ i X = 0 → a ≫ g X = 0) :
    ∃ h : F ⟶ Z, ∀ X : C, i X ≫ h = g X := by
  obtain ⟨X, hX⟩ := hi.exists_epi
  refine ⟨Abelian.epiDesc (i X) (g X) (hk _ (kernel.condition _)), fun Y => ?_⟩
  obtain ⟨t, ht⟩ := exists_comp_eq_of_retract (biprod.inl_fst (X := X) (Y := Y))
  obtain ⟨u, hu⟩ := exists_comp_eq_of_retract (biprod.inr_snd (X := X) (Y := Y))
  have : Epi (i (X ⊞ Y)) := by
    have : Epi (t ≫ i (X ⊞ Y)) := by rwa [ht hi.dinatural]
    exact epi_of_epi t _
  have e : Abelian.epiDesc (i X) (g X) (hk _ (kernel.condition _)) =
      Abelian.epiDesc (i (X ⊞ Y)) (g (X ⊞ Y)) (hk _ (kernel.condition _)) := by
    rw [← cancel_epi (i X), Abelian.comp_epiDesc, ← ht hi.dinatural, Category.assoc,
      Abelian.comp_epiDesc, ht hg]
  rw [e, ← hu hi.dinatural, Category.assoc, Abelian.comp_epiDesc, hu hg]

end LeftRigid

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hi : IsLegFamily i)
  [IsNoetherianObject F]
include hi

/-- A dinatural family beside an object on the right that kills what the legs kill factors through
them. -/
theorem exists_whiskerRight_comp_eq {W Z : C} {g : ∀ X : C, (X ⊗ (ᘁX : C)) ⊗ W ⟶ Z}
    (hg : ∀ {A B : C} (f : A ⟶ B), f ▷ (ᘁB : C) ▷ W ≫ g B = (A ◁ (ᘁf)) ▷ W ≫ g A)
    (hk : ∀ {X A : C} (a : A ⟶ X ⊗ (ᘁX : C)), a ≫ i X = 0 → a ▷ W ≫ g X = 0) :
    ∃ h : F ⊗ W ⟶ Z, ∀ X : C, i X ▷ W ≫ h = g X := by
  obtain ⟨h, hh⟩ := hi.exists_comp_eq (g := fun X => tensorRightHomEquiv _ W (Wᘁ : C) Z (g X))
    (fun f => (tensorRightHomEquiv _ W (Wᘁ : C) Z).symm.injective <| by
      rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg f])
    (fun a ha => (tensorRightHomEquiv _ W (Wᘁ : C) Z).symm.injective <| by
      rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, hk a ha]
      simp [tensorRightHomEquiv])
  exact ⟨(tensorRightHomEquiv F W (Wᘁ : C) Z).symm h, fun X => by
    rw [← tensorRightHomEquiv_symm_naturality, hh, Equiv.symm_apply_apply]⟩

/-- A dinatural family beside an object on the left that kills what the legs kill factors through
them. -/
theorem exists_whiskerLeft_comp_eq {U Z : C} {g : ∀ X : C, U ⊗ (X ⊗ (ᘁX : C)) ⟶ Z}
    (hg : ∀ {A B : C} (f : A ⟶ B), U ◁ f ▷ (ᘁB : C) ≫ g B = U ◁ A ◁ (ᘁf) ≫ g A)
    (hk : ∀ {X A : C} (a : A ⟶ X ⊗ (ᘁX : C)), a ≫ i X = 0 → U ◁ a ≫ g X = 0) :
    ∃ h : U ⊗ F ⟶ Z, ∀ X : C, U ◁ i X ≫ h = g X := by
  obtain ⟨h, hh⟩ := hi.exists_comp_eq (g := fun X => tensorLeftHomEquiv _ (ᘁU : C) U Z (g X))
    (fun f => (tensorLeftHomEquiv _ (ᘁU : C) U Z).symm.injective <| by
      rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg f])
    (fun a ha => (tensorLeftHomEquiv _ (ᘁU : C) U Z).symm.injective <| by
      rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, hk a ha]
      simp [tensorLeftHomEquiv])
  exact ⟨(tensorLeftHomEquiv F (ᘁU : C) U Z).symm h, fun X => by
    rw [← tensorLeftHomEquiv_symm_naturality, hh, Equiv.symm_apply_apply]⟩

/-- A family that is dinatural in two variables and kills what the legs kill factors through the
pairs of legs. -/
theorem exists_tensorHom_comp_eq {Z : C}
    {t : ∀ X Y : C, (X ⊗ (ᘁX : C)) ⊗ (Y ⊗ (ᘁY : C)) ⟶ Z}
    (ht₁ : ∀ {A B : C} (f : A ⟶ B) (Y : C), f ▷ (ᘁB : C) ▷ (Y ⊗ (ᘁY : C)) ≫ t B Y =
      (A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ t A Y)
    (ht₂ : ∀ (X : C) {A B : C} (f : A ⟶ B), (X ⊗ (ᘁX : C)) ◁ f ▷ (ᘁB : C) ≫ t X B =
      (X ⊗ (ᘁX : C)) ◁ A ◁ (ᘁf) ≫ t X A)
    (hk₁ : ∀ {X A : C} (a : A ⟶ X ⊗ (ᘁX : C)), a ≫ i X = 0 →
      ∀ Y : C, a ▷ (Y ⊗ (ᘁY : C)) ≫ t X Y = 0)
    (hk₂ : ∀ {Y A : C} (a : A ⟶ Y ⊗ (ᘁY : C)), a ≫ i Y = 0 →
      ∀ X : C, (X ⊗ (ᘁX : C)) ◁ a ≫ t X Y = 0) :
    ∃ h : F ⊗ F ⟶ Z, ∀ X Y : C, (i X ⊗ₘ i Y) ≫ h = t X Y := by
  choose k hk using fun Y : C => hi.exists_whiskerRight_comp_eq (g := fun X => t X Y)
    (fun f => ht₁ f Y) fun a ha => hk₁ a ha Y
  obtain ⟨h, hh⟩ := hi.exists_whiskerLeft_comp_eq (g := k)
    (fun f => hi.right_hom_ext fun X => by
      rw [← whisker_exchange_assoc, hk, ht₂, ← whisker_exchange_assoc, hk])
    (fun a ha => hi.right_hom_ext fun X => by
      rw [← whisker_exchange_assoc, hk, hk₂ a ha, comp_zero])
  exact ⟨h, fun X Y => by rw [MonoidalCategory.tensorHom_def, Category.assoc, hh, hk]⟩

end IsLegFamily

end TensorCat
