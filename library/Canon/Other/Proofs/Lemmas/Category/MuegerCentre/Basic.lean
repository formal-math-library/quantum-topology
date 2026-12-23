import Canon.Other.Proofs.Category.MuegerCentre
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Closure properties of centralizers

Centralizing is symmetric and passes to retracts, tensor products and duals. So centralizers and
the Müger centre are replete, monoidal and closed under retracts and duals, and their full
subcategories inherit a braided monoidal structure from the ambient category.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace Centralizes

variable {X X' Y Y' Z : C}

/-- Two objects centralize each other exactly when each braiding is the inverse of the other. -/
theorem iff_braiding_eq : Centralizes X Y ↔ (β_ X Y).hom = (β_ Y X).inv :=
  Iso.comp_hom_eq_id (β_ Y X)

/-- Centralizing is symmetric. -/
theorem symm (h : Centralizes X Y) : Centralizes Y X := by
  rw [iff_braiding_eq] at h
  simp [Centralizes, h]

/-- Every object centralizes the tensor unit. -/
theorem unit_right (X : C) : Centralizes X (𝟙_ C) := by
  simp [Centralizes]

/-- The double braiding is natural in its second variable. -/
theorem whiskerLeft_comp_monodromy (X : C) (f : Y ⟶ Y') :
    X ◁ f ≫ (β_ X Y').hom ≫ (β_ Y' X).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ X ◁ f := by
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]

/-- An object that centralizes another centralizes each retract of it. -/
theorem of_retract_right (r : Retract Y Y') (h : Centralizes X Y') : Centralizes X Y := by
  have key := whiskerLeft_comp_monodromy X r.i
  rw [show (β_ X Y').hom ≫ (β_ Y' X).hom = 𝟙 (X ⊗ Y') from h, Category.comp_id] at key
  have := congrArg (· ≫ X ◁ r.r) key
  simpa [Centralizes, ← whiskerLeft_comp] using this.symm

/-- Centralizing only depends on the isomorphism class of the second object. -/
theorem of_iso_right (e : Y ≅ Y') (h : Centralizes X Y) : Centralizes X Y' :=
  of_retract_right ⟨e.inv, e.hom, e.inv_hom_id⟩ h

/-- An object that centralizes two objects centralizes their tensor product. -/
theorem tensor_right (hY : Centralizes X Y) (hZ : Centralizes X Z) : Centralizes X (Y ⊗ Z) := by
  rw [iff_braiding_eq] at hY hZ
  simp [Centralizes, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom, hY, hZ]

/-- An object centralizes the dual of every object that it centralizes. -/
theorem exactPairing (Y Y' : C) [ExactPairing Y Y'] (h : Centralizes X Y) : Centralizes X Y' := by
  apply (tensorRightHomEquiv (X ⊗ Y') Y Y' X).symm.injective
  have key := whiskerLeft_comp_monodromy X (ε_ Y Y')
  rw [show (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 _ from unit_right X,
    Category.comp_id] at key
  have hM : (β_ X (Y' ⊗ Y)).hom ≫ (β_ (Y' ⊗ Y) X).hom =
      (α_ X Y' Y).inv ≫ ((β_ X Y').hom ≫ (β_ Y' X).hom) ▷ Y ≫ (α_ X Y' Y).hom := by
    simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
      comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, show (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ from h,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hM] at key
  change _ ▷ Y ≫ (α_ X Y' Y).hom ≫ X ◁ ε_ Y Y' ≫ (ρ_ X).hom =
    _ ▷ Y ≫ (α_ X Y' Y).hom ≫ X ◁ ε_ Y Y' ≫ (ρ_ X).hom
  conv_rhs => rw [key]
  simp

end Centralizes

section centralizer

variable (K : ObjectProperty C)

instance : (centralizer K).IsClosedUnderIsomorphisms where
  of_iso e h Y hY := ((h Y hY).symm.of_iso_right e).symm

instance : (centralizer K).IsStableUnderRetracts where
  of_retract r h Y hY := ((h Y hY).symm.of_retract_right r).symm

instance : (centralizer K).IsMonoidal where
  prop_unit Y _ := (Centralizes.unit_right Y).symm
  prop_tensor _ _ h₁ h₂ Y hY := ((h₁ Y hY).symm.tensor_right (h₂ Y hY).symm).symm

/-- A centralizer contains the dual of each of its objects. -/
theorem centralizer_exactPairing {X X' : C} [ExactPairing X X'] (h : centralizer K X) :
    centralizer K X' :=
  fun Y hY => (Centralizes.exactPairing X X' (h Y hY).symm).symm

/-- A centralizer is closed under the chosen duals. -/
theorem centralizer_rightDual [RightRigidCategory C] {X : C} (h : centralizer K X) :
    centralizer K Xᘁ :=
  centralizer_exactPairing K h

/-- A larger class of objects has a smaller centralizer. -/
theorem centralizer_antitone {K' : ObjectProperty C} (h : K ≤ K') :
    centralizer K' ≤ centralizer K :=
  fun _ hX Y hY => hX Y (h Y hY)

/-- A class of objects lies in the centralizer of its centralizer. -/
theorem le_centralizer_centralizer : K ≤ centralizer (centralizer K) :=
  fun X hX _ hY => (hY X hX).symm

end centralizer

/-- An object lies in the Müger centre exactly when it centralizes every object. -/
theorem muegerCentre_iff {X : C} : muegerCentre C X ↔ ∀ Y, Centralizes X Y :=
  ⟨fun h Y => h Y trivial, fun h Y _ => h Y⟩

instance : (muegerCentre C).IsClosedUnderIsomorphisms :=
  inferInstanceAs (centralizer ⊤).IsClosedUnderIsomorphisms

instance : (muegerCentre C).IsStableUnderRetracts :=
  inferInstanceAs (centralizer ⊤).IsStableUnderRetracts

instance : (muegerCentre C).IsMonoidal :=
  inferInstanceAs (centralizer ⊤).IsMonoidal

end Canon
