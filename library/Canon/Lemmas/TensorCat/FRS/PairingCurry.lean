import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Pairings and maps to the dual

* `CategoryTheory.pairingCurry_injective`: a pairing is determined by its map to the dual.
* `CategoryTheory.pairingCurry_braiding`: the map to the dual through the braided coevaluation is
  the map of the pairing preceded by the braiding.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The map `A ⟶ Aᘁ` of a pairing `A ⊗ A ⟶ 𝟙`. -/
def pairingCurry (A : C) (P : A ⊗ A ⟶ 𝟙_ C) : A ⟶ (Aᘁ : C) :=
  (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ P ▷ (Aᘁ : C) ≫ (λ_ (Aᘁ : C)).hom

omit [BraidedCategory C] in
/-- A pairing is determined by its map to the dual. -/
theorem pairingCurry_injective (A : C) : Function.Injective (pairingCurry A) := by
  intro P Q h
  have key : ∀ R : A ⊗ A ⟶ 𝟙_ C, pairingCurry A R ▷ A ≫ ε_ A (Aᘁ : C) = R := by
    intro R
    calc pairingCurry A R ▷ A ≫ ε_ A (Aᘁ : C) = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A) ⊗≫
          (R ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
            simp only [pairingCurry]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ R ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
      _ = R := by
            rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [← key P, ← key Q, h]

/-- The map to the dual of a pairing preceded by the braiding is its map through the braided
coevaluation: for `g = (t ▷ A) ≫ P`. -/
theorem pairingCurry_braiding (A : C) (t : A ⟶ A) (P : A ⊗ A ⟶ 𝟙_ C) :
    pairingCurry A ((β_ A A).hom ≫ t ▷ A ≫ P) =
      (λ_ A).inv ≫ (η_ A (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom ≫ (Aᘁ : C) ◁ t) ▷ A ≫
        (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ P ≫ (ρ_ (Aᘁ : C)).hom := by
  set A' : C := (Aᘁ : C)
  set g : A ⊗ A ⟶ 𝟙_ C := t ▷ A ≫ P
  have h1 : (ρ_ A).inv ≫ A ◁ η_ A A' ≫ (α_ A A A').inv ≫ (β_ A A).hom ▷ A' =
      (λ_ A).inv ≫ η_ A A' ▷ A ≫ (α_ A A' A).hom ≫ A ◁ (β_ A A').inv ≫ (α_ A A A').inv := by
    have h := BraidedCategory.braiding_naturality_right A (η_ A A')
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
    rw [← cancel_epi (ρ_ A).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono ((α_ A A A').hom ≫ A ◁ (β_ A A').hom ≫ (α_ A A' A).inv)]
    simp only [Category.assoc] at h ⊢
    rw [h]
    simp
  have h2 : g ▷ A' ≫ (λ_ A').hom = (β_ (A ⊗ A) A').hom ≫ A' ◁ g ≫ (ρ_ A').hom := by
    have h := BraidedCategory.braiding_naturality_left g A'
    rw [braiding_tensorUnit_left] at h
    rw [← cancel_mono (ρ_ A').inv]
    simpa using h
  have h3 : (α_ A A' A).hom ≫ A ◁ (β_ A A').inv ≫ (α_ A A A').inv ≫ (β_ (A ⊗ A) A').hom =
      (β_ A A').hom ▷ A ≫ (α_ A' A A).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp
  calc pairingCurry A ((β_ A A).hom ≫ g)
      = ((ρ_ A).inv ≫ A ◁ η_ A A' ≫ (α_ A A A').inv ≫ (β_ A A).hom ▷ A') ≫
          (g ▷ A' ≫ (λ_ A').hom) := by simp [pairingCurry, A']
    _ = (λ_ A).inv ≫ η_ A A' ▷ A ≫ ((α_ A A' A).hom ≫ A ◁ (β_ A A').inv ≫
          (α_ A A A').inv ≫ (β_ (A ⊗ A) A').hom) ≫ A' ◁ g ≫ (ρ_ A').hom := by
        rw [h1, h2]; simp only [Category.assoc]
    _ = _ := by
        rw [h3]
        simp only [comp_whiskerRight, Category.assoc, g, A',
          whiskerLeft_comp, associator_naturality_middle_assoc]

end CategoryTheory
