import Canon.Other.Proofs.Lemmas.Category.Monoidal.Elbows
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Mirroring three equal factors

In a symmetric monoidal category, exchanging the outer two of three equal factors is an involution,
and for a symmetric pairing it turns the pairing of one neighbouring pair into that of the other,
and keeps that of the outer pair. A symmetric copairing in front is turned into one behind.

## Main results

* `MonoidalElbows.mirror_mirror`, `MonoidalElbows.mirrored_fold`, `MonoidalElbows.mirror_fold`,
  `MonoidalElbows.mirror_outer`, `MonoidalElbows.insert_mirror`.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : C)

/-- Exchanging the outer two of three factors twice is the identity. -/
theorem mirror_mirror :
    (((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A) ≫
      (((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A) = 𝟙 ((A ⊗ A) ⊗ A) := by
  have h : (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom =
      (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv := by
    rw [← cancel_mono (α_ A A A).hom]
    simp
  rw [h]
  simp only [Category.assoc]
  simp [SymmetricCategory.symmetry,
    ← whiskerLeft_comp_assoc, ← comp_whiskerRight, ← comp_whiskerRight_assoc]

variable {A}

/-- The pairing of the first two factors behind a rotation pairs the last two behind an
exchange. -/
theorem mirrored_fold {e : A ⊗ A ⟶ 𝟙_ C} (he : (β_ A A).hom ≫ e = e) :
    (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom =
      (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  have h : e ▷ A ≫ (λ_ A).hom = (β_ (A ⊗ A) A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc]
    simp [braiding_tensorUnit_left]
  have hex : (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv =
      (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A := by
    rw [← cancel_epi (α_ A A A).inv]
    simp
  rw [reassoc_of% hex, ← comp_whiskerRight_assoc, he, h, BraidedCategory.braiding_tensor_left_hom]
  simp [← whiskerLeft_comp_assoc]

variable (A) in
/-- The exchange of the outer factors as a rotation after an exchange. -/
theorem mirror_eq :
    ((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A =
      (β_ A A).hom ▷ A ≫ (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp

/-- The exchanged first pairing is the second. -/
theorem mirror_fold {e : A ⊗ A ⟶ 𝟙_ C} (he : (β_ A A).hom ≫ e = e) :
    (((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A) ≫ e ▷ A ≫ (λ_ A).hom =
      (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  rw [mirror_eq A, Category.assoc, Category.assoc, mirrored_fold he,
    ← comp_whiskerRight_assoc, SymmetricCategory.symmetry]
  simp

/-- The exchange of the outer factors keeps their pairing. -/
theorem mirror_outer {e : A ⊗ A ⟶ 𝟙_ C} (he : (β_ A A).hom ≫ e = e) :
    (((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A) ≫
        (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom =
      (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  rw [mirror_eq A]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc (β_ A A).hom (β_ A A).hom, SymmetricCategory.symmetry]
  simp [← whiskerLeft_comp_assoc, he]

/-- A symmetric copairing in front, exchanged, is one behind. -/
theorem insert_mirror {c : 𝟙_ C ⟶ A ⊗ A} (hc : c ≫ (β_ A A).hom = c) :
    (λ_ A).inv ≫ c ▷ A ≫ ((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A =
      (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv := by
  rw [mirror_eq A, ← comp_whiskerRight_assoc, hc, BraidedCategory.braiding_naturality_left_assoc]
  simp [braiding_tensorUnit_left]

/-- An inserted and exchanged pair is kept by the exchange of the outer factors. -/
theorem insert_turn_mirror {c : 𝟙_ C ⟶ A ⊗ A} (hc : c ≫ (β_ A A).hom = c) :
    ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv) ≫ (β_ A A).hom ▷ A ≫
        ((α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom) ≫ (β_ A A).hom ▷ A =
      ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv) ≫ (β_ A A).hom ▷ A := by
  rw [mirror_eq A, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
    BraidedCategory.braiding_tensor_left_hom]
  simp [← whiskerLeft_comp_assoc, hc]

/-- A pair removed and inserted in front, and then paired behind, is the pair removed. -/
theorem IsZigzag.turned_fold {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A} (h : IsZigzag e c)
    (hc : c ≫ (β_ A A).hom = c) :
    (e ≫ c) ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom = e ▷ A ≫ (λ_ A).hom := by
  have h' := h.snd
  rw [hc] at h'
  calc _ = e ▷ A ≫ (λ_ A).hom ≫ (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
        simp
    _ = _ := by rw [h', Category.comp_id]

omit [SymmetricCategory C] in
/-- A pairing beside the second of two pairings removes two pairs separately. -/
theorem whiskerLeft_fold (e : A ⊗ A ⟶ 𝟙_ C) :
    A ◁ ((α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ≫ e =
      (A ◁ (α_ A A A).hom ≫ (α_ A A (A ⊗ A)).inv) ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
  rw [tensorHom_def', unitors_equal]
  simp

omit [SymmetricCategory C] in
/-- Two inserted pairs, with either inserted first. -/
theorem doubled_insert (c : 𝟙_ C ⟶ A ⊗ A) :
    c ≫ ((ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ c ≫ (α_ (A ⊗ A) A A).inv) =
      c ≫ ((λ_ A).inv ≫ c ▷ A) ▷ A := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← unitors_inv_equal,
    ← leftUnitor_inv_naturality_assoc]
  simp

end Canon.MonoidalElbows
