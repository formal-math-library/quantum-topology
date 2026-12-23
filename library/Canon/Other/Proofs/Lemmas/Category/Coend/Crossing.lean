import Canon.Other.Proofs.FactorizationHomology.GluingPattern
import Canon.Other.Proofs.Lemmas.Category.Coend.Product

/-!
# Existence of the crossings of a coend algebra

A natural exchange of two pairs of objects descends to an automorphism of the square of the coend
algebra when tensoring is a left adjoint. In particular the linked and the nested crossings exist.

## Main statements

* `Canon.exists_isLinkedCrossing`
* `Canon.exists_isNestedCrossing`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exchange of two pairs of objects, natural in all four. -/
def IsNaturalExchange (K : ∀ P Q R S : C, (R ⊗ S) ⊗ (P ⊗ Q) ⟶ (P ⊗ Q) ⊗ (R ⊗ S)) : Prop :=
  ∀ {P P' Q Q' R R' S S' : C} (p : P ⟶ P') (q : Q ⟶ Q') (r : R ⟶ R') (s : S ⟶ S'),
    ((r ⊗ₘ s) ⊗ₘ (p ⊗ₘ q)) ≫ K P' Q' R' S' = K P Q R S ≫ ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ s))

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] (F : CoendAlgebra C)

/-- A natural exchange descends to the square of the coend algebra. -/
theorem exists_exchange_desc (K : ∀ P Q R S : C, (R ⊗ S) ⊗ (P ⊗ Q) ⟶ (P ⊗ Q) ⊗ (R ⊗ S))
    (hK : IsNaturalExchange K) :
    ∃ L : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt, ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (F.ι W ⊗ₘ F.ι V) ≫ L = K (Vᘁ : C) V (Wᘁ : C) W ≫ (F.ι V ⊗ₘ F.ι W) := by
  have hn (W : C) [HasRightDual W] := F.isUniversal.exists_desc_whiskerLeft ((Wᘁ : C) ⊗ W)
    (fun V _ => K (Vᘁ : C) V (Wᘁ : C) W ≫ (F.ι V ⊗ₘ F.ι W)) fun {V V'} _ _ f => by
      have h₁ := hK (𝟙 (V'ᘁ : C)) f (𝟙 (Wᘁ : C)) (𝟙 W)
      have h₂ := hK (fᘁ) (𝟙 V) (𝟙 (Wᘁ : C)) (𝟙 W)
      simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at h₁ h₂
      rw [reassoc_of% h₁, reassoc_of% h₂, whiskerRight_comp_tensorHom,
        whiskerRight_comp_tensorHom, F.dinatural]
  choose n hn using hn
  obtain ⟨L, hL⟩ := F.isUniversal.exists_desc_whiskerRight F.pt (fun W _ => n W)
    fun {W W'} _ _ f => F.isUniversal.whiskerLeft_hom_ext _ fun V _ => by
      have h₁ := hK (𝟙 (Vᘁ : C)) (𝟙 V) (𝟙 (W'ᘁ : C)) f
      have h₂ := hK (𝟙 (Vᘁ : C)) (𝟙 V) (fᘁ) (𝟙 W)
      simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at h₁ h₂
      rw [whisker_exchange_assoc, whisker_exchange_assoc, hn, hn, reassoc_of% h₁,
        reassoc_of% h₂, whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom, F.dinatural]
  exact ⟨L, fun V W _ _ => by rw [tensorHom_def', Category.assoc, hL, hn]⟩

/-- A natural invertible exchange descends to an automorphism of the square. -/
theorem exists_exchange_iso (K : ∀ P Q R S : C, (R ⊗ S) ⊗ (P ⊗ Q) ≅ (P ⊗ Q) ⊗ (R ⊗ S))
    (hK : IsNaturalExchange fun P Q R S => (K P Q R S).hom) :
    ∃ L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt, ∀ (V W : C) [HasRightDual V] [HasRightDual W],
      (F.ι W ⊗ₘ F.ι V) ≫ L.hom = (K (Vᘁ : C) V (Wᘁ : C) W).hom ≫ (F.ι V ⊗ₘ F.ι W) := by
  obtain ⟨L, hL⟩ := exists_exchange_desc F _ hK
  obtain ⟨L', hL'⟩ := exists_exchange_desc F (fun P Q R S => (K R S P Q).inv)
    fun {P P' Q Q' R R' S S'} p q r s => by
      dsimp only
      rw [Iso.comp_inv_eq, Category.assoc, hK r s p q, Iso.inv_hom_id_assoc]
  refine ⟨⟨L, L', F.tensor_hom_ext _ _ fun W V _ _ => ?_, F.tensor_hom_ext _ _ fun V W _ _ => ?_⟩,
    hL⟩
  · rw [reassoc_of% (hL V W), hL' W V, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [reassoc_of% (hL' W V), hL V W, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The linked exchange of four objects. -/
def linkedExchange (P Q R S : C) : (R ⊗ S) ⊗ (P ⊗ Q) ≅ (P ⊗ Q) ⊗ (R ⊗ S) where
  hom := tensorμ R S P Q ≫ ((β_ R P).hom ⊗ₘ (β_ S Q).hom) ≫ tensorδ P Q R S
  inv := tensorμ P Q R S ≫ ((β_ R P).inv ⊗ₘ (β_ S Q).inv) ≫ tensorδ R S P Q
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The nested exchange of four objects. -/
def nestedExchange (P Q R S : C) : (R ⊗ S) ⊗ (P ⊗ Q) ≅ (P ⊗ Q) ⊗ (R ⊗ S) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ (R ⊗ S) P) Q ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso P (β_ Q (R ⊗ S)).symm ≪≫ (α_ _ _ _).symm

/-- The linked crossing exists. -/
theorem exists_isLinkedCrossing : ∃ L, IsLinkedCrossing F L := by
  obtain ⟨L, hL⟩ := exists_exchange_iso F linkedExchange fun {P P' Q Q' R R' S S'} p q r s => by
    dsimp only [linkedExchange]
    have hδ : ((p ⊗ₘ r) ⊗ₘ (q ⊗ₘ s)) ≫ tensorδ P' Q' R' S' =
        tensorδ P Q R S ≫ ((p ⊗ₘ q) ⊗ₘ (r ⊗ₘ s)) := by
      calc _ = tensorδ P Q R S ≫ (tensorμ P Q R S ≫ ((p ⊗ₘ r) ⊗ₘ (q ⊗ₘ s))) ≫
            tensorδ P' Q' R' S' := by simp
        _ = _ := by rw [← tensorμ_natural, Category.assoc, tensorμ_tensorδ, Category.comp_id]
    rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality,
      BraidedCategory.braiding_naturality, ← tensorHom_comp_tensorHom, Category.assoc, hδ,
      Category.assoc, Category.assoc]
  exact ⟨L, fun V W _ _ => hL V W⟩

/-- The nested crossing exists. -/
theorem exists_isNestedCrossing : ∃ N, IsNestedCrossing F N := by
  obtain ⟨L, hL⟩ := exists_exchange_iso F nestedExchange fun {P P' Q Q' R R' S S'} p q r s => by
    simp only [nestedExchange, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc]
    rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality, ← whiskerRight_comp_tensorHom_assoc,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
      BraidedCategory.braiding_inv_naturality, ← whiskerLeft_comp_tensorHom_assoc,
      associator_inv_naturality]
  exact ⟨L, fun V W _ _ => hL V W⟩

end Canon

end
