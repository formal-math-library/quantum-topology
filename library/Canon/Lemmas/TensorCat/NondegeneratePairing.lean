/-
Non-degenerate pairings and the transpose.
-/
import Canon.Lemmas.TensorCat.CoendRightDual
import Canon.TensorCat.CoendHopfPairing
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The transpose of a pairing of an object with itself

* `TensorCat.pairingTranspose_whiskerRight_comp_evaluation`: the transpose gives the pairing back.
* `TensorCat.isNondegeneratePairing_iff_exists_exactPairing`: a pairing has invertible transpose
  exactly when some exact pairing of the object with itself has it as its evaluation.
* `TensorCat.IsNondegeneratePairing.eq_zero_of_tensor`: a morphism to `G ⊗ F` is tested by pairing
  with it.
* `TensorCat.isNondegeneratePairing_of_eq_zero`: in an abelian category a pairing that no nonzero
  morphism annihilates on either side is non-degenerate.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The transpose of a pairing gives the pairing back through the evaluation. -/
theorem pairingTranspose_whiskerRight_comp_evaluation {F : C} [HasRightDual F]
    (ω : F ⊗ F ⟶ 𝟙_ C) : pairingTranspose ω ▷ F ≫ ε_ F (Fᘁ : C) = ω := by
  apply (tensorRightHomEquiv F F (Fᘁ : C) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [pairingTranspose, tensorRightHomEquiv]

/-- The transpose of a pairing is invertible exactly when some exact pairing of the object with
itself has it as its evaluation. -/
theorem isNondegeneratePairing_iff_exists_exactPairing {F : C} [HasRightDual F]
    (ω : F ⊗ F ⟶ 𝟙_ C) :
    IsNondegeneratePairing ω ↔
      ∃ P : ExactPairing F F, @ExactPairing.evaluation C _ _ F F P = ω := by
  have law := pairingTranspose_whiskerRight_comp_evaluation ω
  constructor
  · intro h
    have : IsIso (pairingTranspose ω) := h
    exact ⟨exactPairingCongrRight (asIso (pairingTranspose ω)), law⟩
  · rintro ⟨P, hP⟩
    let e : F ≅ (Fᘁ : C) := rightDualIso P HasRightDual.exact
    have he : e.hom ▷ F ≫ ε_ F (Fᘁ : C) = ω := by
      rw [← hP]
      have h := @rightAdjointMate_comp_evaluation C _ _ F F ⟨(Fᘁ : C)⟩ ⟨F⟩ (𝟙 F)
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
      exact h
    have : pairingTranspose ω = e.hom := by
      apply (cancel_mono (λ_ (Fᘁ : C)).inv).1
      rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
        ← tensorRightHomEquiv_whiskerRight_comp_evaluation, law, he]
    change IsIso (pairingTranspose ω)
    rw [this]
    infer_instance

variable {F : C} {ω : F ⊗ F ⟶ 𝟙_ C}

/-- A morphism to `G ⊗ F` is zero if pairing with it gives zero. -/
theorem IsNondegeneratePairing.eq_zero_of_tensor [Preadditive C] [MonoidalPreadditive C]
    [HasRightDual F] (hω : IsNondegeneratePairing ω) {A G : C} {b : A ⟶ G ⊗ F}
    (hb : b ▷ F ≫ (α_ G F F).hom ≫ G ◁ ω = 0) : b = 0 := by
  have : IsIso (pairingTranspose ω) := hω
  rw [← cancel_mono (G ◁ pairingTranspose ω), zero_comp]
  apply (tensorRightHomEquiv A F (Fᘁ : C) G).symm.injective
  calc _ = (b ▷ F ≫ (α_ G F F).hom ≫ G ◁ ω) ≫ (ρ_ G).hom := by
        conv_rhs => rw [← pairingTranspose_whiskerRight_comp_evaluation ω]
        simp [tensorRightHomEquiv]
    _ = _ := by
        rw [hb]
        simp [tensorRightHomEquiv]

/-- In an abelian category a pairing that no nonzero morphism annihilates on either side is
non-degenerate. -/
theorem isNondegeneratePairing_of_eq_zero [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
    (hl : ∀ {A : C} (a : A ⟶ F), a ▷ F ≫ ω = 0 → a = 0)
    (hr : ∀ {A : C} (a : A ⟶ F), F ◁ a ≫ ω = 0 → a = 0) : IsNondegeneratePairing ω := by
  have hm : Mono (pairingTranspose ω) := Preadditive.mono_of_cancel_zero _ fun a ha => hl a <| by
    rw [← pairingTranspose_whiskerRight_comp_evaluation ω, ← comp_whiskerRight_assoc, ha]
    simp
  have he : Epi (pairingTranspose ω) := Preadditive.epi_of_cancel_zero _ fun {Z} p hp => by
    have h : (Fᘁ : C) ◁ (ᘁp) ≫ ε_ F (Fᘁ : C) = p ▷ (ᘁZ : C) ≫ ε_ (ᘁZ : C) Z :=
      leftAdjointMate_comp_evaluation p
    have h0 : (ᘁp) = 0 := hr (ᘁp) <| by
      rw [← pairingTranspose_whiskerRight_comp_evaluation ω, whisker_exchange_assoc, h,
        ← comp_whiskerRight_assoc, hp]
      simp
    refine eq_of_whiskerRight_comp_evaluation (X := (ᘁZ : C)) ?_
    rw [← h, h0]
    simp
  exact isIso_of_mono_of_epi (pairingTranspose ω)

end TensorCat
