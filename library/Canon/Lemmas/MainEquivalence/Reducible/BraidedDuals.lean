import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

/-!
# Dual values of braided functors

A functor whose values are dual to those of a braided functor, with multiplicative pairings, is
braided.

## Main definition

* `SatakeTheory.MainEquivalence.DualPairing.braided`
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒱 𝒮 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [Category* 𝒮]
  [MonoidalCategory 𝒮] [SymmetricCategory 𝒮]

/-- **The dual of a braided functor is braided.** -/
abbrev DualPairing.braided {V : 𝒱 ⥤ 𝒮} [V.Braided] {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal]
    (h : DualPairing V V') : V'.Braided where
  braided X Y := by
    obtain ⟨U⟩ := X
    obtain ⟨W⟩ := Y
    let _ := h.exact (W ⊗ U)
    refine (bijective_whiskerLeft_evaluation (A := V.obj (W ⊗ U))
      (A' := V'.obj (op (W ⊗ U))) _).1 ((cancel_epi (μ V W U ▷ _)).1 ?_)
    have h₁ := h.map_evaluation (β_ W U).hom
    have h₂ := braiding_mulPairing (h.exact W).evaluation' (h.exact U).evaluation'
    have h₃ : (β_ (V.obj W) (V.obj U)).hom ▷ _ ≫ (μ V U W ⊗ₘ μ V' (op U) (op W)) ≫
        (h.exact (U ⊗ W)).evaluation' = _ ◁ (β_ (V'.obj (op U)) (V'.obj (op W))).hom ≫
          (μ V W U ⊗ₘ μ V' (op W) (op U)) ≫ (h.exact (W ⊗ U)).evaluation' := by
      rw [h.μ_evaluation, h.μ_evaluation, ← h₂, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        SymmetricCategory.symmetry, Category.id_comp, tensorHom_id]
    change _ ≫ _ ◁ (_ ≫ V'.map (β_ W U).hom.op) ≫ (h.exact (W ⊗ U)).evaluation' =
      _ ≫ _ ◁ _ ≫ (h.exact (W ⊗ U)).evaluation'
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h₁, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, Functor.LaxBraided.braided, MonoidalCategory.whiskerLeft_comp]
    rw [tensorHom_def, tensorHom_def, Category.assoc, Category.assoc, whisker_exchange_assoc] at h₃
    simpa only [comp_whiskerRight, Category.assoc] using h₃

end SatakeTheory.MainEquivalence

end
