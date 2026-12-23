/-
Cointegrals become integrals through a non-degenerate pairing.
-/
import Canon.Lemmas.TensorCat.Shimizu.Nondegenerate
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.ThreeModular

/-!
# Integrals from cointegrals

Let `F` carry a product `m`, a counit `e`, a coproduct `Δ`, a unit `u` and a non-degenerate pairing
`ω` with `ω(ab, y) = ω(a, ω(b, y₁) y₂)` and `ω(a, u) = e(a)`.  If `ν` is a cointegral on both
sides, the element `Λ` with `ω(Λ, -) = ν` is an integral on both sides.

* `TensorCat.IsNondegeneratePairing.hom_ext`: a morphism into `F` is detected by the pairing.
* `TensorCat.IsNondegeneratePairing.exists_element`: every form is paired with an element.
* `TensorCat.exists_twoSidedIntegral_of_cointegral`: the integral.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C} [HasRightDual F]
  {ω : F ⊗ F ⟶ 𝟙_ C}

/-- For a non-degenerate pairing a morphism into `F` is determined by its pairing. -/
theorem IsNondegeneratePairing.hom_ext (h : IsNondegeneratePairing ω) {Z : C} {g g' : Z ⟶ F}
    (hg : g ▷ F ≫ ω = g' ▷ F ≫ ω) : g = g' := by
  have : IsIso (pairingTranspose ω) := h
  rw [← cancel_mono (pairingTranspose ω)]
  have key : ∀ a : Z ⟶ (Fᘁ : C), a ≫ (λ_ _).inv =
      tensorRightHomEquiv Z F (Fᘁ : C) (𝟙_ C) (a ▷ F ≫ ε_ F (Fᘁ : C)) := fun a => by
    rw [← Equiv.symm_apply_eq]
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  rw [← cancel_mono (λ_ (Fᘁ : C)).inv, key, key, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, pairingTranspose_whiskerRight_comp_evaluation, hg]

/-- For a non-degenerate pairing every form on `F` is the pairing with an element. -/
theorem IsNondegeneratePairing.exists_element (h : IsNondegeneratePairing ω) (ν : F ⟶ 𝟙_ C) :
    ∃ Λ : 𝟙_ C ⟶ F, (λ_ F).inv ≫ Λ ▷ F ≫ ω = ν := by
  have : IsIso (pairingTranspose ω) := h
  refine ⟨η_ F (Fᘁ : C) ≫ ν ▷ (Fᘁ : C) ≫ (λ_ _).hom ≫ inv (pairingTranspose ω), ?_⟩
  calc _ = (λ_ F).inv ≫ (η_ F (Fᘁ : C) ≫ ν ▷ (Fᘁ : C) ≫ (λ_ _).hom) ▷ F ≫
        ε_ F (Fᘁ : C) := by
        conv_lhs => arg 2; arg 2; rw [← pairingTranspose_whiskerRight_comp_evaluation ω]
        simp only [← comp_whiskerRight_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = 𝟙 _ ⊗≫ η_ F (Fᘁ : C) ▷ F ⊗≫ (ν ▷ ((Fᘁ : C) ⊗ F) ≫ 𝟙_ C ◁ ε_ F (Fᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ F (Fᘁ : C) ▷ F ≫ (α_ _ _ _).hom ≫ F ◁ ε_ F (Fᘁ : C)) ⊗≫ ν ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = ν := by
        rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- A nonzero two-sided cointegral gives a nonzero two-sided integral through a non-degenerate
pairing that turns the product into the coproduct and the unit into the counit. -/
theorem exists_twoSidedIntegral_of_cointegral [Preadditive C] [MonoidalPreadditive C]
    (hω : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F} {e : F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F}
    {u : 𝟙_ C ⟶ F}
    (hmul : m ▷ F ≫ ω = (α_ F F F).hom ≫
      F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω)
    (hunit : (ρ_ F).inv ≫ F ◁ u ≫ ω = e) {ν : F ⟶ 𝟙_ C} (hν0 : ν ≠ 0)
    (hl : Δ ≫ ν ▷ F ≫ (λ_ F).hom = ν ≫ u) (hr : Δ ≫ F ◁ ν ≫ (ρ_ F).hom = ν ≫ u) :
    ∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ IsTwoSidedIntegral m e Λ := by
  obtain ⟨Λ, hΛ⟩ := hω.exists_element ν
  refine ⟨Λ, fun h0 => hν0 ?_, ?_, ?_⟩
  · rw [← hΛ, h0]
    simp
  · refine hω.hom_ext ?_
    calc ((λ_ F).inv ≫ Λ ▷ F ≫ m) ▷ F ≫ ω
        = (λ_ F).inv ▷ F ≫ (Λ ▷ F) ▷ F ≫ m ▷ F ≫ ω := by simp
      _ = 𝟙 _ ⊗≫ (Λ ▷ (F ⊗ F) ≫
            F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom)) ⊗≫ ω := by
          rw [hmul]; monoidal
      _ = (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ (λ_ F).inv ≫ Λ ▷ F ≫ ω := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ F ◁ Δ ⊗≫ (ω ▷ F ≫ 𝟙_ C ◁ ν) ⊗≫ 𝟙 _ := by
          rw [hΛ]; monoidal
      _ = F ◁ (Δ ≫ F ◁ ν ≫ (ρ_ F).hom) ≫ ω := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (F ◁ ν ≫ ((ρ_ F).inv ≫ F ◁ u ≫ ω) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [hr]; monoidal
      _ = 𝟙 _ ⊗≫ (e ▷ F ≫ 𝟙_ C ◁ ν) ⊗≫ 𝟙 _ := by
          rw [hunit, whisker_exchange]
      _ = (e ≫ Λ) ▷ F ≫ ω := by
          rw [← hΛ]; monoidal
  · refine hω.hom_ext ?_
    calc ((ρ_ F).inv ≫ F ◁ Λ ≫ m) ▷ F ≫ ω
        = (ρ_ F).inv ▷ F ≫ (F ◁ Λ) ▷ F ≫ m ▷ F ≫ ω := by simp
      _ = 𝟙 _ ⊗≫ F ◁ (Λ ▷ F ≫
            F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ⊗≫ ω := by
          rw [hmul]; monoidal
      _ = 𝟙 _ ⊗≫ F ◁ (Δ ≫ ((λ_ F).inv ≫ Λ ▷ F ≫ ω) ▷ F ≫ (λ_ F).hom) ⊗≫ ω := by
          rw [← whisker_exchange_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ (F ◁ ν ≫ ((ρ_ F).inv ≫ F ◁ u ≫ ω) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [hΛ, hl]; monoidal
      _ = 𝟙 _ ⊗≫ (e ▷ F ≫ 𝟙_ C ◁ ν) ⊗≫ 𝟙 _ := by
          rw [hunit, whisker_exchange]
      _ = (e ≫ Λ) ▷ F ≫ ω := by
          rw [← hΛ]; monoidal

end TensorCat
