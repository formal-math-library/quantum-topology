import Canon.Lemmas.MainEquivalence.Reducible.DualArrows
import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors

/-!
# Products with dual values

Let objects with duals absorb further factors.  Then the pairing of a product with its dual is the
pairing of the further factor after the evaluation of the other one.

## Main results

* `SatakeTheory.MainEquivalence.whiskerRight_comp_evaluation`: pairings of products in two steps.
* `SatakeTheory.MainEquivalence.DualPairing.map_mulPairing`: pairings of products of dual values.
* `MainEquivalence.tensorLeftAdjunction_homEquiv_symm`: the adjunction of products with dual
  objects is evaluation.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace MainEquivalence

/-- The adjunction of products with dual objects is evaluation. -/
theorem tensorLeftAdjunction_homEquiv_symm {C : Type*} [Category* C] [MonoidalCategory C]
    {W W' Q Y : C} [ExactPairing W' W] (f : Q ⟶ W' ⊗ Y) :
    ((tensorLeftAdjunction W' W).homEquiv Q Y).symm f = evaluate f := by
  rw [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence (evaluate evaluate_comp comp_evaluate)

variable {C : Type*} [Category* C] [MonoidalCategory C]

section Symmetric

variable [SymmetricCategory C]

/-- Products with an exact pairing, in two steps. -/
theorem mulPairing_eq_evaluate {A A' W W' : C} [ExactPairing W' W] (p : A ⊗ A' ⟶ 𝟙_ C) :
    mulPairing p (ε_ W' W) = (α_ A W (A' ⊗ W')).hom ≫ A ◁ evaluate (β_ A' W').hom ≫ p := by
  have h : W ◁ (β_ A' W').hom ≫ (α_ W W' A').inv ≫ (ε_ W' W) ▷ A' ≫ (λ_ A').hom =
      (α_ W A' W').inv ≫ (β_ W A').hom ▷ W' ≫ (α_ A' W W').hom ≫ A' ◁ (ε_ W' W) ≫
        (ρ_ A').hom := by
    rw [← braiding_rightUnitor, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_tensor_left_hom]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [evaluate, h, mulPairing, tensorμ, tensorHom_def']
  monoidal

/-- **Pairings of products** in two steps. -/
theorem whiskerRight_comp_evaluation {A A' L L' W W' V V' : C} [ExactPairing W' W]
    [ExactPairing V' V] {p : A ⊗ A' ⟶ 𝟙_ C} {q : L ⊗ L' ⟶ 𝟙_ C} {m : A ⊗ W ⟶ V}
    {m' : A' ⊗ W' ⟶ V'} [IsIso m'] (hm : (m ⊗ₘ m') ≫ ε_ V' V = mulPairing p (ε_ W' W))
    {e : L ⟶ A} {e' : A' ⟶ L'} (he : AreMates q p e e') :
    (e ▷ W ≫ m) ▷ V' ≫ ε_ V' V = (α_ _ _ _).hom ≫
      L ◁ evaluate (inv ((β_ W' A').hom ≫ m') ≫ W' ◁ e') ≫ q := by
  have h₁ : W ◁ m' ≫ evaluate (inv ((β_ W' A').hom ≫ m')) = evaluate (β_ A' W').hom := by
    rw [← comp_evaluate]
    simp [SymmetricCategory.braiding_swap_eq_inv_braiding]
  have h₂ : (e ▷ W ≫ m) ▷ (A' ⊗ W') ≫ V ◁ m' = e ▷ W ▷ (A' ⊗ W') ≫ (m ⊗ₘ m') := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← cancel_epi ((L ⊗ W) ◁ m'), evaluate_comp, ← Category.assoc ((L ⊗ W) ◁ m'),
    ← Category.assoc ((L ⊗ W) ◁ m'), associator_naturality_right, whisker_exchange, h₂,
    Category.assoc, hm, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h₁,
    mulPairing_eq_evaluate, associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← he, whisker_exchange_assoc]

end Symmetric

variable [BraidedCategory C] {𝒱 𝒮 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒮]
  [MonoidalCategory 𝒮] [BraidedCategory 𝒮]

/-- Pairings of products with two dual values. -/
theorem DualPairing.mul_mulPairing {V : 𝒱 ⥤ C} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ C} [V'.Monoidal]
    (h : DualPairing V V') (L U : 𝒱) {T T' : C} (r : T ⊗ T' ⟶ 𝟙_ C) :
    ((α_ _ _ _).inv ≫ μ V L U ▷ T ⊗ₘ (α_ _ _ _).inv ≫ μ V' (op L) (op U) ▷ T') ≫
        mulPairing (h.exact (L ⊗ U)).evaluation' r =
      mulPairing (h.exact L).evaluation' (mulPairing (h.exact U).evaluation' r) := by
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_mulPairing (h.μ_evaluation L U) (by rw [id_tensorHom_id, Category.id_comp]),
    ← associator_mulPairing, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp]

/-- Pairings of products with two dual values, over a braided functor. -/
theorem DualPairing.map_mulPairing {V : 𝒱 ⥤ 𝒮} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal]
    (h : DualPairing V V') (F : 𝒮 ⥤ C) [F.Braided] (L U : 𝒱) {T T' : C} (r : T ⊗ T' ⟶ 𝟙_ C) :
    ((α_ _ _ _).inv ≫ μ (V ⋙ F) L U ▷ T ⊗ₘ (α_ _ _ _).inv ≫ μ (V' ⋙ F) (op L) (op U) ▷ T') ≫
        mulPairing (mapPairing F (h.exact (L ⊗ U)).evaluation') r =
      mulPairing (mapPairing F (h.exact L).evaluation')
        (mulPairing (mapPairing F (h.exact U).evaluation') r) :=
  (h.comp F).mul_mulPairing L U r

end SatakeTheory.MainEquivalence

end
