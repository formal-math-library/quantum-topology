/-
The cointegral of a Hopf algebra in a braided category is determined by an integral.
-/
import Canon.Lemmas.TensorCat.BraidedHopfIntegral
import Canon.TensorCat.CoendHopfPairing.HopfCoend
import Canon.TensorCat.ThreeModular
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Cointegrals are determined by an integral

Let `H` be a Hopf algebra in a braided category with a two-sided integral `Λ`, and let `l` and `l'`
be cointegrals with `l(Λ) = 1 = l'(Λ)`.  Applying `l' ⊗ l` to `Λ₁ ⊗ x Λ₂ = S(x) Λ₁ ⊗ Λ₂` gives
`l(x) = l'(S(x))`.  This holds for `l'` in place of `l` too, so the two cointegrals agree.

## Main results

* `TensorCat.IsTwoSidedCointegral.antipode_comp`: `l' ∘ S = l`.
* `TensorCat.IsTwoSidedCointegral.eq_of_integral`: `l = l'`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {H : C} [HopfObj H]
  {Λ : 𝟙_ C ⟶ H} {l l' : H ⟶ 𝟙_ C}

/-- Two cointegrals with value one on an integral differ by the antipode. -/
theorem IsTwoSidedCointegral.antipode_comp (hl : IsTwoSidedCointegral Δ[H] η[H] l)
    (hl' : IsTwoSidedCointegral Δ[H] η[H] l') (hΛ : IsTwoSidedIntegral μ[H] ε[H] Λ)
    (h : Λ ≫ l = 𝟙 (𝟙_ C)) (h' : Λ ≫ l' = 𝟙 (𝟙_ C)) : HopfObj.antipode (X := H) ≫ l' = l := by
  obtain ⟨W, hW⟩ : ∃ W : 𝟙_ C ⟶ H ⊗ H, W = Λ ≫ Δ[H] := ⟨_, rfl⟩
  have h₁ : W ≫ l' ▷ H ≫ (λ_ H).hom = η[H] := by rw [hW, Category.assoc, hl'.1, reassoc_of% h']
  have h₂ : W ≫ H ◁ l ≫ (ρ_ H).hom = η[H] := by rw [hW, Category.assoc, hl.2, reassoc_of% h]
  have key := comul_integral_translate (MonObj.mul_assoc H) (MonObj.one_mul H) (by simp) (by simp)
    (by simp) (HopfObj.antipode_left H) (BimonObj.mul_comul H) hΛ.2
  rw [← hW] at key
  calc HopfObj.antipode (X := H) ≫ l'
      = HopfObj.antipode (X := H) ≫ (ρ_ H).inv ≫ H ◁ (W ≫ H ◁ l ≫ (ρ_ H).hom) ≫ μ[H] ≫ l' := by
        rw [h₂, reassoc_of% (MonObj.mul_one H), Iso.inv_hom_id_assoc]
    _ = 𝟙 _ ⊗≫ (HopfObj.antipode (X := H) ▷ 𝟙_ C ≫ H ◁ W) ⊗≫
          ((H ⊗ H) ◁ l ≫ (μ[H] ≫ l') ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
    _ = ((ρ_ H).inv ≫ (HopfObj.antipode (X := H) ⊗ₘ W) ≫ (α_ H H H).inv ≫ μ[H] ▷ H) ≫
          l' ▷ H ≫ 𝟙_ C ◁ l ≫ (λ_ (𝟙_ C)).hom := by
        rw [whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ H ◁ W ⊗≫ ((β_ H H).hom ≫ l' ▷ H) ▷ H ⊗≫ μ[H] ≫ l := by
        rw [← key]
        calc _ = 𝟙 _ ⊗≫ H ◁ W ⊗≫ (β_ H H).hom ▷ H ⊗≫ (H ◁ μ[H] ≫ l' ▷ H) ⊗≫ l := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ H ◁ (W ≫ l' ▷ H ≫ (λ_ H).hom) ⊗≫ μ[H] ≫ l := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = (ρ_ H).inv ≫ (H ◁ η[H] ≫ μ[H]) ≫ l := by rw [h₁]; monoidal
    _ = l := by rw [MonObj.mul_one, Iso.inv_hom_id_assoc]

/-- **Two cointegrals with value one on an integral agree.** -/
theorem IsTwoSidedCointegral.eq_of_integral (hl : IsTwoSidedCointegral Δ[H] η[H] l)
    (hl' : IsTwoSidedCointegral Δ[H] η[H] l') (hΛ : IsTwoSidedIntegral μ[H] ε[H] Λ)
    (h : Λ ≫ l = 𝟙 (𝟙_ C)) (h' : Λ ≫ l' = 𝟙 (𝟙_ C)) : l = l' :=
  (hl.antipode_comp hl' hΛ h h').symm.trans (hl'.antipode_comp hl' hΛ h' h')

end TensorCat
