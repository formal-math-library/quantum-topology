import Canon.DGGPR.StateSpace.Proofs.HopfAlgebra
import Canon.Lyubashenko.Proofs.Bichrome.IntegralAntipode

/-!
# The antipode fixes a two-sided integral with an invertible value

Let `Λ` be a two-sided integral of a Hopf monoid in a braided category. The identity
`Λ₁ ⊗ x Λ₂ = S(x) Λ₁ ⊗ Λ₂` at `x = Λ` reads `Λ ⊗ Λ = S(Λ) ⊗ Λ`, because `S(Λ)` is again an
integral. A form with an invertible value at `Λ` therefore gives `S(Λ) = Λ`.

## Main results

* `TensorCat.antipode_integral_mul`: `S(Λ) x = ε(x) S(Λ)`.
* `TensorCat.integral_comp_antipode`: `S(Λ) = Λ`.
* `TensorCat.IsDualCoendAntipode.integral_comp_of_isIso`: the same for the coend `∫ X ⊗ X∨`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj HopfObj Lyubashenko.Bichrome

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Hopf

variable {H : C} [HopfObj H] {Λ : 𝟙_ C ⟶ H}

/-- The antipode of a left integral element is a right one: `S(Λ) x = ε(x) S(Λ)`. -/
theorem antipode_integral_mul (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ μ[H] = ε[H] ≫ Λ) :
    (λ_ H).inv ≫ (Λ ≫ 𝒮[H]) ▷ H ≫ μ[H] = ε[H] ≫ Λ ≫ 𝒮[H] := by
  have h : ε[H] ≫ Λ ≫ 𝒮[H] = 𝒮[H] ≫ (λ_ H).inv ≫ (Λ ≫ 𝒮[H]) ▷ H ≫ μ[H] := by
    rw [← reassoc_of% hΛ, mul_antipode, whiskerLeft_comp_tensorHom_assoc,
      braiding_naturality_assoc, braiding_tensorUnit_right, leftUnitor_inv_naturality_assoc,
      MonoidalCategory.tensorHom_def']
    simp
  calc _ = Δ[H] ≫ (ε[H] ≫ Λ ≫ 𝒮[H]) ▷ H ≫ μ[H] := by simp
    _ = Δ[H] ≫ (𝒮[H] ≫ (λ_ H).inv ≫ (Λ ≫ 𝒮[H]) ▷ H ≫ μ[H]) ▷ H ≫ μ[H] := by rw [← h]
    _ = (λ_ H).inv ≫ 𝟙_ C ◁ (Δ[H] ≫ 𝒮[H] ▷ H) ≫ (Λ ≫ 𝒮[H]) ▷ (H ⊗ H) ≫ H ◁ μ[H] ≫ μ[H] := by
      simp only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc]
      monoidal
    _ = (λ_ H).inv ≫ 𝟙_ C ◁ (ε[H] ≫ η[H]) ≫ (Λ ≫ 𝒮[H]) ▷ H ≫ μ[H] := by
      rw [← antipode_left, ← whisker_exchange_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, MonObj.mul_one,
        rightUnitor_naturality, ← unitors_equal]
      simp

/-- **The antipode fixes a two-sided integral** on which some form is invertible. -/
theorem integral_comp_antipode (hΛ : IsTwoSidedIntegral μ[H] ε[H] Λ) (φ : H ⟶ 𝟙_ C)
    [IsIso (Λ ≫ φ)] : Λ ≫ 𝒮[H] = Λ := by
  have h₁ : Δ[H] ≫ ε[H] ▷ H ≫ (λ_ H).hom = 𝟙 H := by simp
  have h₂ : Δ[H] ≫ H ◁ ε[H] ≫ (ρ_ H).hom = 𝟙 H := by simp
  have h := comul_integral_translate (MonObj.mul_assoc H) (MonObj.one_mul H)
    (ComonObj.comul_assoc H).symm h₁ h₂ (antipode_left H) (BimonObj.mul_comul H) hΛ.2
  have hl := integral_comp_sweedler (ν := φ) h₂ hΛ.1
  have hr : Λ ≫ (ρ_ H).inv ≫ (𝒮[H] ⊗ₘ (Λ ≫ Δ[H])) ≫ (α_ H H H).inv ≫ μ[H] ▷ H ≫ H ◁ φ ≫
      (ρ_ H).hom = (Λ ≫ 𝒮[H]) ≫ (ρ_ H).inv ≫ H ◁ (Λ ≫ φ) ≫ (ρ_ H).hom := by
    calc _ = (ρ_ (𝟙_ C)).inv ≫ ((Λ ≫ 𝒮[H]) ▷ 𝟙_ C ≫ H ◁ (Λ ≫ Δ[H])) ≫ (α_ H H H).inv ≫
            μ[H] ▷ H ≫ H ◁ φ ≫ (ρ_ H).hom := by
          rw [MonoidalCategory.tensorHom_def]
          simp
      _ = Λ ≫ Δ[H] ≫ ((λ_ H).inv ≫ (Λ ≫ 𝒮[H]) ▷ H ≫ μ[H]) ▷ H ≫ H ◁ φ ≫ (ρ_ H).hom := by
          rw [← whisker_exchange, ← unitors_inv_equal]
          monoidal
      _ = Λ ≫ (Δ[H] ≫ ε[H] ▷ H) ≫ (Λ ≫ 𝒮[H]) ▷ H ≫ H ◁ φ ≫ (ρ_ H).hom := by
          rw [antipode_integral_mul hΛ.2]
          simp
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ Λ ≫ (Λ ≫ 𝒮[H]) ▷ H) ≫ H ◁ φ ≫ (ρ_ H).hom := by
          rw [counit_comul]
          monoidal
      _ = _ := by
          rw [whisker_exchange, unitors_inv_equal]
          monoidal
  refine ((cancel_mono ((ρ_ H).inv ≫ H ◁ (Λ ≫ φ) ≫ (ρ_ H).hom)).1 ?_).symm
  rw [← hl, ← hr, MonoidalCategory.whiskerLeft_comp_assoc H μ[H], reassoc_of% h]

end Hopf

/-- The antipode of the coend fixes a two-sided integral on which some form is invertible. -/
theorem IsDualCoendAntipode.integral_comp_of_isIso [RigidCategory C] {F : C}
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {g : F ⟶ F} (hg : IsDualCoendAntipode (𝟭 C) F i g)
    {hF : IsDualCoend (𝟭 C) F i} {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {e : F ⟶ 𝟙_ C} (he : IsCoendCounit (𝟭 C) F i e) {Λ : 𝟙_ C ⟶ F}
    (hΛ : IsTwoSidedIntegral m e Λ) (φ : F ⟶ 𝟙_ C) [IsIso (Λ ≫ φ)] : Λ ≫ g = Λ := by
  obtain ⟨D, hD⟩ := hF.exists_coendComul
  obtain ⟨_, rfl, rfl, -, rfl⟩ := hg.exists_hopfObj hm he ⟨hF, fun X => by simpa using hD X⟩
  exact integral_comp_antipode hΛ φ

end TensorCat
