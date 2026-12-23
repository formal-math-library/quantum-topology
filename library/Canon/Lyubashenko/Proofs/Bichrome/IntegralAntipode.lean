/-
The antipode of the coend of a unimodular category fixes a two-sided integral.
-/
import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.BraidedHopfIntegral
import Canon.Lemmas.TensorCat.UnimodularCointegral
import Canon.Lyubashenko.Proofs.MappingClass.LegAlgebra

/-!
# The antipode fixes a two-sided integral of the coend

For a two-sided integral `Λ` and a cointegral `ν` of the coend `F`, Sweedler's identity reads
`Λ₁ ν(x Λ₂) = ν(Λ) S(x)`. At `x = Λ` it gives `ν(Λ) S(Λ) = ν(Λ) Λ`, and the scalar `ν(Λ)` is
not zero as otherwise `Λ ν(z) = Λ₁ ν(z S(Λ₂) Λ₃)` would vanish. In a unimodular braided finite
tensor category a cointegral exists, so no hypothesis on the pairing is needed.

## Main results

* `Lyubashenko.Bichrome.sweedler_identity`: Sweedler's identity in a braided category.
* `Lyubashenko.Bichrome.integral_comp_antipode`: `γ ∘ Λ = Λ`.
-/

universe w v u

namespace Lyubashenko.Bichrome

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat

section Sweedler

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {H : C}
  {m : H ⊗ H ⟶ H} {e : 𝟙_ C ⟶ H} {Δ : H ⟶ H ⊗ H} {ε : H ⟶ 𝟙_ C} {S : H ⟶ H}
  {Λ : 𝟙_ C ⟶ H} {ν : H ⟶ 𝟙_ C}

/-- `Λ₁ ν(x Λ₂) = ν(Λ) S(x)`: Sweedler's identity of a left integral and a right cointegral. -/
theorem sweedler_identity (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit : Δ ≫ ε ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (hmul : m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ m = ε ≫ Λ) (hν : Δ ≫ H ◁ ν ≫ (ρ_ H).hom = ν ≫ e) :
    (ρ_ H).inv ≫ H ◁ (Λ ≫ Δ) ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        H ◁ (m ≫ ν) ≫ (ρ_ H).hom =
      S ≫ (ρ_ H).inv ≫ H ◁ (Λ ≫ ν) ≫ (ρ_ H).hom := by
  obtain ⟨W, hW⟩ : ∃ W : 𝟙_ C ⟶ H ⊗ H, W = Λ ≫ Δ := ⟨_, rfl⟩
  have h3 := comul_integral_translate hassoc hone hcoassoc hcounit hcounit' hS hmul hΛ
  rw [← hW] at h3 ⊢
  have hWν : W ≫ H ◁ ν ≫ (ρ_ H).hom = (Λ ≫ ν) ≫ e := by
    rw [hW, Category.assoc, hν, Category.assoc]
  calc _ = ((ρ_ H).inv ≫ H ◁ W ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        H ◁ m) ≫ H ◁ ν ≫ (ρ_ H).hom := by simp
    _ = (ρ_ H).inv ≫ S ▷ 𝟙_ C ≫ H ◁ (W ≫ H ◁ ν ≫ (ρ_ H).hom) ≫ m := by
        rw [h3, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc m ν]
        monoidal
    _ = _ := by rw [hWν, MonoidalCategory.whiskerLeft_comp_assoc, hone']; simp

/-- The left side of Sweedler's identity at `x = Λ`. -/
theorem integral_comp_sweedler (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hΛ' : (λ_ H).inv ≫ Λ ▷ H ≫ m = ε ≫ Λ) :
    Λ ≫ (ρ_ H).inv ≫ H ◁ (Λ ≫ Δ) ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        H ◁ (m ≫ ν) ≫ (ρ_ H).hom =
      Λ ≫ (ρ_ H).inv ≫ H ◁ (Λ ≫ ν) ≫ (ρ_ H).hom := by
  calc _ = (Λ ≫ Δ) ≫ (λ_ _).inv ≫ (α_ _ _ _).inv ≫ ((Λ ▷ H) ≫ (β_ H H).hom) ▷ H ≫
        (α_ H H H).hom ≫ H ◁ (m ≫ ν) ≫ (ρ_ H).hom := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, comp_whiskerRight_assoc]
        monoidal
    _ = Λ ≫ Δ ≫ H ◁ ((λ_ H).inv ≫ Λ ▷ H ≫ m) ≫ H ◁ ν ≫ (ρ_ H).hom := by
        rw [braiding_naturality_left, braiding_tensorUnit_left]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        monoidal
    _ = Λ ≫ (Δ ≫ H ◁ ε ≫ (ρ_ H).hom) ≫ (ρ_ H).inv ≫ H ◁ (Λ ≫ ν) ≫ (ρ_ H).hom := by
        rw [hΛ']; simp
    _ = _ := by rw [hcounit', Category.id_comp]

/-- Turning the crossing in Sweedler's identity. -/
theorem sweedler_eq_pairing (W : 𝟙_ C ⟶ H ⊗ H) :
    (ρ_ H).inv ≫ H ◁ W ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        H ◁ (m ≫ ν) ≫ (ρ_ H).hom =
      (λ_ H).inv ≫ W ▷ H ≫ (α_ H H H).hom ≫ H ◁ ((β_ H H).inv ≫ m ≫ ν) ≫ (ρ_ H).hom := by
  have h := braiding_naturality_right H W
  rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h
  calc _ = ((ρ_ H).inv ≫ H ◁ W ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        H ◁ (β_ H H).hom ≫ (α_ H H H).inv) ≫ (α_ H H H).hom ≫
        H ◁ ((β_ H H).inv ≫ m ≫ ν) ≫ (ρ_ H).hom := by simp
    _ = _ := by rw [h]; simp

/-- If the left side of Sweedler's identity vanishes then `Λ ν(z) = 0`. -/
theorem cointegral_comp_integral_eq_zero [HasRightDual H] [Preadditive C] [MonoidalPreadditive C]
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H) (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (h0 : (λ_ H).inv ≫ (Λ ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ ((β_ H H).inv ≫ m ≫ ν) ≫
      (ρ_ H).hom = 0) :
    ν ≫ Λ = 0 := by
  have hz : (λ_ H).inv ≫ (Λ ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ ((β_ H H).inv ≫ m ≫ ν) = 0 := by
    rw [← cancel_mono (ρ_ H).hom, zero_comp]
    simpa using h0
  have h := whiskerLeft_eq_zero_of_translate hassoc hone' hcoassoc hcounit' hS hz
  calc ν ≫ Λ = (λ_ H).inv ≫ (Λ ▷ H ≫ H ◁ ν) ≫ (ρ_ H).hom := by
        rw [← whisker_exchange]; simp [← unitors_equal]
    _ = 0 := by rw [h]; simp

end Sweedler

section Antipode

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [RigidCategory C] [BraidedCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F} {γ : F ⟶ F}

include k in
/-- In a unimodular braided finite tensor category the antipode of the coend fixes a two-sided
integral. -/
theorem integral_comp_antipode [IsAlgClosed k] [Simple (𝟙_ C)]
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X)
    (hΛ : IsTwoSidedIntegral m ε Λ) (hγ : IsDualCoendAntipode (𝟭 C) F i γ) : Λ ≫ γ = Λ := by
  by_cases hΛ0 : Λ = 0
  · rw [hΛ0, zero_comp]
  obtain ⟨Δ, hΔ⟩ := hF.exists_coendComul
  obtain ⟨ν, hν0, -, hν⟩ :=
    exists_cointegral_of_isDistinguishedInvertible_unit k hu hF (Δ := Δ) hΔ
  have hS : Δ ≫ γ ▷ F ≫ m = ε ≫ coendUnit (𝟭 C) i := by
    refine hF.hom_ext fun X => ?_
    change i X ≫ _ = i X ≫ _
    have h := (hγ.isCoendAntipode hm X).1
    rw [reassoc_of% hΔ X, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      reassoc_of% he X]
    simpa using h
  have hi := hF.isLegFamily
  have hassoc := hi.mul_assoc hm.isLegMul
  have hone := hi.mul_coendUnit hm.isLegMul
  have hcoassoc := hi.comul_coassoc hΔ
  have hcounit := hi.comul_counit_right hΔ he
  have hA := sweedler_identity hassoc (hi.coendUnit_mul hm.isLegMul) hone hcoassoc
    (hi.comul_counit_left hΔ he) hcounit hS (hi.mul_comul hm.isLegMul hΔ) hΛ.2 hν
  have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (Λ ≫ ν)
  have hsc : (ρ_ F).inv ≫ F ◁ (Λ ≫ ν) ≫ (ρ_ F).hom = c • 𝟙 F := by
    rw [← hc, MonoidalLinear.whiskerLeft_smul]; simp
  rw [hsc, Linear.comp_smul, Category.comp_id] at hA
  by_cases hc0 : c = 0
  · refine absurd ?_ hν0
    have h := cointegral_comp_integral_eq_zero (S := γ) (Λ := Λ) (ν := ν) hassoc hone hcoassoc
      hcounit hS (by rw [← sweedler_eq_pairing, hA, hc0, zero_smul])
    have : Mono Λ := mono_of_nonzero_from_simple hΛ0
    exact zero_of_comp_mono Λ h
  · have h := congrArg (Λ ≫ ·) hA
    simp only [integral_comp_sweedler hcounit hΛ.1, hsc,
      Linear.comp_smul, Category.comp_id] at h
    exact ((smul_right_inj hc0).1 h).symm

end Antipode

end Lyubashenko.Bichrome
