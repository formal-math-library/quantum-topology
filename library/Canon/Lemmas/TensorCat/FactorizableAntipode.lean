/-
The integral of a factorizable ribbon category: uniqueness and invariance under the antipode.
-/
import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.FactorizableIntegral
import Canon.Lemmas.TensorCat.TwistIntegral

/-!
# The integral of a factorizable ribbon category

For a ribbon finite tensor category over an algebraically closed field whose coend has a
non-degenerate pairing, the integral `Λ` of the coend is unique up to a scalar, absorbs the leg
of every object, and is fixed by the antipode.

* `TensorCat.exists_eq_smul_integral_of_isNondegeneratePairing`: uniqueness.
* `TensorCat.integral_comp_antipode_of_isNondegeneratePairing`: `γ ∘ Λ = Λ`.
* `TensorCat.IsTwoSidedIntegral.leg_comp`: `m ∘ (i_A ⊗ Λ) = ev_A Λ`.
-/

universe v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

/-- A two-sided integral absorbs the leg of an object. -/
theorem IsTwoSidedIntegral.leg_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F}
    {e : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F} (hΛ : IsTwoSidedIntegral m e Λ)
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (A : C) :
    (ρ_ _).inv ≫ (i A ⊗ₘ Λ) ≫ m = ε_ (ᘁA : C) A ≫ Λ := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, hΛ.2,
    reassoc_of% he A]

variable (k : Type v) [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsTensor k C]
  [IsFiniteAbelian k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}

include k in
/-- The coend of a ribbon finite tensor category with non-degenerate pairing has one integral up
to a scalar. -/
theorem exists_eq_smul_integral_of_isNondegeneratePairing (hθ : IsRibbon θ)
    (hF : IsDualCoend (𝟭 C) F i) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {Λ Λ' : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ' : (ρ_ F).inv ≫ F ◁ Λ' ≫ m = e ≫ Λ') :
    ∃ c : k, Λ' = c • Λ := by
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  exact hF.exists_eq_smul_integral k
    (isDistinguishedInvertible_unit_of_isNondegeneratePairing k hθ hF hω hnd) hΔ hω
    (hasTrivialMugerCenter_of_injective_pairing (k := k) hF hω
      (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1) hnd hm he hΛ0 hΛ hΛ'

include k in
/-- The antipode fixes the integral of a ribbon finite tensor category with non-degenerate
pairing. -/
theorem integral_comp_antipode_of_isNondegeneratePairing (hθ : IsRibbon θ)
    (hF : IsDualCoend (𝟭 C) F i) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) : Λ ≫ γ = Λ := by
  by_cases hΛ0 : Λ = 0
  · rw [hΛ0, zero_comp]
  obtain ⟨N, hN, -⟩ := hF.exists_twistAuto θ
  have hg : ∀ X : C, i X ≫ N.hom ≫ e = θ.hom.app X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X := fun X => by
    refine (reassoc_of% hN X) e |>.trans ?_
    exact congrArg (θ.hom.app X ▷ (ᘁX : C) ≫ ·) (he X)
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  exact hγ.integral_comp k
    (isDistinguishedInvertible_unit_of_isNondegeneratePairing k hθ hF hω hnd) hΔ hω
    (hasTrivialMugerCenter_of_injective_pairing (k := k) hF hω
      (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1) hnd
    (hF.pairing_cointegral hΔ hω hnd hm he hΛ) (hγ.comp_twist hθ hg)
    (hF.integral_comp_twist_ne_zero hθ hω hnd hγ hm he hΛ hΛ0 hg)

end TensorCat
