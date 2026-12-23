import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorDeterminant

/-!
# Composites of determinants of spinors

The determinant of a product of spinors is the composite of their determinants.

## Main results

* `SatakeTheory.IsSpinorDet.isComposite`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open CliffordAlgebra QuadraticMap exteriorPower LanglandsStatement LanglandsStatement.RankedDet
  LanglandsSpectral LanglandsTheory.RunMul

namespace SatakeTheory

section Unique

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}

/-- The action and the norm of a spinor are determined by it. -/
theorem IsSpinor.unique [Invertible (2 : R)] {ρ ρ' : V ≃ₗ[R] V} {ν ν' ε ε' : Rˣ}
    {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c) (h' : IsSpinor Q ρ' ν' ε' c) :
    ρ = ρ' ∧ ν = ν' := by
  have key {a b : Rˣ} {c : (CliffordAlgebra Q)ˣ}
      (h : a • (c : CliffordAlgebra Q) = b • (c : CliffordAlgebra Q)) : a = b := by
    refine Units.ext (algebraMap_injective_of_invertible_two Q ((Units.mul_left_inj c).1 ?_))
    rwa [← Algebra.smul_def, ← Algebra.smul_def]
  obtain rfl : ε = ε' := key (h.involute_eq.symm.trans h'.involute_eq)
  refine ⟨LinearEquiv.ext fun v => ι_injective_of_invertible_two Q ((Units.mul_left_inj c).1 ?_),
    key (h.reverse_eq.symm.trans h'.reverse_eq)⟩
  rw [h.ι_mul, h'.ι_mul]

end Unique

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ N₂ V : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup N₂] [Module A N₂] [Module R N₂]
  [IsScalarTower R A N₂] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V} {j₀ : N₀ →ₗ[R] V}
  {j₁ : N₁ →ₗ[R] V} {j₂ : N₂ →ₗ[R] V} {J : Ideal A} {Γ₀₁ : Submodule A (N₀ × N₁)}
  {Γ₁₂ : Submodule A (N₁ × N₂)} {Γ₀₂ : Submodule A (N₀ × N₂)}

/-- At stages with the same sublattices, determinants of maps compose. -/
theorem IsDetOf.relates {r₁ : N₀ →ₗ[R] N₁} {r₂ : N₁ →ₗ[R] N₂} {r₃ : N₀ →ₗ[R] N₂}
    (hr : ∀ x, r₃ x = r₂ (r₁ x)) {ν₁ ν₂ : R} {ω₁ : Family R J Γ₀₁} {ω₂ : Family R J Γ₁₂}
    {ω₃ : Family R J Γ₀₂} (h₁ : IsDetOf r₁ ν₁ ω₁) (h₂ : IsDetOf r₂ ν₂ ω₂)
    (h₃ : IsDetOf r₃ (ν₂ * ν₁) ω₃) {k : ℕ} {T₀₁ : Submodule A (N₀ × N₁)}
    {T₁₂ : Submodule A (N₁ × N₂)} {T₀₂ : Submodule A (N₀ × N₂)} (hT₀₁ : IsStage R J Γ₀₁ T₀₁ k)
    (hT₁₂ : IsStage R J Γ₁₂ T₁₂ k) (hT₀₂ : IsStage R J Γ₀₂ T₀₂ k) (f₁ : FixesStage r₁ T₀₁)
    (f₂ : FixesStage r₂ T₁₂) (f₃ : FixesStage r₃ T₀₂)
    (e₁ : T₀₁.map (LinearMap.snd A N₀ N₁) = T₁₂.map (LinearMap.fst A N₁ N₂))
    (e₂ : T₁₂.map (LinearMap.snd A N₁ N₂) = T₀₂.map (LinearMap.snd A N₀ N₂)) {x y z}
    (hxy : Relates ω₁ ⟨(T₀₁, k), hT₀₁⟩ x y) (hyz : Relates ω₂ ⟨(T₁₂, k), hT₁₂⟩ y z) :
    Relates ω₃ ⟨(T₀₂, k), hT₀₂⟩ x z := by
  obtain ⟨i₁, hi₁⟩ := exists_quotientCast (R := R) e₁ k
  obtain ⟨i₂, hi₂⟩ := exists_quotientCast (R := R) e₂ k
  have h₁ := h₁ ⟨(T₀₁, k), hT₀₁⟩ f₁ x
  have h₂ := h₂ ⟨(T₁₂, k), hT₁₂⟩ f₂ (ν₁ • exteriorPower.map k r₁ x)
  have h₃ := h₃ ⟨(T₀₂, k), hT₀₂⟩ f₃ x
  unfold Relates at hxy hyz h₁ h₂ h₃ ⊢
  have hy := congrArg i₁ (h₁.symm.trans hxy)
  rw [hi₁, hi₁] at hy
  rw [hy, hyz] at h₂
  have hz := congrArg i₂ h₂
  rw [hi₂, hi₂] at hz
  have e : (ν₂ * ν₁) • exteriorPower.map k r₃ x =
      ν₂ • exteriorPower.map k r₂ (ν₁ • exteriorPower.map k r₁ x) := by
    rw [map_smul, map_map_apply, smul_smul, show r₂ ∘ₗ r₁ = r₃ from LinearMap.ext fun v => (hr v).symm]
  exact h₃.trans ((congrArg _ e).trans hz.symm)

/-- Stages of three lattices with the same sublattices that the maps of spinors fix. -/
theorem IsPolarised.exists_fixed_stages [Invertible (2 : R)] (H : IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂)
    (H₀₁ : IsPolarised Q j₀ j₁ J Γ₀₁) (H₁₂ : IsPolarised Q j₁ j₂ J Γ₁₂)
    (H₀₂ : IsPolarised Q j₀ j₂ J Γ₀₂) {ρ₁ ρ₂ ρ₃ : V ≃ₗ[R] V} {ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : Rˣ}
    {c₁ c₂ c₃ : (CliffordAlgebra Q)ˣ} (s₁ : IsSpinor Q ρ₁ ν₁ ε₁ c₁) (s₂ : IsSpinor Q ρ₂ ν₂ ε₂ c₂)
    (s₃ : IsSpinor Q ρ₃ ν₃ ε₃ c₃) {r₁ : N₀ →ₗ[R] N₁} {r₂ : N₁ →ₗ[R] N₂} {r₃ : N₀ →ₗ[R] N₂}
    (hr₁ : ∀ x, j₁ (r₁ x) = ρ₁ (j₀ x)) (hr₂ : ∀ x, j₂ (r₂ x) = ρ₂ (j₁ x))
    (hr₃ : ∀ x, j₂ (r₃ x) = ρ₃ (j₀ x)) :
    ∃ (k : ℕ) (T₀₁ : Submodule A (N₀ × N₁)) (T₁₂ : Submodule A (N₁ × N₂))
      (T₀₂ : Submodule A (N₀ × N₂)),
      (IsStage R J Γ₀₁ T₀₁ k ∧ IsStage R J Γ₁₂ T₁₂ k ∧ IsStage R J Γ₀₂ T₀₂ k) ∧
      (FixesStage r₁ T₀₁ ∧ FixesStage r₂ T₁₂ ∧ FixesStage r₃ T₀₂) ∧
      T₀₁.map (LinearMap.fst A N₀ N₁) = T₀₂.map (LinearMap.fst A N₀ N₂) ∧
      T₀₁.map (LinearMap.snd A N₀ N₁) = T₁₂.map (LinearMap.fst A N₁ N₂) ∧
      T₁₂.map (LinearMap.snd A N₁ N₂) = T₀₂.map (LinearMap.snd A N₀ N₂) := by
  obtain ⟨u₁⟩ := H₀₁.nonempty
  obtain ⟨u₂⟩ := H₁₂.nonempty
  obtain ⟨u₃⟩ := H₀₂.nonempty
  obtain ⟨t₁, -, f₁⟩ := H₀₁.exists_fixesStage s₁ hr₁ u₁
  obtain ⟨t₂, -, f₂⟩ := H₁₂.exists_fixesStage s₂ hr₂ u₂
  obtain ⟨t₃, -, f₃⟩ := H₀₂.exists_fixesStage s₃ hr₃ u₃
  obtain ⟨k, T₀₁, T₁₂, T₀₂, hk, ⟨l₁, l₂, l₃⟩, e⟩ := H.exists_matched_stages t₁ t₂ t₃
  exact ⟨k, T₀₁, T₁₂, T₀₂, hk, ⟨f₁.mono l₁, f₂.mono l₂, f₃.mono l₃⟩, e⟩

/-- **The determinant of a product of spinors is the composite of their determinants.** -/
theorem IsSpinorDet.isComposite [Invertible (2 : R)] (H : IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂)
    (H₀₁ : IsPolarised Q j₀ j₁ J Γ₀₁) (H₁₂ : IsPolarised Q j₁ j₂ J Γ₁₂)
    (H₀₂ : IsPolarised Q j₀ j₂ J Γ₀₂) {c₁ c₂ : (CliffordAlgebra Q)ˣ}
    {ω₁ : rankedDetLine R J Γ₀₁} {ω₂ : rankedDetLine R J Γ₁₂} {ω₃ : rankedDetLine R J Γ₀₂}
    (h₁ : IsSpinorDet Q j₀ j₁ c₁ ω₁.1) (h₂ : IsSpinorDet Q j₁ j₂ c₂ ω₂.1)
    (h₃ : IsSpinorDet Q j₀ j₂ (c₂ * c₁) ω₃.1) : IsComposite ω₁.1 ω₂.1 ω₃.1 := by
  cases subsingleton_or_nontrivial R
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (Module.subsingleton R _).elim _ _
  obtain ⟨ρ₁, ν₁, ε₁, r₁, s₁, hρ₁, hr₁, h₁⟩ := h₁
  obtain ⟨ρ₂, ν₂, ε₂, r₂, s₂, hρ₂, hr₂, h₂⟩ := h₂
  obtain ⟨ρ₃, ν₃, ε₃, r₃, s₃, hρ₃, hr₃, h₃⟩ := h₃
  obtain ⟨rfl, rfl⟩ := (s₂.mul s₁).unique s₃
  have hr (x : N₀) : r₃ x = r₂ (r₁ x) := H₁₂.injective₁ (by rw [hr₃, hr₂, hr₁]; rfl)
  exact (IsPolarised.exists_fixed_stages H H₀₁ H₁₂ H₀₂ s₁ s₂ (s₂.mul s₁) hr₁ hr₂ hr₃).elim
    fun k h => h.elim fun T₀₁ h => h.elim fun T₁₂ h => h.elim fun T₀₂ h =>
      (H.isComposite_iff_relates h.1.1 h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2 _ _ _).2
        fun x y z hxy hyz => h₁.relates hr h₂ h₃ h.1.1 h.1.2.1 h.1.2.2 h.2.1.1 h.2.1.2.1 h.2.1.2.2
          h.2.2.2.1 h.2.2.2.2 hxy hyz

end SatakeTheory
