/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorUniqueness
import Canon.Lemmas.OblomkovRozansky.KernelColumns
import Canon.Lemmas.OblomkovRozansky.LocusOperator
import Canon.Lemmas.OblomkovRozansky.Resolution

/-!
# A stabilisation resolves the forms on its zero set

The operator `d` on the forms on an invariant subset, semilinear with zero columns, squares to the
potential when the potential vanishes there, and it is the only semilinear operator with zero
columns. A Koszul stabilisation of a regular presentation of `Z` with `G`-trivial generators of
degree `1` in `t` resolves these forms, the torus acting by the character of its degree zero
generator.

## Main results

* `MatrixFactorization.BorelSpace.eq_locusOperator_zero`.
* `MatrixFactorization.RelativeAugmentation.isAcyclicMap_augmentation`.
* `MatrixFactorization.IsInvariantPresentation.isRelativePresentation`.
* `OblomkovRozansky.IsKoszulStabilisation.exists_isResolvedBy`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

namespace BorelSpace

variable {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Semilinear operators with zero columns are `d`. -/
theorem eq_locusOperator_zero {D : Module.End ℂ (S.LocusForms Z W)}
    (hD : ∀ (ω : S.InvariantForms) x, D (ω • x) = S.invariantCe ω • x + ScalarForms.parity ω • D x)
    (h : locusColumn D = 0) : D = S.locusOperator Z 0 :=
  ext_locusColumn hD (locusOperator_smul 0) <| h.trans <| LinearMap.ext fun w =>
    funext fun T => funext fun z => by
      rw [locusColumn_apply, locusOperator_one_tmul]
      simp

/-- The operator `d` squares to a potential vanishing on the subset. -/
theorem isSemilinearFactor_locusOperator_zero (hF : F ∈ S.leftInvariants)
    (hZ : ∀ z ∈ Z, F z = 0) :
    IsSemilinearFactor ScalarForms.parity S.invariantCe
      (EquivariantFactorization.invariantPotential hF) (S.locusOperator Z (0 : W →ₗ[ℂ] _)) where
  map_smul := locusOperator_smul 0
  sq y := by
    have h := (isSemilinearFactor_locusOperator (S := S) (Z := Z) (W := W) (u := 0)
      (a := 0) fun v => by simp).sq y
    rw [map_zero, zero_smul] at h
    rw [h, smul_eq_zero_of_vanishes (fun T z hz => ?_)]
    by_cases hT : T = ∅
    · subst hT
      simp [EquivariantFactorization.invariantPotential, Forms.single_apply_self, hZ z hz]
    · simp [EquivariantFactorization.invariantPotential, Forms.single_apply_ne hT]

/-- It has the weight of `t`. -/
theorem intertwinesUpTo_locusOperator_zero (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W) :
    IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z ρ) (degreeCharacter n ℓ 1)
      (S.locusOperator Z 0) :=
  intertwinesUpTo_locusOperator fun s v => by simp

end BorelSpace

open MatrixFactorization.BorelSpace EquivariantFactorization

namespace RelativeAugmentation

variable {Z Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type} [Fintype ι] [LinearOrder ι]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {D : Module.End ℂ (S.LocusForms Z W)} {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W}
  {Φ : W ≃ₗ[ℂ] (Finset ι → V)} {row : ι → S.leftInvariants}

/-- The augmentation is an acyclic map. -/
theorem isAcyclicMap_augmentation (hF : F ∈ S.leftInvariants)
    (hM : IsRelativeKoszulModel (invariantPotential hF) D ρ Φ row)
    (hP : IsRelativePresentation S Z Z₂ row) :
    IsAcyclicMap F (S.locusAction Z ρ) (S.locusAction Z₂ (bottomAction hM)) D (bottomTotal hM hP)
      (augmentation Φ hP) :=
  ⟨isModuleHom_augmentation hM hP, fun Q hQ => isTotallyAcyclicFrom_augmentation hM hP
    (parity_invariantPotential hF) Q.iSup_weightVectors_generatorAction
    (intertwinesUpTo_freeTotal hQ) (isSemilinearFactor_freeTotal hQ hF)⟩

end RelativeAugmentation

/-- A presentation is one relative to the whole space. -/
theorem IsInvariantPresentation.isRelativePresentation {ι : Type} [Fintype ι] [LinearOrder ι]
    {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {row : ι → S.leftInvariants} {l : List ι}
    {r : S.ring →ₐ[ℂ] S.leftInvariants} (hP : IsInvariantPresentation S Z row l r) :
    IsRelativePresentation S ⊤ Z row where
  le := le_top
  vanishes := hP.vanishes
  exact _ c hc hzero hcyc :=
    let ⟨y, hy, hyc⟩ := KoszulAugmentation.exists_invariant_contraction hP c hc hzero
      fun hj z A' hA' => hcyc hj z trivial A' hA'
    ⟨y, hy, fun z _ A' hA' => hyc z A' hA'⟩

/-- The columns of a Koszul model are Koszul columns. -/
theorem EquivariantFactorization.IsKoszulModel.isKoszulColumns {X : MixedFactorization S F}
    {hX : X.LeftTrivial} {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {Φ : X.carrier ≃ₗ[ℂ] (Finset ι → V)} {row : ι → S.leftInvariants}
    (hM : X.IsKoszulModel hX Φ row) :
    IsKoszulColumns Φ (totalColumn X hX) fun a z => (row a : S.Point → ℂ) z := by
  have h : ∀ A A' v T z, componentAt Φ A' (totalColumn X hX (monomialAt Φ A v) T z) =
      tensorToForms (Root n ℓ) S.leftInvariants V
        (coeffAt _ Φ A' (freeTotal hX ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v))) T z :=
    fun A A' v T z => (tensorToForms_baseChange _ _ _ _).symm
  refine ⟨fun A A' hA v T z => ?_, fun A A' hA v T z => (h A A' v T z).trans (hM.lead A A' hA v T z)⟩
  rw [h, hM.low A A' hA v, map_zero]
  rfl

end MatrixFactorization

namespace OblomkovRozansky.IsKoszulStabilisation

open MatrixFactorization MatrixFactorization.EquivariantFactorization
  MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ} {row : ι → (configurationSpace n ℓ).leftInvariants}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {X : MixedFactorization (configurationSpace n ℓ) F}

/-- A stabilisation resolves the forms on the zero set of its equations. -/
theorem exists_isResolvedBy (hX : IsKoszulStabilisation
      (fun a => (row a : (configurationSpace n ℓ).Point → ℂ)) χ χ₀ p₀ X)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1)
    (hχG : ∀ a g, χ a (g, 1, 1) = 1)
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (configurationSpace n ℓ).Point}
    {l : List ι} {r : (configurationSpace n ℓ).ring →ₐ[ℂ] (configurationSpace n ℓ).leftInvariants}
    (hP : IsInvariantPresentation (configurationSpace n ℓ) Z row l r)
    (hF : F ∈ (configurationSpace n ℓ).leftInvariants) :
    ∃ ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ ℂ,
      (∀ s u v, ρ (s, u) v = (χ₀ ((1 : GL (Fin n) ℂ), s) : ℂ) * ((u : ℤ) : ℂ) ^ p₀ * v) ∧
      X.IsResolvedBy ((configurationSpace n ℓ).locusAction Z ρ)
        ((configurationSpace n ℓ).locusOperator Z 0) := by
  obtain ⟨hT, Φ, hM, hb, hD⟩ := hX.exists_isKoszulModel hχ hχ₀G hχG
  have hrel : IsRelativeKoszulModel (invariantPotential hF) (locusTotal hT hF ⊤)
      X.generatorAction Φ row :=
    .of_columns (isSemilinearFactor_locusTotal hT hF ⊤) (intertwinesUpTo_locusTotal hT hF ⊤)
      X.iSup_weightVectors_generatorAction hM.graded
      (hM.isKoszulColumns.comp Subtype.val fun w T z => locusColumn_locusTotal hT hF ⊤ w T z)
  have hP' := hP.isRelativePresentation
  have hbot : RelativeAugmentation.bottomTotal hrel hP' =
      (configurationSpace n ℓ).locusOperator Z 0 := by
    refine eq_locusOperator_zero
      (RelativeAugmentation.isSemilinearFactor_bottomTotal hrel hP').map_smul ?_
    rw [RelativeAugmentation.locusColumn_bottomTotal]
    refine LinearMap.ext fun v => funext fun T => funext fun z => ?_
    rw [bottomColumn_apply, locusColumn_locusTotal]
    refine (tensorToForms_baseChange (componentAt Φ ∅) _ T z.1).symm.trans ?_
    have h := congrArg (fun x => tensorToForms (Root n ℓ) (configurationSpace n ℓ).leftInvariants
      ℂ x T z.1) (hD v)
    rw [KoszulAugmentation.block_apply, LinearMap.baseChange_tmul] at h
    simpa using h
  refine ⟨RelativeAugmentation.bottomAction hrel, fun s u v => hb s u v, hbot ▸ ?_⟩
  exact ⟨hT, _, (RelativeAugmentation.isAcyclicMap_augmentation hF hrel hP').comp
    (IsAcyclicMap.of_bijective (isModuleHom_toLocus hT hF ⊤)
      ⟨(injective_iff_map_eq_zero _).2 fun _ hx => tensorToForms_injective
          ((funext fun T => funext fun z => toLocus_eq_zero_iff.1 hx T z trivial).trans
            (map_zero _).symm), ((configurationSpace n ℓ).vanishingForms ⊤ X.carrier).mkQ_surjective⟩)⟩

end OblomkovRozansky.IsKoszulStabilisation
