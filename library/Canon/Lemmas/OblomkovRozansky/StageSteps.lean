/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ChainTools
import Canon.Lemmas.OblomkovRozansky.SplitStages

/-!
# Stages of a pushed factorisation

A stage of a factorisation downstairs is a semilinear operator on the forms on an invariant
subset upstairs, known by its columns, whose fixed forms the factorisation resolves. A splitting
of a factor of the values along Koszul columns gives the next stage, on the zero set of their
equations and with the bottom of that factor.

## Main definitions

* `MatrixFactorization.factorwiseAction`.
* `MatrixFactorization.EquivariantFactorization.IsStage`.

## Main results

* `MatrixFactorization.EquivariantFactorization.IsStage.stepLeft`,
  `MatrixFactorization.EquivariantFactorization.IsStage.stepRight`.
* `MatrixFactorization.EquivariantFactorization.IsStage.isResolvedBy_of_column_eq_zero`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

section Factorwise

variable {M : Type*} [Monoid M] {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U]
  [Module ℂ U]

/-- The action on a tensor product, factor by factor. -/
def factorwiseAction (ρW : M →* Module.End ℂ W) (ρU : M →* Module.End ℂ U) :
    M →* Module.End ℂ (W ⊗[ℂ] U) where
  toFun x := TensorProduct.map (ρW x) (ρU x)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' x y := by
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, TensorProduct.map_comp]
    rfl

theorem factorwiseAction_apply (ρW : M →* Module.End ℂ W) (ρU : M →* Module.End ℂ U) (x : M) :
    factorwiseAction ρW ρU x = TensorProduct.map (ρW x) (ρU x) :=
  rfl

end Factorwise

namespace EquivariantFactorization

open MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
  {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- The factorisation resolves the fixed forms of a semilinear operator on the forms on `Z` with
the given columns. -/
def IsStage (C : MixedFactorization S F) (hF : F ∈ S.leftInvariants)
    (π : BorelSpace.Projection S' S) (Z : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point)
    (ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ W)
    (col : W →ₗ[ℂ] Finset (Root n (ℓ + 1)) → Z → W) : Prop :=
  ∃ (D : Module.End ℂ (S'.LocusForms Z W))
    (hw : IntertwinesUpTo (S'.locusAction Z ρ) (S'.locusAction Z ρ)
      (degreeCharacter n (ℓ + 1) 1) D),
    IsSemilinearFactor ScalarForms.parity S'.invariantCe
        (π.toMorphism.invariantComap (invariantPotential hF)) D ∧
      locusColumn D = col ∧ ⨆ χ, weightVectors ρ χ = ⊤ ∧
      C.IsResolvedBy (π.locusInvariantsAction Z ρ) (π.fixedEnd hw)

variable {C : MixedFactorization S F} {hF : F ∈ S.leftInvariants}
  {π : BorelSpace.Projection S' S} {Z Z₂ : SubMulAction (EquivGroup G n (ℓ + 1)) S'.Point}
  {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Φ : W ≃ₗ[ℂ] (Finset ι → V)} {row : ι → S'.leftInvariants}
  {ρW : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ W}
  {ρU : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ U}
  {colW : W →ₗ[ℂ] Finset (Root n (ℓ + 1)) → Z → W}
  {colU : U →ₗ[ℂ] Finset (Root n (ℓ + 1)) → Z → U}

/-- A step along the left factor. -/
theorem IsStage.stepLeft {σ : W →ₗ[ℂ] W}
    (h : C.IsStage hF π Z (factorwiseAction ρW ρU) (tensorColumn σ colW colU))
    (hσ : ρW (1, -1) = σ)
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρW x (monomialAt Φ A v)) = 0)
    (hK : IsKoszulColumns Φ colW fun a z => (row a : S'.Point → ℂ) z.1)
    (hP : IsRelativePresentation S' Z Z₂ row)
    {colU' : U →ₗ[ℂ] Finset (Root n (ℓ + 1)) → Z₂ → U}
    (hcolU : ∀ u T z, colU' u T z = colU u T ⟨z.1, hP.le z.2⟩) :
    C.IsStage hF π Z₂ (factorwiseAction (gradedPart hgr) ρU)
      (tensorColumn (bottomPart Φ σ)
        (bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) colW) colU') := by
  obtain ⟨D, hw, hD, hcol, hρ, hC⟩ := h
  have hM := IsRelativeKoszulModel.tensorLeft hD hw hρ
    (fun x => factorwiseAction_apply ρW ρU x) hgr hσ hcol hK
  suffices ∀ ρ', RelativeAugmentation.bottomAction hM = ρ' →
      C.IsStage hF π Z₂ ρ' (tensorColumn (bottomPart Φ σ)
        (bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) colW) colU') from
    this _ (MonoidHom.ext fun x =>
      RelativeAugmentation.bottomAction_tensorLeft hM (factorwiseAction_apply ρW ρU) x)
  rintro _ rfl
  exact ⟨_, RelativeAugmentation.intertwinesUpTo_bottomTotal hM hP,
    RelativeAugmentation.isSemilinearFactor_bottomTotal hM hP,
    RelativeAugmentation.locusColumn_bottomTotal_tensorLeft hM hP hgr hσ hcol hcolU,
    RelativeAugmentation.iSup_weightVectors_bottomAction hM,
    hC.map (RelativeAugmentation.isAcyclicMap_fixedAugmentation π hF hM hP)⟩

/-- A step along the right factor. -/
theorem IsStage.stepRight {τ : U →ₗ[ℂ] U} (hτ : ∀ u, τ (τ u) = u)
    (h : C.IsStage hF π Z (factorwiseAction ρU ρW) (tensorColumn τ colU colW))
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρW x (monomialAt Φ A v)) = 0)
    (hK : IsKoszulColumns Φ colW fun a z => (row a : S'.Point → ℂ) z.1)
    (hP : IsRelativePresentation S' Z Z₂ row)
    {colU' : U →ₗ[ℂ] Finset (Root n (ℓ + 1)) → Z₂ → U}
    (hcolU : ∀ u T z, colU' u T z = colU u T ⟨z.1, hP.le z.2⟩) :
    C.IsStage hF π Z₂ (factorwiseAction ρU (gradedPart hgr))
      (tensorColumn τ colU'
        (bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) colW)) := by
  obtain ⟨D, hw, hD, hcol, hρ, hC⟩ := h
  have hM := IsRelativeKoszulModel.tensorRight hτ hD hw hρ
    (fun x => factorwiseAction_apply ρU ρW x) hgr hcol hK
  suffices ∀ ρ', RelativeAugmentation.bottomAction hM = ρ' →
      C.IsStage hF π Z₂ ρ' (tensorColumn τ colU'
        (bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) colW)) from
    this _ (MonoidHom.ext fun x =>
      RelativeAugmentation.bottomAction_tensorRight hM (factorwiseAction_apply ρU ρW) x)
  rintro _ rfl
  exact ⟨_, RelativeAugmentation.intertwinesUpTo_bottomTotal hM hP,
    RelativeAugmentation.isSemilinearFactor_bottomTotal hM hP,
    RelativeAugmentation.locusColumn_bottomTotal_tensorRight hM hP hcol hcolU,
    RelativeAugmentation.iSup_weightVectors_bottomAction hM,
    hC.map (RelativeAugmentation.isAcyclicMap_fixedAugmentation π hF hM hP)⟩

/-- A stage with zero columns is a resolution of the fixed forms of `d`. -/
theorem IsStage.isResolvedBy_of_column_eq_zero {ρ : ScaledTorus n (ℓ + 1) × ℤˣ →* Module.End ℂ W}
    {col : W →ₗ[ℂ] Finset (Root n (ℓ + 1)) → Z → W} (h : C.IsStage hF π Z ρ col) (h0 : col = 0) :
    C.IsResolvedBy (π.locusInvariantsAction Z ρ)
      (π.fixedEnd (intertwinesUpTo_locusOperator_zero ρ)) := by
  obtain ⟨D, hw, hD, hcol, -, hC⟩ := h
  obtain rfl := eq_locusOperator_zero hD.map_smul (hcol.trans h0)
  exact hC

end EquivariantFactorization

end MatrixFactorization
