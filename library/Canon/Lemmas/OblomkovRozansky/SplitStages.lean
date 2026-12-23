/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TensorSplitActions

/-!
# Stages on a tensor product

An operator on the forms on an invariant subset with values in `W ⊗ U` whose columns are the
product of columns on `W` and on `U`, for an action that is the product of actions, is a relative
Koszul model as soon as the columns on one factor are Koszul columns and its action preserves the
monomials. The operator and the action induced on the bottom have the same two properties, so
such steps can be repeated until only the bottoms of the factors are left.

## Main results

* `MatrixFactorization.IsRelativeKoszulModel.tensorLeft`,
  `MatrixFactorization.IsRelativeKoszulModel.tensorRight`.
* `MatrixFactorization.RelativeAugmentation.locusColumn_bottomTotal_tensorLeft`,
  `MatrixFactorization.RelativeAugmentation.bottomAction_tensorLeft`, and the same on the right.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type} [Fintype ι] [LinearOrder ι]
  {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U]
  [Module ℂ U] {Φ : W ≃ₗ[ℂ] (Finset ι → V)} {row : ι → S.leftInvariants}
  {P : S.InvariantForms} {σ : W →ₗ[ℂ] W} {τ : U →ₗ[ℂ] U}
  {col : W →ₗ[ℂ] Finset (Root n ℓ) → Z → W} {col' : U →ₗ[ℂ] Finset (Root n ℓ) → Z → U}
  {ρW : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W} {ρU : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ U}

section Left

variable {D : Module.End ℂ (S.LocusForms Z (W ⊗[ℂ] U))}
  {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (W ⊗[ℂ] U)}

/-- A step along the left factor. -/
theorem IsRelativeKoszulModel.tensorLeft
    (hD : IsSemilinearFactor ScalarForms.parity S.invariantCe P D)
    (hw : IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z ρ) (degreeCharacter n ℓ 1) D)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤) (hρ' : ∀ x, ρ x = TensorProduct.map (ρW x) (ρU x))
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρW x (monomialAt Φ A v)) = 0)
    (hσ : ρW (1, -1) = σ) (hcol : locusColumn D = tensorColumn σ col col')
    (h : IsKoszulColumns Φ col fun a z => (row a : S.Point → ℂ) z.1) :
    IsRelativeKoszulModel P D ρ (tensorSplitLeft U Φ) row :=
  .of_columns hD hw hρ
    (fun x A A' hA v => by rw [hρ']; exact componentAt_map_tensorLeft (hgr x) _ hA v)
    (hcol ▸ h.tensorLeft (hσ ▸ hgr (1, -1)) col')

namespace RelativeAugmentation

variable (hM : IsRelativeKoszulModel P D ρ (tensorSplitLeft U Φ) row)

/-- The columns left after a step along the left factor. -/
theorem locusColumn_bottomTotal_tensorLeft (hP : IsRelativePresentation S Z Z₂ row)
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρW x (monomialAt Φ A v)) = 0)
    (hσ : ρW (1, -1) = σ) (hcol : locusColumn D = tensorColumn σ col col')
    {col'' : U →ₗ[ℂ] Finset (Root n ℓ) → Z₂ → U}
    (hcol'' : ∀ u T z, col'' u T z = col' u T ⟨z.1, hP.le z.2⟩) :
    locusColumn (bottomTotal hM hP) = tensorColumn (bottomPart Φ σ)
      (bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) col) col'' := by
  rw [locusColumn_bottomTotal hM hP, hcol,
    bottomColumn_tensorLeft _ (hσ ▸ hgr (1, -1)) col' col'' hcol'']

/-- The action left after a step along the left factor. -/
theorem bottomAction_tensorLeft (hρ' : ∀ x, ρ x = TensorProduct.map (ρW x) (ρU x))
    (x : ScaledTorus n ℓ × ℤˣ) :
    bottomAction hM x = TensorProduct.map (bottomPart Φ (ρW x)) (ρU x) := by
  rw [← bottomPart_map_tensorLeft, ← hρ']
  rfl

end RelativeAugmentation

end Left

section Right

variable {D : Module.End ℂ (S.LocusForms Z (U ⊗[ℂ] W))}
  {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (U ⊗[ℂ] W)} (hτ : ∀ u, τ (τ u) = u)

/-- A step along the right factor. -/
theorem IsRelativeKoszulModel.tensorRight
    (hD : IsSemilinearFactor ScalarForms.parity S.invariantCe P D)
    (hw : IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z ρ) (degreeCharacter n ℓ 1) D)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤) (hρ' : ∀ x, ρ x = TensorProduct.map (ρU x) (ρW x))
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρW x (monomialAt Φ A v)) = 0)
    (hcol : locusColumn D = tensorColumn τ col' col)
    (h : IsKoszulColumns Φ col fun a z => (row a : S.Point → ℂ) z.1) :
    IsRelativeKoszulModel P D ρ (tensorSplitRight Φ hτ) row :=
  .of_columns hD hw hρ
    (fun x A A' hA v => by rw [hρ']; exact componentAt_map_tensorRight hτ (hgr x) hA v)
    (hcol ▸ h.tensorRight hτ col')

namespace RelativeAugmentation

variable {hτ} (hM : IsRelativeKoszulModel P D ρ (tensorSplitRight Φ hτ) row)

/-- The columns left after a step along the right factor. -/
theorem locusColumn_bottomTotal_tensorRight (hP : IsRelativePresentation S Z Z₂ row)
    (hcol : locusColumn D = tensorColumn τ col' col)
    {col'' : U →ₗ[ℂ] Finset (Root n ℓ) → Z₂ → U}
    (hcol'' : ∀ u T z, col'' u T z = col' u T ⟨z.1, hP.le z.2⟩) :
    locusColumn (bottomTotal hM hP) =
      tensorColumn τ col'' (bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) col) := by
  rw [locusColumn_bottomTotal hM hP, hcol, bottomColumn_tensorRight hτ _ col' col'' hcol'']

/-- The action left after a step along the right factor. -/
theorem bottomAction_tensorRight (hρ' : ∀ x, ρ x = TensorProduct.map (ρU x) (ρW x))
    (x : ScaledTorus n ℓ × ℤˣ) :
    bottomAction hM x = TensorProduct.map (ρU x) (bottomPart Φ (ρW x)) := by
  rw [← bottomPart_map_tensorRight hτ, ← hρ']
  rfl

end RelativeAugmentation

end Right

end MatrixFactorization
