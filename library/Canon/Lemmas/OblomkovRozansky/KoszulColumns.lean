/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.KoszulCoefficients
import Canon.MatrixFactorization.Equivariant.TensorForms
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Columns of semilinear operators along the monomials of equations

An operator that is semilinear over the forms is determined by its columns: the forms that it
gives on the constants. The conditions on a Koszul model say that the columns lower the degree
`|A|` by at most one, the part doing so being the contraction with the equations. They pass to the
columns of a tensor product, whichever factor the monomials are in, and the columns induced on
the bottom degree of such a product are those of the product with the bottom of that factor.

## Main definitions

* `MatrixFactorization.IsKoszulColumns`.
* `MatrixFactorization.tensorColumn`, `MatrixFactorization.bottomColumn`.
* `MatrixFactorization.tensorSplitLeft`, `MatrixFactorization.tensorSplitRight`.

## Main results

* `MatrixFactorization.IsKoszulColumns.tensorLeft`, `MatrixFactorization.bottomColumn_tensorLeft`.
* `MatrixFactorization.IsKoszulColumns.tensorRight`,
  `MatrixFactorization.bottomColumn_tensorRight`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {I : Type*} [DecidableEq I] {Z Z' : Type*} {ι : Type} [LinearOrder ι] {V W U : Type*} [AddCommGroup V]
  [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

section Split

variable [Fintype ι] (Φ : W ≃ₗ[ℂ] (Finset ι → V))

variable (U) in
/-- A splitting of the left factor splits a tensor product. -/
def tensorSplitLeft : W ⊗[ℂ] U ≃ₗ[ℂ] (Finset ι → V ⊗[ℂ] U) :=
  TensorProduct.congr Φ (.refl ℂ U) ≪≫ₗ TensorProduct.piLeft ℂ U fun _ => V

@[simp]
theorem componentAt_tensorSplitLeft (A : Finset ι) (w : W) (u : U) :
    componentAt (tensorSplitLeft U Φ) A (w ⊗ₜ u) = componentAt Φ A w ⊗ₜ u := by
  simp [tensorSplitLeft, componentAt]

@[simp]
theorem monomialAt_tensorSplitLeft (A : Finset ι) (v : V) (u : U) :
    monomialAt (tensorSplitLeft U Φ) A (v ⊗ₜ u) = monomialAt Φ A v ⊗ₜ u := by
  refine (tensorSplitLeft U Φ).injective (funext fun B => ?_)
  have h := componentAt_tensorSplitLeft Φ B (monomialAt Φ A v) u
  simp only [componentAt, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply] at h
  rw [h]
  rcases eq_or_ne B A with rfl | hB
  · simp [monomialAt]
  · simp [monomialAt, hB]

/-- A power of an involution as an automorphism. -/
def involutionPow {σ : W →ₗ[ℂ] W} (hσ : ∀ w, σ (σ w) = w) (k : ℕ) : W ≃ₗ[ℂ] W :=
  LinearEquiv.ofLinearMap (σ ^ k) (σ ^ k)
    (by rw [← Module.End.mul_eq_comp, ← pow_add, involution_pow_eq hσ (l := 0) (by omega)]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← pow_add, involution_pow_eq hσ (l := 0) (by omega)]; rfl)

/-- A splitting of the right factor splits a tensor product, with the sign of passing the left
factor. -/
def tensorSplitRight {σ : U →ₗ[ℂ] U} (hσ : ∀ u, σ (σ u) = u) :
    U ⊗[ℂ] W ≃ₗ[ℂ] (Finset ι → U ⊗[ℂ] V) :=
  TensorProduct.congr (.refl ℂ U) Φ ≪≫ₗ TensorProduct.piRight ℂ ℂ U (fun _ => V) ≪≫ₗ
    .piCongrRight fun A => TensorProduct.congr (involutionPow hσ A.card) (.refl ℂ V)

@[simp]
theorem componentAt_tensorSplitRight {σ : U →ₗ[ℂ] U} (hσ : ∀ u, σ (σ u) = u) (A : Finset ι)
    (u : U) (w : W) :
    componentAt (tensorSplitRight Φ hσ) A (u ⊗ₜ w) = (σ ^ A.card) u ⊗ₜ componentAt Φ A w := by
  simp [tensorSplitRight, componentAt, involutionPow]

@[simp]
theorem monomialAt_tensorSplitRight {σ : U →ₗ[ℂ] U} (hσ : ∀ u, σ (σ u) = u) (A : Finset ι)
    (u : U) (v : V) :
    monomialAt (tensorSplitRight Φ hσ) A (u ⊗ₜ v) = (σ ^ A.card) u ⊗ₜ monomialAt Φ A v := by
  refine (tensorSplitRight Φ hσ).injective (funext fun B => ?_)
  have h := componentAt_tensorSplitRight Φ hσ B ((σ ^ A.card) u) (monomialAt Φ A v)
  simp only [componentAt, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply] at h
  rw [h]
  rcases eq_or_ne B A with rfl | hB
  · rw [← Module.End.mul_apply, ← pow_add, involution_pow_eq hσ (l := 0) (by omega)]
    simp [monomialAt]
  · simp [monomialAt, hB]

end Split

/-- The columns of the tensor product of two operators, the left one passed with the Koszul
sign. -/
def tensorColumn (σ : W →ₗ[ℂ] W) (col : W →ₗ[ℂ] Finset I → Z → W)
    (col' : U →ₗ[ℂ] Finset I → Z → U) : W ⊗[ℂ] U →ₗ[ℂ] Finset I → Z → W ⊗[ℂ] U :=
  LinearMap.pi fun T => LinearMap.pi fun z =>
    TensorProduct.map (LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ col) LinearMap.id +
      TensorProduct.map (σ ^ (T.card + 1)) (LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ col')

omit [DecidableEq I] in
@[simp]
theorem tensorColumn_tmul (σ : W →ₗ[ℂ] W) (col : W →ₗ[ℂ] Finset I → Z → W)
    (col' : U →ₗ[ℂ] Finset I → Z → U) (w : W) (u : U) (T : Finset I) (z : Z) :
    tensorColumn σ col col' (w ⊗ₜ u) T z = col w T z ⊗ₜ u + (σ ^ (T.card + 1)) w ⊗ₜ col' u T z :=
  rfl

variable (Φ : W ≃ₗ[ℂ] (Finset ι → V))

/-- The columns induced on the bottom degree over points mapped by `f`. -/
def bottomColumn (f : Z' → Z) (col : W →ₗ[ℂ] Finset I → Z → W) :
    V →ₗ[ℂ] Finset I → Z' → V :=
  LinearMap.pi fun T => LinearMap.pi fun z =>
    componentAt Φ ∅ ∘ₗ LinearMap.proj (f z) ∘ₗ LinearMap.proj T ∘ₗ col ∘ₗ monomialAt Φ ∅

omit [DecidableEq I] in
@[simp]
theorem bottomColumn_apply (f : Z' → Z) (col : W →ₗ[ℂ] Finset I → Z → W) (v : V) (T : Finset I)
    (z : Z') :
    bottomColumn Φ f col v T z = componentAt Φ ∅ (col (monomialAt Φ ∅ v) T (f z)) :=
  rfl

/-- The operator on the bottom degree given by a map of the whole space. -/
def bottomPart (σ : W →ₗ[ℂ] W) : V →ₗ[ℂ] V :=
  componentAt Φ ∅ ∘ₗ σ ∘ₗ monomialAt Φ ∅

/-- Columns that lower `|A|` by at most one, the part doing so being the contraction with
`row`. -/
structure IsKoszulColumns (col : W →ₗ[ℂ] Finset I → Z → W) (row : ι → Z → ℂ) : Prop where
  low : ∀ A A' : Finset ι, A'.card + 1 < A.card → ∀ v T z,
    componentAt Φ A' (col (monomialAt Φ A v) T z) = 0
  lead : ∀ A A' : Finset ι, A'.card + 1 = A.card → ∀ v T z,
    componentAt Φ A' (col (monomialAt Φ A v) T z) = if T = ∅ then
      (∑ a ∈ A, if A' = A.erase a then Forms.shuffle {a} A' * row a z else 0) • v else 0

variable {Φ}

/-- The conditions hold over fewer points. -/
theorem IsKoszulColumns.comp {col : W →ₗ[ℂ] Finset I → Z → W} {row : ι → Z → ℂ}
    (h : IsKoszulColumns Φ col row) {col₀ : W →ₗ[ℂ] Finset I → Z' → W} (f : Z' → Z)
    (hcol : ∀ w T z, col₀ w T z = col w T (f z)) :
    IsKoszulColumns Φ col₀ fun a z => row a (f z) where
  low A A' hA v T z := by rw [hcol, h.low A A' hA v T (f z)]
  lead A A' hA v T z := by rw [hcol, h.lead A A' hA v T (f z)]

section Graded

variable [Fintype ι]

omit [DecidableEq I] [Fintype ι] in
/-- A map preserving the monomials maps each of them into itself. -/
theorem apply_monomialAt_of_graded {σ : W →ₗ[ℂ] W}
    (hgr : ∀ A A', A ≠ A' → ∀ v, componentAt Φ A' (σ (monomialAt Φ A v)) = 0) (A : Finset ι)
    (v : V) :
    σ (monomialAt Φ A v) = monomialAt Φ A (componentAt Φ A (σ (monomialAt Φ A v))) := by
  refine Φ.injective (funext fun B => ?_)
  show componentAt Φ B (σ (monomialAt Φ A v)) = componentAt Φ B _
  rcases eq_or_ne A B with rfl | hB
  · rw [componentAt_monomialAt_self]
  · rw [hgr A B hB v, componentAt_monomialAt_of_ne Φ (Ne.symm hB)]

omit [DecidableEq I] [Fintype ι] in
/-- So do its powers, by those of its part there. -/
theorem pow_monomialAt_of_graded {σ : W →ₗ[ℂ] W}
    (hgr : ∀ A A', A ≠ A' → ∀ v, componentAt Φ A' (σ (monomialAt Φ A v)) = 0) (A : Finset ι)
    (k : ℕ) (v : V) :
    (σ ^ k) (monomialAt Φ A v) =
      monomialAt Φ A (((componentAt Φ A ∘ₗ σ ∘ₗ monomialAt Φ A) ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, apply_monomialAt_of_graded hgr, pow_succ',
      Module.End.mul_apply]
    rfl

variable {σ : W →ₗ[ℂ] W} {col : W →ₗ[ℂ] Finset I → Z → W} {row : ι → Z → ℂ}

/-- The conditions pass to a tensor product split along the left factor. -/
theorem IsKoszulColumns.tensorLeft (h : IsKoszulColumns Φ col row)
    (hgr : ∀ A A', A ≠ A' → ∀ v, componentAt Φ A' (σ (monomialAt Φ A v)) = 0)
    (col' : U →ₗ[ℂ] Finset I → Z → U) :
    IsKoszulColumns (tensorSplitLeft U Φ) (tensorColumn σ col col') row := by
  have key : ∀ A A' : Finset ι, A ≠ A' → ∀ v u T z,
      componentAt (tensorSplitLeft U Φ) A'
        (tensorColumn σ col col' (monomialAt (tensorSplitLeft U Φ) A (v ⊗ₜ u)) T z) =
      componentAt Φ A' (col (monomialAt Φ A v) T z) ⊗ₜ u := fun A A' hA v u T z => by
    rw [monomialAt_tensorSplitLeft, tensorColumn_tmul, map_add, componentAt_tensorSplitLeft,
      componentAt_tensorSplitLeft, pow_monomialAt_of_graded hgr,
      componentAt_monomialAt_of_ne Φ (Ne.symm hA), zero_tmul, add_zero]
  refine ⟨fun A A' hA v T z => ?_, fun A A' hA v T z => ?_⟩
  · induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul v u => rw [key A A' (fun e => by subst e; omega), h.low A A' hA, zero_tmul]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]
  · induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul v u =>
      rw [key A A' (fun e => by subst e; omega), h.lead A A' hA]
      split_ifs <;> simp [smul_tmul']
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy]
      split_ifs <;> simp

omit [DecidableEq I] in
/-- The bottom of a product split along the left factor is the product with its bottom. -/
theorem bottomColumn_tensorLeft (f : Z' → Z)
    (hgr : ∀ A A', A ≠ A' → ∀ v, componentAt Φ A' (σ (monomialAt Φ A v)) = 0)
    (col' : U →ₗ[ℂ] Finset I → Z → U) (col'' : U →ₗ[ℂ] Finset I → Z' → U)
    (hcol : ∀ u T z, col'' u T z = col' u T (f z)) :
    bottomColumn (tensorSplitLeft U Φ) f (tensorColumn σ col col') =
      tensorColumn (bottomPart Φ σ) (bottomColumn Φ f col) col'' :=
  TensorProduct.ext' fun v u => funext fun T => funext fun z => by
    rw [bottomColumn_apply, monomialAt_tensorSplitLeft, tensorColumn_tmul, tensorColumn_tmul,
      map_add, componentAt_tensorSplitLeft, componentAt_tensorSplitLeft,
      pow_monomialAt_of_graded hgr, componentAt_monomialAt_self, hcol]
    rfl

variable {τ : U →ₗ[ℂ] U} (hτ : ∀ u, τ (τ u) = u)

/-- The conditions pass to a tensor product split along the right factor. -/
theorem IsKoszulColumns.tensorRight (h : IsKoszulColumns Φ col row)
    (col' : U →ₗ[ℂ] Finset I → Z → U) :
    IsKoszulColumns (tensorSplitRight Φ hτ) (tensorColumn τ col' col) row := by
  have key : ∀ A A' : Finset ι, A ≠ A' → ∀ u v T z,
      componentAt (tensorSplitRight Φ hτ) A'
        (tensorColumn τ col' col (monomialAt (tensorSplitRight Φ hτ) A (u ⊗ₜ v)) T z) =
      (τ ^ (A'.card + (T.card + 1) + A.card)) u ⊗ₜ
        componentAt Φ A' (col (monomialAt Φ A v) T z) := fun A A' hA u v T z => by
    rw [monomialAt_tensorSplitRight, tensorColumn_tmul, map_add, componentAt_tensorSplitRight,
      componentAt_tensorSplitRight, componentAt_monomialAt_of_ne Φ (Ne.symm hA), tmul_zero,
      zero_add]
    simp only [pow_add, Module.End.mul_apply]
  refine ⟨fun A A' hA v T z => ?_, fun A A' hA v T z => ?_⟩
  · induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rw [key A A' (fun e => by subst e; omega), h.low A A' hA, tmul_zero]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]
  · induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [key A A' (fun e => by subst e; omega), h.lead A A' hA]
      split_ifs with hT
      · subst hT
        rw [involution_pow_eq hτ (l := 0) (by simp only [Finset.card_empty]; omega), tmul_smul,
          pow_zero, Module.End.one_apply]
      · rw [tmul_zero]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy]
      split_ifs <;> simp

omit [DecidableEq I] in
/-- The bottom of a product split along the right factor is the product with its bottom. -/
theorem bottomColumn_tensorRight (f : Z' → Z) (col' : U →ₗ[ℂ] Finset I → Z → U)
    (col'' : U →ₗ[ℂ] Finset I → Z' → U) (hcol : ∀ u T z, col'' u T z = col' u T (f z)) :
    bottomColumn (tensorSplitRight Φ hτ) f (tensorColumn τ col' col) =
      tensorColumn τ col'' (bottomColumn Φ f col) :=
  TensorProduct.ext' fun u v => funext fun T => funext fun z => by
    rw [bottomColumn_apply, monomialAt_tensorSplitRight, tensorColumn_tmul, tensorColumn_tmul,
      map_add, componentAt_tensorSplitRight, componentAt_tensorSplitRight,
      componentAt_monomialAt_self, hcol]
    simp

end Graded

end MatrixFactorization
