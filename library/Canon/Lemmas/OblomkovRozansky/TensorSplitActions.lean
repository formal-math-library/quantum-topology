/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeLocus
import Canon.MatrixFactorization.Equivariant.PotentialEq

/-!
# The torus on a tensor product split along monomials

When the torus and the parity preserve the monomials of one factor they preserve those of a
tensor product split along that factor, and act on its bottom degree by the product of the
actions on the other factor and on the bottom of that one.

## Main results

* `MatrixFactorization.componentAt_map_tensorLeft`,
  `MatrixFactorization.componentAt_map_tensorRight`.
* `MatrixFactorization.bottomPart_map_tensorLeft`,
  `MatrixFactorization.bottomPart_map_tensorRight`.
* `MatrixFactorization.EquivariantFactorization.generatorAction_tensorObj`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {ι : Type} [LinearOrder ι] {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] [AddCommGroup U] [Module ℂ U] [Fintype ι] {Φ : W ≃ₗ[ℂ] (Finset ι → V)}
  {f : W →ₗ[ℂ] W}

/-- A map of the left factor preserving the monomials preserves those of the product. -/
theorem componentAt_map_tensorLeft
    (hf : ∀ A A', A ≠ A' → ∀ v, componentAt Φ A' (f (monomialAt Φ A v)) = 0) (g : U →ₗ[ℂ] U)
    {A A' : Finset ι} (hA : A ≠ A') (x : V ⊗[ℂ] U) :
    componentAt (tensorSplitLeft U Φ) A'
      (TensorProduct.map f g (monomialAt (tensorSplitLeft U Φ) A x)) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v u =>
    rw [monomialAt_tensorSplitLeft, TensorProduct.map_tmul, componentAt_tensorSplitLeft, hf A A' hA,
      zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- On the bottom it is the product with the part of the left map there. -/
theorem bottomPart_map_tensorLeft (f : W →ₗ[ℂ] W) (g : U →ₗ[ℂ] U) :
    bottomPart (tensorSplitLeft U Φ) (TensorProduct.map f g) =
      TensorProduct.map (bottomPart Φ f) g :=
  TensorProduct.ext' fun v u => by simp [bottomPart]

variable {τ g : U →ₗ[ℂ] U} (hτ : ∀ u, τ (τ u) = u)

/-- A map of the right factor preserving the monomials preserves those of the product. -/
theorem componentAt_map_tensorRight
    (hf : ∀ A A', A ≠ A' → ∀ v, componentAt Φ A' (f (monomialAt Φ A v)) = 0)
    {A A' : Finset ι} (hA : A ≠ A') (x : U ⊗[ℂ] V) :
    componentAt (tensorSplitRight Φ hτ) A'
      (TensorProduct.map g f (monomialAt (tensorSplitRight Φ hτ) A x)) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [monomialAt_tensorSplitRight, TensorProduct.map_tmul, componentAt_tensorSplitRight,
      hf A A' hA, tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- On the bottom it is the product with the part of the right map there. -/
theorem bottomPart_map_tensorRight :
    bottomPart (tensorSplitRight Φ hτ) (TensorProduct.map g f) =
      TensorProduct.map g (bottomPart Φ f) :=
  TensorProduct.ext' fun u v => by simp [bottomPart]

namespace EquivariantFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ} (X : MixedFactorization S F) (Y : MixedFactorization S F')

/-- The torus and the parity act on a tensor product factor by factor. -/
theorem generatorAction_tensorObj (x : ScaledTorus n ℓ × ℤˣ) :
    (tensorObj X Y).generatorAction x =
      TensorProduct.map (X.generatorAction x) (Y.generatorAction x) := by
  obtain ⟨s, u⟩ := x
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [generatorAction, signedAction_one_right]
    rfl
  · simp only [generatorAction, signedAction_neg_one]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      TensorProduct.map_comp]
    rfl

/-- The columns of an equal potential are the same. -/
theorem totalColumn_ofPotentialEqObj {F'' : S.Point → ℂ} (h : ∀ z, F z = F'' z)
    (hX : X.LeftTrivial) (v : X.carrier) :
    totalColumn (ofPotentialEqObj h X) hX v = totalColumn X hX v :=
  (totalColumn_eq (X := ofPotentialEqObj h X) hX v).trans (totalColumn_eq hX v).symm

end EquivariantFactorization

end MatrixFactorization
