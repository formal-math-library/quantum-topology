import Canon.Lemmas.QuantumAffine.AdjointAction
import Canon.QuantumGroup.Hopf
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The adjoint representation on an algebra

An algebra map `σ` from the finite quantum group to an algebra `A` makes `A` a representation by
`u ↦ (a ↦ ∑ σ u₁ * a * σ (S u₂))`; the generators act by `adRaise`, `adLower` and conjugation.

## Main definitions

* `QuantumAffine.adjointHom`.
-/

open Module QuantumGroup MulOpposite

namespace QuantumAffine

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {q : ℂˣ} {R : LatticeDatum C Λ}
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- Multiplication on the right by the image of the antipode. -/
noncomputable def rightAntipode (σ : Uq ℂ q R →ₐ[ℂ] A) : Uq ℂ q R →ₐ[ℂ] End ℂ A :=
  (Algebra.lsmul ℂ ℂ A : Aᵐᵒᵖ →ₐ[ℂ] End ℂ A).comp
    ((AlgHom.op σ).comp (Uq.antipode ℂ q R))

/-- The adjoint representation of an algebra map from the quantum group. -/
noncomputable def adjointHom (σ : Uq ℂ q R →ₐ[ℂ] A) : Uq ℂ q R →ₐ[ℂ] End ℂ A :=
  (Algebra.TensorProduct.lift ((Algebra.lmul ℂ A).comp σ) (rightAntipode σ) fun a b =>
    LinearMap.ext fun y => by
      simp [rightAntipode, mul_assoc]).comp (Uq.comul ℂ q R)

/-- The value on `K μ`. -/
theorem adjointHom_K (σ : Uq ℂ q R →ₐ[ℂ] A) (μ : Λ) (y : A) :
    adjointHom σ (Uq.K ℂ q R μ) y = σ (Uq.K ℂ q R μ) * y * σ (Uq.K ℂ q R (-μ)) := by
  simp [adjointHom, rightAntipode, mul_assoc]

variable {σ : Uq ℂ q R →ₐ[ℂ] A} {k : I → Aˣ}
  (hk : ∀ i, σ (Uq.K ℂ q R (R.root i)) = k i)
include hk

/-- The images of the inverses. -/
theorem map_K_neg_root (i : I) : σ (Uq.K ℂ q R (-R.root i)) = ((k i)⁻¹ : Aˣ) := by
  refine left_inv_eq_right_inv (a := (k i : A)) ?_ (Units.mul_inv _)
  rw [← hk, ← map_mul, Uq.K_neg_mul_K, map_one]

/-- The value on `E i`. -/
theorem adjointHom_E (i : I) (y : A) :
    adjointHom σ (Uq.E ℂ q R i) y = adRaise (σ (Uq.E ℂ q R i)) (k i) y := by
  simp [adjointHom, rightAntipode, adRaise_apply, map_K_neg_root hk, mul_assoc,
    sub_eq_add_neg, add_mul]

/-- The value on `F i`. -/
theorem adjointHom_F (i : I) (y : A) :
    adjointHom σ (Uq.F ℂ q R i) y = adLower (σ (Uq.F ℂ q R i)) (k i) y := by
  simp [adjointHom, rightAntipode, adLower_apply, hk, map_K_neg_root hk, mul_assoc,
    sub_eq_add_neg]

end QuantumAffine
