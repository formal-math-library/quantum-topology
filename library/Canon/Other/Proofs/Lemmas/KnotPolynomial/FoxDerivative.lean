import Canon.Other.Proofs.KnotPolynomial.FoxCalculus
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NoncommRing

/-!
# Rules of the Fox calculus

The derivative of a product, the fundamental formula, and the expansion of a crossed homomorphism
of a free group through the Fox derivatives.
-/

noncomputable section

namespace Canon

open MonoidAlgebra

variable {α : Type*} [DecidableEq α]

lemma foxHom_right (j : α) (w : FreeGroup α) : (foxHom j w).right = w := by
  have : SemidirectProduct.rightHom.comp (foxHom j) = MonoidHom.id (FreeGroup α) :=
    FreeGroup.ext_hom _ _ fun i => by simp [foxHom]
  exact DFunLike.congr_fun this w

lemma foxDerivative_mul (j : α) (u v : FreeGroup α) :
    foxDerivative j (u * v) = foxDerivative j u + of ℤ _ u * foxDerivative j v := by
  unfold foxDerivative
  rw [map_mul, SemidirectProduct.mul_left, foxHom_right]
  rfl

@[simp] lemma foxDerivative_of (i j : α) :
    foxDerivative j (FreeGroup.of i) = if i = j then 1 else 0 := by
  simp [foxDerivative, foxHom]

@[simp] lemma foxDerivative_one (j : α) : foxDerivative j (1 : FreeGroup α) = 0 := by
  simp [foxDerivative]

variable {R : Type*} [Ring R] (φ : FreeGroup α →* R) {κ : Type*}

@[simp] lemma foxMatrix_id_one : foxMatrix φ id 1 = 0 := by
  ext j
  simp [foxMatrix]

lemma foxMatrix_id_of (i : α) :
    foxMatrix φ id (FreeGroup.of i) = Pi.single i 1 := by
  ext j
  rcases eq_or_ne i j with rfl | h <;> simp [foxMatrix, *]

lemma foxMatrix_id_mul (u v : FreeGroup α) :
    foxMatrix φ id (u * v) = foxMatrix φ id u + φ u • foxMatrix φ id v := by
  ext j
  simp [foxMatrix, foxDerivative_mul]

/-- A crossed homomorphism of a free group is given by its values on the generators. -/
lemma eq_sum_foxMatrix_smul [Fintype α] {M : Type*} [AddCommGroup M] [Module R M]
    (D : FreeGroup α → M) (hD : ∀ u v, D (u * v) = D u + φ u • D v) (w : FreeGroup α) :
    D w = ∑ j, foxMatrix φ id w j • D (FreeGroup.of j) := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rwa [mul_one, map_one, one_smul, left_eq_add] at h
  let E : FreeGroup α → M := fun w => ∑ j, foxMatrix φ id w j • D (FreeGroup.of j)
  have hE : ∀ u v, E (u * v) = E u + φ u • E v := fun u v => by
    simp only [E, foxMatrix_id_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  have hof : ∀ i, D (FreeGroup.of i) = E (FreeGroup.of i) := fun i => by
    simp [E, foxMatrix_id_of, Pi.single_apply, Finset.sum_ite_eq']
  show D w = E w
  induction w using FreeGroup.induction_on with
  | C1 => simp [h1, E]
  | of i => exact hof i
  | inv_of i ih =>
    have h := hD (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    have h' := hE (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    rw [inv_mul_cancel] at h h'
    rw [h1, hof] at h
    rw [show E 1 = 0 by simp [E]] at h'
    exact add_right_cancel (h.symm.trans h')
  | mul u v hu hv => rw [hD, hE, hu, hv]

/-- The fundamental formula, pushed to a ring. -/
lemma sum_foxMatrix_id_mul [Fintype α] (w : FreeGroup α) :
    ∑ j, foxMatrix φ id w j * (φ (FreeGroup.of j) - 1) = φ w - 1 :=
  (eq_sum_foxMatrix_smul φ (fun w => φ w - 1)
    (fun u v => by simp only [map_mul, smul_eq_mul]; noncomm_ring) w).symm

end Canon
