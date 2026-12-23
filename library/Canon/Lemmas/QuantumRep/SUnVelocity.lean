/-
Velocities of curves of special unitary matrices.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The velocity of a curve in `SU(n)`

If the entries of a curve `M` of special unitary matrices have derivatives `D` at time zero, then
`D * star (M 0)` is skew-Hermitian and has trace zero.
-/

noncomputable section

namespace QuantumRep.SUn.Velocity

open Matrix

variable {n : ℕ}

/-- The entrywise derivative of a product of two matrix curves. -/
theorem hasDerivAt_mul {A B : ℝ → Matrix (Fin n) (Fin n) ℂ} {A' B' : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) 0) (i j : Fin n) :
    HasDerivAt (fun t => (A t * B t) i j) ((A' * B 0 + A 0 * B') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hA i l).mul (hB l j)

/-- The derivative of the determinant at the identity is the sum of the diagonal. -/
theorem hasDerivAt_det {M : ℝ → Matrix (Fin n) (Fin n) ℂ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) 0) (h0 : M 0 = 1) :
    HasDerivAt (fun t => (M t).det) (Matrix.trace D) 0 := by
  simp only [Matrix.det_apply']
  have h : HasDerivAt
      (fun t => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i, M t (σ i) i)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M 0 (σ j) j) • D (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hM (σ i) i).const_mul _
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [h0, Matrix.trace, Finset.prod_eq_one]
  · intro σ _ hσ
    rw [mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun i _ => ?_)
    obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := not_forall.1 fun h => hσ (Equiv.ext h)
    have hj' : ∃ k ∈ Finset.univ.erase i, σ k ≠ k := by
      by_cases hji : j = i
      · exact ⟨σ j, Finset.mem_erase.2 ⟨hji ▸ hj, Finset.mem_univ _⟩,
          fun h => hj (σ.injective h)⟩
      · exact ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, hj⟩
    obtain ⟨k, hk, hkne⟩ := hj'
    rw [Finset.prod_eq_zero hk (by rw [h0, Matrix.one_apply_ne hkne]), zero_smul]
  · simp

/-- The velocity of a curve of special unitary matrices is skew-Hermitian and traceless. -/
theorem velocity_mem {M : ℝ → Matrix (Fin n) (Fin n) ℂ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) 0)
    (hu : ∀ t, M t * star (M t) = 1) (hd : ∀ t, (M t).det = 1) :
    star (D * star (M 0)) = -(D * star (M 0)) ∧ Matrix.trace (D * star (M 0)) = 0 := by
  have hS : ∀ i j, HasDerivAt (fun t => star (M t) i j) (star D i j) 0 := fun i j => by
    simp only [Matrix.star_apply]
    exact (hM j i).star
  constructor
  · ext i j
    have h2 : HasDerivAt (fun t => (M t * star (M t)) i j)
        ((D * star (M 0) + M 0 * star D) i j) 0 := hasDerivAt_mul hM hS i j
    simp only [hu] at h2
    have h3 := h2.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℂ) i j))
    rw [StarMul.star_mul, star_star, Matrix.neg_apply, eq_neg_iff_add_eq_zero, add_comm]
    exact h3
  · have hC : ∀ i j, HasDerivAt (fun _ : ℝ => star (M 0) i j)
        ((0 : Matrix (Fin n) (Fin n) ℂ) i j) 0 := fun i j => hasDerivAt_const _ _
    have hP : ∀ i j, HasDerivAt (fun t => (M t * star (M 0)) i j)
        ((D * star (M 0)) i j) 0 := fun i j => by
      simpa using hasDerivAt_mul hM hC i j
    have hdet := hasDerivAt_det hP (hu 0)
    have hconst : (fun t => (M t * star (M 0)).det) = fun _ => (1 : ℂ) := funext fun t => by
      rw [Matrix.det_mul, hd, one_mul, star_eq_conjTranspose, Matrix.det_conjTranspose, hd,
        star_one]
    rw [hconst] at hdet
    exact hdet.unique (hasDerivAt_const _ _)

end QuantumRep.SUn.Velocity

end
