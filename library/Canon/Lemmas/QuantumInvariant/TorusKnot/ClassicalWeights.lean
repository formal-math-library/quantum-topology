/-
Tensor powers of combinations of matrices.
-/
import Canon.Lemmas.QuantumInvariant.TraceClassicalLimit

/-!
# Tensor powers of combinations of matrices

The tensor power of a combination `∑ w, y w • P w` is the sum over families of the `P w` in the
slots, with the products of their coefficients.

## Main results

* `SiteMatrix.powOp_sum_smul`.
-/

namespace SiteMatrix

/-- The tensor power of a finite combination of matrices is the sum, over the families of the
matrices in the slots, of the products of their coefficients times the slotwise products. -/
theorem powOp_sum_smul {K : Type*} [Field K] {ι : Type*} {W : Type*} [DecidableEq W] (n : ℕ)
    (S : Finset W) (y : W → K) (P : W → Matrix ι ι K) :
    (QuantumInvariant.IsLinkValue.powOp (∑ w ∈ S, y w • P w) :
        Matrix (Fin n → ι) (Fin n → ι) K) =
      ∑ μ ∈ Fintype.piFinset fun _ : Fin n => S,
        (∏ j, y (μ j)) • permTensor 1 fun j => P (μ j) := by
  ext f g
  simp only [QuantumInvariant.IsLinkValue.powOp, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, permTensor_apply, Equiv.Perm.one_apply]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.prod_mul_distrib

end SiteMatrix
