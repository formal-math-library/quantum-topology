/-
The intertwining property of the sum in the R-matrix of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledRMatrix

/-!
# The intertwining property of the sum in the R-matrix of the unrolled quantum group

Let `c_n` be the coefficients of the sum in the R-matrix of the unrolled quantum group at
`q = exp (π i / r)`. For elements `e`, `f`, `κ`, `κ'` of an algebra that satisfy the relations of
the generators of `U_q sl(2)`, and an element `x` of another algebra with `x ^ r = 0`, the sum
`∑ c_n x ^ n ⊗ f ^ n` carries `1 ⊗ e + x ⊗ κ` to `1 ⊗ e + x ⊗ κ'`.
-/

open QuantumGroup.UnrolledSl2.WeightModuleB
open scoped TensorProduct

namespace Published3

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] {r : ℕ}

/-- The commutators of `e` with the powers of `f`, weighted by the coefficients of the R-matrix,
telescope against the powers of a nilpotent element `x`. -/
theorem sum_rCoeff_smul_commutator {e f κ κ' : A} {x : B}
    (hef : e * f = f * e + (CGP.qBrace r 1)⁻¹ • (κ - κ'))
    (hκ : κ * f = CGP.qPow r (-2) • (f * κ)) (hκ' : κ' * f = CGP.qPow r 2 • (f * κ'))
    (hx : x ^ r = 0) :
    ∑ n ∈ Finset.range r, rCoeff r n • ((x ^ n) ⊗ₜ[ℂ] (e * f ^ n - f ^ n * e)) =
      ∑ n ∈ Finset.range r, rCoeff r n • ((x ^ (n + 1)) ⊗ₜ[ℂ] (f ^ n * κ - κ' * f ^ n)) := by
  rcases r with _ | r'
  · simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ, hx, TensorProduct.zero_tmul, smul_zero,
    add_zero, pow_zero, pow_zero, mul_one, one_mul, sub_self, TensorProduct.tmul_zero, smul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [QuantumGroup.mul_pow_succ_of_commutator hef hκ hκ' m, add_sub_cancel_left,
    QuantumGroup.mul_pow_of_mul_eq_smul hκ' m, ← TensorProduct.tmul_smul,
    ← TensorProduct.tmul_smul, mul_sub, mul_smul_comm, mul_smul_comm]
  exact congrArg _ (smul_smul_sub_eq _ _ (rCoeff_succ_mul_geom_neg (by omega))
    (rCoeff_succ_mul_geom (by omega)))

/-- The sum `Θ = ∑ c_n x ^ n ⊗ f ^ n` with the coefficients of the R-matrix satisfies
`Θ (1 ⊗ e + x ⊗ κ) = (1 ⊗ e + x ⊗ κ') Θ`. -/
theorem sum_rCoeff_smul_mul_eq {e f κ κ' : A} {x : B}
    (hef : e * f = f * e + (CGP.qBrace r 1)⁻¹ • (κ - κ'))
    (hκ : κ * f = CGP.qPow r (-2) • (f * κ)) (hκ' : κ' * f = CGP.qPow r 2 • (f * κ'))
    (hx : x ^ r = 0) :
    (∑ n ∈ Finset.range r, rCoeff r n • ((x ^ n) ⊗ₜ[ℂ] (f ^ n))) *
        (1 ⊗ₜ[ℂ] e + x ⊗ₜ[ℂ] κ) =
      (1 ⊗ₜ[ℂ] e + x ⊗ₜ[ℂ] κ') *
        ∑ n ∈ Finset.range r, rCoeff r n • ((x ^ n) ⊗ₜ[ℂ] (f ^ n)) := by
  have key := sum_rCoeff_smul_commutator hef hκ hκ' hx
  simp only [TensorProduct.tmul_sub, smul_sub, Finset.sum_sub_distrib,
    sub_eq_sub_iff_add_eq_add] at key
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← pow_succ, ← pow_succ', smul_add,
    Finset.sum_add_distrib]
  rw [add_comm, ← key, add_comm]

/-- A polynomial in a nilpotent element with constant term `1` is invertible. -/
theorem isUnit_sum_smul_pow {x : A} {m : ℕ} (hx : x ^ m = 0) {c : ℕ → ℂ} (hc : c 0 = 1)
    (hr : r ≠ 0) : IsUnit (∑ n ∈ Finset.range r, c n • x ^ n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have h : ∑ n ∈ Finset.range (r + 1), c n • x ^ n =
      x * ∑ n ∈ Finset.range r, c (n + 1) • x ^ n + 1 := by
    simp only [Finset.sum_range_succ' _ r, hc, pow_zero, one_smul, Finset.mul_sum, mul_smul_comm,
      ← pow_succ']
  rw [Nat.succ_eq_add_one, h, add_comm]
  exact (Commute.isNilpotent_mul_right (Commute.sum_right _ _ _ fun n _ =>
    ((Commute.refl x).pow_right n).smul_right _) ⟨m, hx⟩).isUnit_one_add

end Published3
