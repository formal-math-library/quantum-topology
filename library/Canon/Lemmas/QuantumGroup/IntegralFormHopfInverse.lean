/-
Lusztig's integral form is stable under the coproduct with the torus inverted.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.HopfTorusInverse

/-!
# The integral form and the coproduct with `K_i` and `K_i⁻¹` exchanged

Let `A` be a commutative ring mapping to the ground field `k` such that `q` and `q⁻¹` lie in the
image.  The coproduct `Δ''` of `U_q(𝔤)` with `K_i` and `K_i⁻¹` exchanged (`Uq.comulInv`) takes
the following values on the divided powers:

* `Δ'' E_i^(n) = ∑ s, q_i ^ (s (n - s)) E_i^(s) ⊗ K_i^(-s) E_i^(n - s)`,
* `Δ'' F_i^(n) = ∑ s, q_i ^ (-s (n - s)) F_i^(s) K_i^(n - s) ⊗ F_i^(n - s)`.

Hence it maps Lusztig's integral form `Uq.lusztigFormOver A q R` into the image of its tensor
square over `A` (`Uq.comulInv_mem_range_tensorVal_lusztigForm`), as the coproduct of
`Canon.QuantumGroup.Hopf` does (`Uq.comul_mem_range_tensorVal_lusztigForm`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {A : Type*} [CommRing A] {k : Type*} [Field k] [Algebra A k] {q : kˣ}
variable {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The two summands `E_i ⊗ K_i⁻¹` and `1 ⊗ E_i` of the coproduct of `E_i` with the torus
inverted commute up to the factor `q_i²`. -/
theorem one_tmul_E_mul_E_tmul_K_neg (i : I) :
    ((1 : Uq k q R) ⊗ₜ[k] E k q R i) * (E k q R i ⊗ₜ[k] K k q R (-R.root i)) =
      (((q ^ C.d i : kˣ) : k) ^ 2) •
        ((E k q R i ⊗ₜ[k] K k q R (-R.root i)) * ((1 : Uq k q R) ⊗ₜ[k] E k q R i)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    K_neg_root_mul_E, TensorProduct.tmul_smul, smul_smul]
  have hk : ((q ^ C.d i : kˣ) : k) ^ 2 * (((q ^ C.d i)⁻¹ : kˣ) : k) ^ 2 = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  rw [hk, one_smul]

/-- The value `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i` of the coproduct with the torus inverted has all its
divided powers in the image of the tensor square of the integral form: they are
`∑ s, q_i ^ (s (n - s)) E_i^(s) ⊗ K_i^(-s) E_i^(n - s)`. -/
theorem dividedPower_comulInvE_mem (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (i : I) (n : ℕ) :
    haveI := isScalarTower A q R
    dividedPowerB (q ^ C.d i) (comulInvE k q R i) n ∈
      ((lusztigFormOver A q R).tensorVal (K := k)).range := by
  have := isScalarTower A q R
  by_cases hn : qFactorial (q ^ C.d i) n = 0
  · rw [dividedPower_of_qFactorial_eq_zero _ _ hn]
    exact Subalgebra.zero_mem _
  rw [dividedPower_eq_inv_smul, comulInvE,
    inv_qFactorial_smul_add_pow_of_qcomm (q ^ C.d i) (one_tmul_E_mul_E_tmul_K_neg i) n hn]
  refine Subalgebra.sum_mem _ fun s _ => ?_
  refine smul_mem_of_mem_range _ ?_ ?_
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast q (C.d i), ← zpow_natCast, ← zpow_mul]
    exact zpow_mem_range_algebraMap hq hq' _
  · refine Subalgebra.mul_mem _ ?_ ?_
    · rw [Algebra.TensorProduct.tmul_pow, TensorProduct.smul_tmul', ← dividedPower_eq_inv_smul]
      exact Subalgebra.tmul_mem_range_tensorVal _ (dividedPower_E_mem_lusztigForm i s)
        (pow_mem (K_mem_lusztigForm _) s)
    · rw [Algebra.TensorProduct.tmul_pow, one_pow, ← TensorProduct.tmul_smul,
        ← dividedPower_eq_inv_smul]
      exact Subalgebra.tmul_mem_range_tensorVal _ (one_mem _)
        (dividedPower_E_mem_lusztigForm i (n - s))

/-- The two summands `F_i ⊗ 1` and `K_i ⊗ F_i` of the coproduct of `F_i` with the torus inverted
commute up to the factor `q_i⁻²`. -/
theorem K_tmul_F_mul_F_tmul_one (i : I) :
    (K k q R (R.root i) ⊗ₜ[k] F k q R i) * (F k q R i ⊗ₜ[k] (1 : Uq k q R)) =
      ((((q ^ C.d i)⁻¹ : kˣ) : k) ^ 2) •
        ((F k q R i ⊗ₜ[k] (1 : Uq k q R)) * (K k q R (R.root i) ⊗ₜ[k] F k q R i)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    F_mul_K_root, TensorProduct.smul_tmul', smul_smul]
  have hk : (((q ^ C.d i)⁻¹ : kˣ) : k) ^ 2 * ((q ^ C.d i : kˣ) : k) ^ 2 = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rw [hk, one_smul]

/-- The value `F_i ⊗ 1 + K_i ⊗ F_i` of the coproduct with the torus inverted has all its divided
powers in the image of the tensor square of the integral form: they are
`∑ s, q_i ^ (-s (n - s)) F_i^(s) K_i^(n - s) ⊗ F_i^(n - s)`. -/
theorem dividedPower_comulInvF_mem (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (i : I) (n : ℕ) :
    haveI := isScalarTower A q R
    dividedPowerB (q ^ C.d i) (comulInvF k q R i) n ∈
      ((lusztigFormOver A q R).tensorVal (K := k)).range := by
  have := isScalarTower A q R
  by_cases hn : qFactorial (q ^ C.d i) n = 0
  · rw [dividedPower_of_qFactorial_eq_zero _ _ hn]
    exact Subalgebra.zero_mem _
  rw [← dividedPower_inv, dividedPower_eq_inv_smul, comulInvF,
    inv_qFactorial_smul_add_pow_of_qcomm (q ^ C.d i)⁻¹ (K_tmul_F_mul_F_tmul_one i) n
      (by rwa [qFactorial_inv])]
  refine Subalgebra.sum_mem _ fun s _ => ?_
  refine smul_mem_of_mem_range _ ?_ ?_
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast q (C.d i), ← zpow_neg, ← zpow_natCast,
      ← zpow_mul]
    exact zpow_mem_range_algebraMap hq hq' _
  · refine Subalgebra.mul_mem _ ?_ ?_
    · rw [Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.smul_tmul', qFactorial_inv,
        ← dividedPower_eq_inv_smul]
      exact Subalgebra.tmul_mem_range_tensorVal _ (dividedPower_F_mem_lusztigForm i s)
        (one_mem _)
    · rw [Algebra.TensorProduct.tmul_pow, ← TensorProduct.tmul_smul, qFactorial_inv,
        ← dividedPower_eq_inv_smul]
      exact Subalgebra.tmul_mem_range_tensorVal _ (pow_mem (K_mem_lusztigForm _) (n - s))
        (dividedPower_F_mem_lusztigForm i (n - s))

/-- **Closure of the integral form under the coproduct with the torus inverted.**  If `q` and
`q⁻¹` come from the coefficient ring `A`, the coproduct `Δ''` with `K_i` and `K_i⁻¹` exchanged
sends every member of Lusztig's integral form into the image of the tensor square of the
integral form over `A`. -/
theorem comulInv_mem_range_tensorVal_lusztigForm (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (x : lusztigFormOver A q R) :
    haveI := isScalarTower A q R
    comulInv k q R (x : Uq k q R) ∈ ((lusztigFormOver A q R).tensorVal (K := k)).range := by
  have := isScalarTower A q R
  have hle : lusztigFormOver A q R ≤
      ((lusztigFormOver A q R).tensorVal (K := k)).range.comap
        ((comulInv k q R).restrictScalars A) := by
    refine Algebra.adjoin_le ?_
    rintro g ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · change comulInv k q R _ ∈ ((lusztigFormOver A q R).tensorVal (K := k)).range
      rw [map_dividedPower, comulInv_E]
      exact dividedPower_comulInvE_mem hq hq' i n
    · change comulInv k q R _ ∈ ((lusztigFormOver A q R).tensorVal (K := k)).range
      rw [map_dividedPower, comulInv_F]
      exact dividedPower_comulInvF_mem hq hq' i n
    · change comulInv k q R _ ∈ ((lusztigFormOver A q R).tensorVal (K := k)).range
      rw [comulInv_K]
      exact comulK_mem μ
  exact hle x.2

end Uq

end QuantumGroup
