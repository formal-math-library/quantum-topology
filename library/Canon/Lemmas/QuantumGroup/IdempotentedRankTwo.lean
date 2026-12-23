/-
The idempotented quantum group in rank two: non-commuting generators and the quantum Serre
relations in divided powers.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedFormValues
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.BraidEltConj

/-!
# Two generators of the idempotented quantum group

For two indices `i ≠ j` of a Cartan datum:

* `QuantumGroup.AUdotOver.serre_relation_dividedPower`: the quantum Serre relations of the integral
  form in divided powers, `∑_l (-1)^l E_i^(n-l) E_j E_i^(l) 1_lam = 0` with `n = 1 - a_ij`;
* `QuantumGroup.Udot.toTensor_divWord_pos_pos`: the image of `E_i E_j 1_lam` in the tensor square of
  Lusztig's algebra `f` is `θ_i θ_j ⊗ 1`;
* `QuantumGroup.Udot.divWord_pos_pos_ne`: for a root datum and `a_ij ≠ 0` the elements
  `E_i E_j 1_lam` and `E_j E_i 1_lam` are different, since Lusztig's form separates `θ_i θ_j` and
  `θ_j θ_i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace AUdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The quantum Serre relations of `AU̇` in divided powers: for `i ≠ j` and `n = 1 - a i j`,
`∑_l (-1)^l E_i^(n-l) E_j E_i^(l) 1_lam = 0`, and the same for the `F`s, provided `q_i` is not
a root of unity. -/
theorem serre_relation_dividedPower (e : ℤˣ) {i j : I} (hij : i ≠ j)
    (hq : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (lam mu : X)
    (hw : ∀ l : Fin (C.serreExp i j + 1),
      lam + Udot.wtDiv α [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu) :
    ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
      divWord C α h k q [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu
        (hw l) = 0 := by
  apply val_injective C α h k q lam mu
  rw [map_sum, map_zero]
  have key := UdotOver.sum_smul_divWord_eq_zero C α h k q Finset.univ
    (fun l : Fin (C.serreExp i j + 1) => (-1 : k) ^ (l : ℕ))
    (fun l : Fin (C.serreExp i j + 1) =>
      [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))]) lam mu hw ?_
  · rw [← key]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, val_divWord]
    rcases Nat.even_or_odd (l : ℕ) with hl | hl
    · rw [hl.neg_one_pow, hl.neg_one_pow, one_smul, one_smul]
    · rw [hl.neg_one_pow, hl.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]
  · have hS := UdotOver.qSerre_mem_relIdeal C α h k q e hij lam
    rw [qSerre_eq_qFactorial_smul hq, ← Fin.sum_univ_eq_sum_range
      (fun l => (-1 : k) ^ l • (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i))
        (C.serreExp i j - l) * FreeAlgebra.ι k (e, j) *
          dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) l))] at hS
    have hS' := Submodule.smul_mem (UdotOver.relIdeal C α h k q lam)
      (algebraMap k (FreeAlgebra k (ℤˣ × I)) (qFactorial (q ^ C.d i) (C.serreExp i j))⁻¹) hS
    rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ (KBinomial.qFactorial_ne_zero hq _), one_smul]
      at hS'
    convert hS' using 3 with l
    simp [UdotOver.divWordFree, dividedPower_one, mul_assoc]

end AUdotOver

namespace Udot

open TensorRep UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The image of `E_i E_j 1_lam` in the tensor square of Lusztig's algebra is `θ_i θ_j ⊗ 1`. -/
theorem toTensor_divWord_pos_pos (hα : ∀ i j, h i (α j) = C.cartan i j) (i j : I) (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = mu) :
    toTensor C α h hα lam
        (UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1)] lam mu hw).1 =
      (theta C i * theta C j) ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C) := by
  have e : UdotOver.divWordFree C (RatFunc ℚ) indeterminate
      [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] =
      UdotOver.word (RatFunc ℚ) ([i, j].map fun i => ((1 : ℤˣ), i)) := by
    simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]
  change toTensor C α h hα lam (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam _) = _
  rw [toTensor_mkFrom, e, rep_word_pos_vac]
  simp [LusztigFree.word, theta]

/-- For a root datum and `i ≠ j` with `a_ij ≠ 0`, the elements `E_i E_j 1_lam` and `E_j E_i 1_lam`
of `U̇` are different: Lusztig's form separates `θ_i θ_j` and `θ_j θ_i`. -/
theorem divWord_pos_pos_ne (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (ha : C.cartan i j ≠ 0) (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = mu)
    (hw' : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1)] lam mu hw ≠
      UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, j, 1), (1, i, 1)] lam mu hw' := by
  classical
  intro heq
  have h1 := toTensor_divWord_pos_pos C α h hα i j lam mu hw
  have h2 := toTensor_divWord_pos_pos C α h hα j i lam mu hw'
  rw [heq, h2] at h1
  have h3 := congrArg (fun m => tensorForm C m ((theta C i * theta C j) ⊗ₜ[RatFunc ℚ] 1)) h1
  simp only [tensorForm_tmul, form_one_one, mul_one] at h3
  rw [form_theta_mul, form_theta_mul, der_theta_mul, der_theta_mul, der_theta, der_theta,
    if_pos rfl, if_pos rfl, if_neg hij, if_neg (Ne.symm hij), mul_zero, smul_zero, add_zero,
    zero_add, mul_one, map_smul, smul_eq_mul, form_theta_theta, form_theta_theta] at h3
  have hi := LusztigFree.one_sub_sq_ne_zero C i
  have hj := LusztigFree.one_sub_sq_ne_zero C j
  have h4 : (RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i) = 1 := by
    field_simp at h3
    exact h3
  have h5 : -C.pairing j i = 0 := by
    refine ratFuncX_zpow_eq_one (F := ℚ) _ (Units.ext ?_)
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, h4, Units.val_one]
  have h6 : (C.d i : ℤ) * C.cartan i j = 0 := by
    rw [C.symm i j]
    exact neg_eq_zero.1 h5
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact (C.d_pos i).ne' (by exact_mod_cast h7)
  · exact ha h7

end Udot

end QuantumGroup
