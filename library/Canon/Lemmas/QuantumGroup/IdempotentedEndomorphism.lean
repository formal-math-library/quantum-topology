/-
The idempotented quantum group: two products of four generators that differ.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedRankTwo

/-!
# Products of four generators of the idempotented quantum group

For two indices `i ≠ j` of a Cartan datum with `i · i = j · j = 2` and `i · j = -2`, as in the
affine datum `A₁⁽¹⁾`:

* `QuantumGroup.LusztigAlgebraB.theta_mul_four_ne`: `θ_i θ_j θ_j θ_i ≠ θ_j θ_i θ_i θ_j` in Lusztig's
  algebra `f`, seen by applying `_i r _j r _j r _i r`;
* `QuantumGroup.Udot.toTensor_divWord_pos_four`: the image of `E_i E_j E_k E_l 1_lam` in the tensor
  square of `f` is `θ_i θ_j θ_k θ_l ⊗ 1`;
* `QuantumGroup.Udot.divWord_pos_four_ne`: for a root datum the elements `E_i E_j E_j E_i 1_lam`
  and `E_j E_i E_i E_j 1_lam` of `U̇` are different.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- For `i ≠ j` with `i · i = j · j = 2` and `i · j = -2`, the monomials `θ_i θ_j θ_j θ_i` and
`θ_j θ_i θ_i θ_j` of Lusztig's algebra `f` are different: the operator `_i r _j r _j r _i r`
takes the values `(1 + q⁻²) (1 + q⁶)` and `q⁴ (1 + q⁻²)²` on them. -/
theorem theta_mul_four_ne {i j : I} (hij : i ≠ j) (hP : C.pairing i j = -2)
    (hP' : C.pairing j i = -2) (hii : C.pairing i i = 2) (hjj : C.pairing j j = 2) :
    theta C i * (theta C j * (theta C j * theta C i)) ≠
      theta C j * (theta C i * (theta C i * theta C j)) := by
  intro heq
  have h1 := congrArg (fun z => form C (der C i (der C j (der C j (der C i z)))) 1) heq
  simp only [der_theta_mul, der_theta, if_pos, if_neg hij, if_neg (Ne.symm hij), hP, hP', hii, hjj,
    map_add, map_smul, smul_zero, add_zero, zero_add, mul_zero, mul_one, smul_add,
    LinearMap.add_apply, LinearMap.smul_apply, form_one_one, der_one, neg_neg,
    smul_eq_mul] at h1
  have hx : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [zpow_neg, zpow_ofNat] at h1
  field_simp at h1
  have h2 : ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ^ 2 = 0 := by linear_combination h1
  exact LusztigFree.X_pow_ne_one (n := 4) (by norm_num)
    (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))

end LusztigAlgebraB

namespace Udot

open TensorRep UdotOver LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The image of `E_i E_j E_k E_l 1_lam` in the tensor square of Lusztig's algebra is
`θ_i θ_j θ_k θ_l ⊗ 1`. -/
theorem toTensor_divWord_pos_four (hα : ∀ i j, h i (α j) = C.cartan i j) (i j k l : I)
    (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), k, 1),
      ((1 : ℤˣ), l, 1)] = mu) :
    toTensor C α h hα lam
        (UdotOver.divWord C α h (RatFunc ℚ) indeterminate
          [(1, i, 1), (1, j, 1), (1, k, 1), (1, l, 1)] lam mu hw).1 =
      (theta C i * (theta C j * (theta C k * theta C l))) ⊗ₜ[RatFunc ℚ]
        (1 : LusztigAlgebraB C) := by
  have e : UdotOver.divWordFree C (RatFunc ℚ) indeterminate
      [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), k, 1), ((1 : ℤˣ), l, 1)] =
      UdotOver.word (RatFunc ℚ) ([i, j, k, l].map fun i => ((1 : ℤˣ), i)) := by
    simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]
  change toTensor C α h hα lam (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam _) = _
  rw [toTensor_mkFrom, e, rep_word_pos_vac]
  simp [LusztigFree.word, theta]

/-- For a root datum and `i ≠ j` with `i · i = j · j = 2` and `i · j = -2`, the elements
`E_i E_j E_j E_i 1_lam` and `E_j E_i E_i E_j 1_lam` of `U̇` are different: their images
`θ_i θ_j θ_j θ_i ⊗ 1` and `θ_j θ_i θ_i θ_j ⊗ 1` in the tensor square of `f` are separated by
Lusztig's form. -/
theorem divWord_pos_four_ne (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (hP : C.pairing i j = -2) (hP' : C.pairing j i = -2) (hii : C.pairing i i = 2)
    (hjj : C.pairing j j = 2) (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), j, 1),
      ((1 : ℤˣ), i, 1)] = mu)
    (hw' : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1),
      ((1 : ℤˣ), j, 1)] = mu) :
    UdotOver.divWord C α h (RatFunc ℚ) indeterminate
        [(1, i, 1), (1, j, 1), (1, j, 1), (1, i, 1)] lam mu hw ≠
      UdotOver.divWord C α h (RatFunc ℚ) indeterminate
        [(1, j, 1), (1, i, 1), (1, i, 1), (1, j, 1)] lam mu hw' := by
  intro heq
  have h1 := toTensor_divWord_pos_four C α h hα i j j i lam mu hw
  have h2 := toTensor_divWord_pos_four C α h hα j i i j lam mu hw'
  rw [heq, h2] at h1
  refine theta_mul_four_ne C hij hP hP' hii hjj (sub_eq_zero.1
    (eq_zero_of_form_eq_zero C fun y => ?_))
  have h3 := congrArg (fun m => tensorForm C m (y ⊗ₜ[RatFunc ℚ] 1)) h1
  simp only [tensorForm_tmul, form_one_one, mul_one] at h3
  rw [map_sub, LinearMap.sub_apply, h3, sub_self]

end Udot

end QuantumGroup
