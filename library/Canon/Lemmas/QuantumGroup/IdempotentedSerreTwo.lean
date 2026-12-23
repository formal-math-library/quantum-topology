/-
Words of two and three letters `E` in the idempotented quantum group.
-/
import Canon.QuantumGroup.IdempotentedAlgebra
import Canon.Lemmas.QuantumGroup.IdempotentedForm
import Canon.Lemmas.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RatFuncInv

/-!
# Words of two and three letters in `U̇`

For two indices `i ≠ j` of a Cartan datum:

* `QuantumGroup.UdotOver.divWord_serre_two`: when `a_ij = -1` the quantum Serre relation has
  exponent two, `E_i E_i E_j 1_lam - [2]_i E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0`, and the same
  for the `F`s.
* `QuantumGroup.UdotOver.divWord_comm_of_cartan_eq_zero`: when `a_ij = 0` the relation has
  exponent one, `E_i E_j 1_lam = E_j E_i 1_lam`.
* `QuantumGroup.Udot.lof_divWord_mul_lof_divWord`: in the algebra `U̇` the product of the elements
  of two sequences with matching middle weight is the element of the concatenated sequence.
* `QuantumGroup.Udot.divWord_EE_ne`: for a root datum and `a_ij ≠ 0` the elements `E_i E_j 1_lam`
  and `E_j E_i 1_lam` of `U̇` are different.  Lusztig's form tells them apart:
  `(θ_i θ_j, θ_i θ_j) = (θ_i, θ_i) (θ_j, θ_j)` and
  `(θ_j θ_i, θ_i θ_j) = q^(-i·j) (θ_i, θ_i) (θ_j, θ_j)`.
* `QuantumGroup.Udot.divWord_iji_ne_zero`: for a root datum the element `E_i E_j E_i 1_lam` of
  `U̇` is not zero, since
  `(θ_i θ_j θ_i, θ_i θ_j θ_i) = (1 + q^(-(i·i + i·j + j·i))) (θ_i, θ_i)² (θ_j, θ_j)`.
* `QuantumGroup.Udot.divWord_serre_two_ne_zero`: for a root datum and `a_ij` neither `0` nor
  `-1`, the combination `E_i E_i E_j 1_lam - t E_i E_j E_i 1_lam + E_j E_i E_i 1_lam` is not zero
  for any scalar `t`: Lusztig's form on `θ_i θ_i θ_j`, `θ_i θ_j θ_i`, `θ_j θ_i θ_i` is computed
  and the combination is paired with the first two.
-/

namespace QuantumGroup

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The quantum Serre relation of exponent two in `U̇`: for `i ≠ j` with `a_ij = -1`,
`E_i E_i E_j 1_lam - [2]_i E_i E_j E_i 1_lam + E_j E_i E_i 1_lam = 0`, and the same for the
`F`s. -/
theorem divWord_serre_two (e : ℤˣ) {i j : I} (hij : i ≠ j) (ha : C.cartan i j = -1) (lam mu : X)
    (h₁ : lam + Udot.wtDiv α [(e, i, 1), (e, i, 1), (e, j, 1)] = mu)
    (h₂ : lam + Udot.wtDiv α [(e, i, 1), (e, j, 1), (e, i, 1)] = mu)
    (h₃ : lam + Udot.wtDiv α [(e, j, 1), (e, i, 1), (e, i, 1)] = mu) :
    divWord C α h k q [(e, i, 1), (e, i, 1), (e, j, 1)] lam mu h₁ -
        qInt (q ^ C.d i) 2 • divWord C α h k q [(e, i, 1), (e, j, 1), (e, i, 1)] lam mu h₂ +
      divWord C α h k q [(e, j, 1), (e, i, 1), (e, i, 1)] lam mu h₃ = 0 := by
  have hn : C.serreExp i j = 2 := by rw [CartanDatum.serreExp, ha]; rfl
  have hS := qSerre_mem_relIdeal C α h k q e hij lam
  rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hS
  have key : (1 : k) • divWord C α h k q [(e, i, 1), (e, i, 1), (e, j, 1)] lam mu h₁ +
      (-qInt (q ^ C.d i) 2) • divWord C α h k q [(e, i, 1), (e, j, 1), (e, i, 1)] lam mu h₂ +
      (1 : k) • divWord C α h k q [(e, j, 1), (e, i, 1), (e, i, 1)] lam mu h₃ = 0 := by
    have hw : ∀ t : Fin 3, lam + Udot.wtDiv α
        (![[(e, i, 1), (e, i, 1), (e, j, 1)], [(e, i, 1), (e, j, 1), (e, i, 1)],
          [(e, j, 1), (e, i, 1), (e, i, 1)]] t) = mu := by
      intro t
      fin_cases t
      · exact h₁
      · exact h₂
      · exact h₃
    have := sum_smul_divWord_eq_zero C α h k q (Finset.univ : Finset (Fin 3))
      ![1, -qInt (q ^ C.d i) 2, 1]
      ![[(e, i, 1), (e, i, 1), (e, j, 1)], [(e, i, 1), (e, j, 1), (e, i, 1)],
        [(e, j, 1), (e, i, 1), (e, i, 1)]] lam mu hw ?_
    · rw [Fin.sum_univ_three] at this
      exact this
    · rw [Fin.sum_univ_three]
      convert hS using 1
      simp [divWordFree, dividedPower_one, qBinomial_zero_right, qBinomial_self,
        qBinomial_one_right, pow_two, mul_assoc]
  rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg] at key
  exact key

/-- The quantum Serre relation of exponent one in `U̇`: for `i ≠ j` with `a_ij = 0`,
`E_i E_j 1_lam = E_j E_i 1_lam`, and the same for the `F`s. -/
theorem divWord_comm_of_cartan_eq_zero (e : ℤˣ) {i j : I} (hij : i ≠ j) (ha : C.cartan i j = 0)
    (lam mu : X) (h₁ : lam + Udot.wtDiv α [(e, i, 1), (e, j, 1)] = mu)
    (h₂ : lam + Udot.wtDiv α [(e, j, 1), (e, i, 1)] = mu) :
    divWord C α h k q [(e, i, 1), (e, j, 1)] lam mu h₁ =
      divWord C α h k q [(e, j, 1), (e, i, 1)] lam mu h₂ := by
  have hn : C.serreExp i j = 1 := by rw [CartanDatum.serreExp, ha]; rfl
  have hS := qSerre_mem_relIdeal C α h k q e hij lam
  rw [hn, qSerre, Finset.sum_range_succ, Finset.sum_range_one] at hS
  have key : (1 : k) • divWord C α h k q [(e, i, 1), (e, j, 1)] lam mu h₁ +
      (-1 : k) • divWord C α h k q [(e, j, 1), (e, i, 1)] lam mu h₂ = 0 := by
    have hw : ∀ t : Fin 2, lam + Udot.wtDiv α
        (![[(e, i, 1), (e, j, 1)], [(e, j, 1), (e, i, 1)]] t) = mu := by
      intro t
      fin_cases t
      · exact h₁
      · exact h₂
    have := sum_smul_divWord_eq_zero C α h k q (Finset.univ : Finset (Fin 2))
      ![1, -1] ![[(e, i, 1), (e, j, 1)], [(e, j, 1), (e, i, 1)]] lam mu hw ?_
    · rw [Fin.sum_univ_two] at this
      exact this
    · rw [Fin.sum_univ_two]
      convert hS using 1
      simp [divWordFree, dividedPower_one, qBinomial_zero_right, qBinomial_self]
  rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at key
  exact key

end UdotOver

namespace Udot

open LusztigFree

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- In the algebra `U̇`, the product of the elements `E_u 1_mu` and `E_v 1_lam` of two signed
sequences with divided powers, where `mu` is the left weight of `E_v 1_lam`, is the element
`E_(u ++ v) 1_lam` of the concatenated sequence. -/
theorem lof_divWord_mul_lof_divWord [DecidableEq X] (lam mu nu : X) (u v : List (ℤˣ × I × ℕ))
    (hu : mu + wtDiv α u = nu) (hv : lam + wtDiv α v = mu)
    (huv : lam + wtDiv α (u ++ v) = nu) :
    (DirectSum.lof (RatFunc ℚ) (X × X) (fun p : X × X => Hom C α h p.1 p.2) (mu, nu)
        (UdotOver.divWord C α h (RatFunc ℚ) indeterminate u mu nu hu) : Total C α h) *
      DirectSum.lof (RatFunc ℚ) (X × X) (fun p : X × X => Hom C α h p.1 p.2) (lam, mu)
        (UdotOver.divWord C α h (RatFunc ℚ) indeterminate v lam mu hv) =
      DirectSum.lof (RatFunc ℚ) (X × X) (fun p : X × X => Hom C α h p.1 p.2) (lam, nu)
        (UdotOver.divWord C α h (RatFunc ℚ) indeterminate (u ++ v) lam nu huv) :=
  (HomSum.mul_of_of_same (RatFunc ℚ) (comp C α h) lam mu nu _ _).trans
    (congrArg (DirectSum.lof (RatFunc ℚ) (X × X) (fun p : X × X => Hom C α h p.1 p.2) (lam, nu))
      (UdotOver.comp_divWord C α h (RatFunc ℚ) indeterminate lam mu nu u v hu hv huv))

/-- `(θ_i θ_j, θ_i θ_j) = (θ_i, θ_i) (θ_j, θ_j)` for `i ≠ j`, in the free algebra `'f`. -/
theorem form_word_pair_self {i j : I} (hij : i ≠ j) :
    LusztigFree.form C (LusztigFree.word [i, j]) (LusztigFree.word [i, j]) =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ := by
  classical
  rw [word_cons, word_cons, word_nil, form_ι_mul, der_ι_mul, if_pos rfl, der_ι_mul,
    if_neg (Ne.symm hij), der_one, mul_zero, smul_zero, add_zero, mul_zero, smul_zero, add_zero,
    form_ι_mul, der_ι_mul, if_pos rfl, der_one, mul_zero, smul_zero, add_zero, form_one, map_one,
    mul_one]

/-- `(θ_j θ_i, θ_i θ_j) = q^(-i·j) (θ_i, θ_i) (θ_j, θ_j)` for `i ≠ j`, in the free algebra
`'f`. -/
theorem form_word_pair_swap {i j : I} (hij : i ≠ j) :
    LusztigFree.form C (LusztigFree.word [j, i]) (LusztigFree.word [i, j]) =
      (RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i) *
        ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  classical
  rw [word_cons, word_cons, word_nil, word_cons, word_cons, word_nil, form_ι_mul, der_ι_mul,
    if_neg hij, zero_add, der_ι_mul, if_pos rfl, der_one, mul_zero, smul_zero, add_zero, map_smul,
    smul_eq_mul, form_ι_mul, der_ι_mul, if_pos rfl, der_one, mul_zero, smul_zero, add_zero,
    form_one, map_one, mul_one]
  ring

/-- For a root datum and two indices `i ≠ j` with `a_ij ≠ 0`, the elements `E_i E_j 1_lam` and
`E_j E_i 1_lam` of `U̇` are different. -/
theorem divWord_EE_ne (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (ha : C.cartan i j ≠ 0) (lam mu : X)
    (h₁ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = mu)
    (h₂ : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1)] lam mu h₁ ≠
      UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, j, 1), (1, i, 1)] lam mu h₂ := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  have hw₁ : lam + UdotOver.wt α ([i, j].map fun i => ((1 : ℤˣ), i)) = mu := by
    rw [← h₁]
    simp [wtDiv, UdotOver.wt]
  have hw₂ : lam + UdotOver.wt α ([j, i].map fun i => ((1 : ℤˣ), i)) = mu := by
    rw [← h₂]
    simp [wtDiv, UdotOver.wt]
  have e₁ : UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1)] lam mu h₁ =
      wordClass C α h lam mu ([i, j].map fun i => ((1 : ℤˣ), i)) hw₁ :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam)
      (by simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]))
  have e₂ : UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, j, 1), (1, i, 1)] lam mu h₂ =
      wordClass C α h lam mu ([j, i].map fun i => ((1 : ℤˣ), i)) hw₂ :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam)
      (by simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]))
  rw [e₁, e₂]
  intro hEq
  have v₁ := hB.restrict_pos lam mu [i, j] [i, j] hw₁ hw₁
  have v₂ := hB.restrict_pos lam mu [j, i] [i, j] hw₂ hw₁
  rw [← hEq, v₁, form_word_pair_self C hij, form_word_pair_swap C hij] at v₂
  have hc : (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (one_sub_sq_ne_zero C i)) (inv_ne_zero (one_sub_sq_ne_zero C j))
  have hp : C.pairing j i ≠ 0 := by
    rw [CartanDatum.pairing, ← C.symm i j]
    exact mul_ne_zero (Int.natCast_ne_zero.2 (C.d_pos i).ne') ha
  refine ratFunc_X_zpow_ne_one (n := -C.pairing j i) (neg_ne_zero.2 hp) ?_
  exact (mul_right_cancel₀ hc ((one_mul _).trans v₂)).symm

/-- `1 + q^n` is not zero in `ℚ(q)`, for every integer `n`. -/
theorem one_add_X_zpow_ne_zero (n : ℤ) : (1 : RatFunc ℚ) + RatFunc.X ^ n ≠ 0 := by
  intro h0
  have h1 : (RatFunc.X : RatFunc ℚ) ^ n = -1 := by linear_combination h0
  by_cases hn : n = 0
  · rw [hn, zpow_zero] at h1
    norm_num at h1
  · refine ratFunc_X_zpow_ne_one (n := 2 * n) (mul_ne_zero two_ne_zero hn) ?_
    rw [mul_comm, zpow_mul, h1]
    norm_num

/-- `(θ_i θ_j θ_i, θ_i θ_j θ_i) = (1 + q^(-(i·i + i·j + j·i))) (θ_i, θ_i)² (θ_j, θ_j)` for
`i ≠ j`, in the free algebra `'f`. -/
theorem form_word_iji {i j : I} (hij : i ≠ j) :
    LusztigFree.form C (LusztigFree.word [i, j, i]) (LusztigFree.word [i, j, i]) =
      (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i + -C.pairing i j + -C.pairing j i)) *
        (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
          (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  classical
  simp only [word_cons, word_nil, form_ι_mul, der_ι_mul, der_one, form_one, if_true,
    if_neg hij, if_neg (Ne.symm hij), map_add, map_smul, smul_eq_mul, mul_zero, smul_zero,
    add_zero, zero_add, map_one]
  rw [zpow_add₀ RatFunc.X_ne_zero, zpow_add₀ RatFunc.X_ne_zero]
  ring

/-- For a root datum and two indices `i ≠ j`, the element `E_i E_j E_i 1_lam` of `U̇` is not
zero: Lusztig's form pairs it with itself to
`(1 + q^(-(i·i + i·j + j·i))) (θ_i, θ_i)² (θ_j, θ_j)`, which is not zero. -/
theorem divWord_iji_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (lam mu : X)
    (h₁ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu) :
    UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1), (1, i, 1)] lam mu
      h₁ ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  have hw : lam + UdotOver.wt α ([i, j, i].map fun i => ((1 : ℤˣ), i)) = mu := by
    rw [← h₁]
    simp [wtDiv, UdotOver.wt]
  have e₁ : UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1), (1, i, 1)]
      lam mu h₁ = wordClass C α h lam mu ([i, j, i].map fun i => ((1 : ℤˣ), i)) hw :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam)
      (by simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]))
  rw [e₁]
  intro hEq
  have hEq' : wordClass C α h lam mu ([i, j, i].map fun i => ((1 : ℤˣ), i)) hw =
      (0 : Hom C α h lam mu) := hEq
  have v := hB.restrict_pos lam mu [i, j, i] [i, j, i] hw hw
  rw [hEq', form_word_iji C hij, map_zero] at v
  have hc : ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (one_sub_sq_ne_zero C i)))
      (inv_ne_zero (one_sub_sq_ne_zero C j))
  exact mul_ne_zero (one_add_X_zpow_ne_zero _) hc v.symm

/-- The values of Lusztig's form on `θ_i θ_i θ_j`, `θ_i θ_j θ_i`, `θ_j θ_i θ_i` against
`θ_i θ_i θ_j`, for `i ≠ j`. -/
theorem form_word_iij {i j : I} (hij : i ≠ j) :
    LusztigFree.form C (LusztigFree.word [i, i, j]) (LusztigFree.word [i, i, j]) =
        (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i)) *
          (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
            (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) ∧
      LusztigFree.form C (LusztigFree.word [i, j, i]) (LusztigFree.word [i, i, j]) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i) *
            (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i))) *
          (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
            (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) ∧
      LusztigFree.form C (LusztigFree.word [j, i, i]) (LusztigFree.word [i, i, j]) =
        (((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i)) ^ 2 *
            (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i))) *
          (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
            (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [word_cons, word_nil, form_ι_mul, der_ι_mul, der_one, form_one, if_true,
      if_neg hij, if_neg (Ne.symm hij), map_add, map_smul, smul_eq_mul, mul_zero, smul_zero,
      add_zero, zero_add, map_one]
    ring

/-- The values of Lusztig's form on `θ_i θ_i θ_j` and `θ_j θ_i θ_i` against `θ_i θ_j θ_i`, for
`i ≠ j`. -/
theorem form_word_iji_right {i j : I} (hij : i ≠ j) :
    LusztigFree.form C (LusztigFree.word [i, i, j]) (LusztigFree.word [i, j, i]) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) *
            (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i))) *
          (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
            (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) ∧
      LusztigFree.form C (LusztigFree.word [j, i, i]) (LusztigFree.word [i, j, i]) =
        ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing j i) *
            (1 + (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i))) *
          (((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
            (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹) := by
  classical
  refine ⟨?_, ?_⟩ <;>
  · simp only [word_cons, word_nil, form_ι_mul, der_ι_mul, der_one, form_one, if_true,
      if_neg hij, if_neg (Ne.symm hij), map_add, map_smul, smul_eq_mul, mul_zero, smul_zero,
      add_zero, zero_add, map_one]
    ring

/-- For a root datum and two indices `i ≠ j` with `a_ij` neither `0` nor `-1`, no quantum Serre
relation of exponent two holds in `U̇`: the combination
`E_i E_i E_j 1_lam - t E_i E_j E_i 1_lam + E_j E_i E_i 1_lam` is not zero for any scalar `t`.
Lusztig's form pairs it with `E_i E_i E_j 1_lam` and `E_i E_j E_i 1_lam` to multiples of
`1 - t b + b²` and `2 b (1 + a) - t (1 + a b²)`, where `a = q^(-i·i)` and `b = q^(-i·j)`; both
vanish only if `(b² - 1) (1 - a b²) = 0`, that is `a_ij = 0` or `a_ij = -1`. -/
theorem divWord_serre_two_ne_zero (hα : ∀ i j, h i (α j) = C.cartan i j) {i j : I} (hij : i ≠ j)
    (h0 : C.cartan i j ≠ 0) (h1 : C.cartan i j ≠ -1) (t : RatFunc ℚ) (lam mu : X)
    (h₁ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1)] = mu)
    (h₂ : lam + wtDiv α [((1 : ℤˣ), i, 1), ((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu)
    (h₃ : lam + wtDiv α [((1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = mu) :
    UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, i, 1), (1, j, 1)] lam mu h₁ -
        t • UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1), (1, i, 1)]
          lam mu h₂ +
      UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, j, 1), (1, i, 1), (1, i, 1)] lam mu
        h₃ ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_isLusztigForm C α h hα
  have hw₁ : lam + UdotOver.wt α ([i, i, j].map fun i => ((1 : ℤˣ), i)) = mu := by
    rw [← h₁]
    simp [wtDiv, UdotOver.wt]
  have hw₂ : lam + UdotOver.wt α ([i, j, i].map fun i => ((1 : ℤˣ), i)) = mu := by
    rw [← h₂]
    simp [wtDiv, UdotOver.wt]
  have hw₃ : lam + UdotOver.wt α ([j, i, i].map fun i => ((1 : ℤˣ), i)) = mu := by
    rw [← h₃]
    simp [wtDiv, UdotOver.wt]
  have e₁ : UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, i, 1), (1, j, 1)]
      lam mu h₁ = wordClass C α h lam mu ([i, i, j].map fun i => ((1 : ℤˣ), i)) hw₁ :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam)
      (by simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]))
  have e₂ : UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, i, 1), (1, j, 1), (1, i, 1)]
      lam mu h₂ = wordClass C α h lam mu ([i, j, i].map fun i => ((1 : ℤˣ), i)) hw₂ :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam)
      (by simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]))
  have e₃ : UdotOver.divWord C α h (RatFunc ℚ) indeterminate [(1, j, 1), (1, i, 1), (1, i, 1)]
      lam mu h₃ = wordClass C α h lam mu ([j, i, i].map fun i => ((1 : ℤˣ), i)) hw₃ :=
    Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam)
      (by simp [UdotOver.divWordFree, UdotOver.word, dividedPower_one]))
  rw [e₁, e₂, e₃]
  intro hEq
  have hEq' : (wordClass C α h lam mu ([i, i, j].map fun i => ((1 : ℤˣ), i)) hw₁ -
      t • wordClass C α h lam mu ([i, j, i].map fun i => ((1 : ℤˣ), i)) hw₂ +
      wordClass C α h lam mu ([j, i, i].map fun i => ((1 : ℤˣ), i)) hw₃ : Hom C α h lam mu) =
      0 := hEq
  obtain ⟨f11, f21, f31⟩ := form_word_iij C hij
  obtain ⟨f12, f32⟩ := form_word_iji_right C hij
  have f22 := form_word_iji C hij
  have p1 := congrArg (fun x => B lam mu x
    (wordClass C α h lam mu ([i, i, j].map fun i => ((1 : ℤˣ), i)) hw₁)) hEq'
  have p2 := congrArg (fun x => B lam mu x
    (wordClass C α h lam mu ([i, j, i].map fun i => ((1 : ℤˣ), i)) hw₂)) hEq'
  simp only [map_add, map_sub, map_smul, map_zero, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at p1 p2
  rw [hB.restrict_pos lam mu [i, i, j] [i, i, j] hw₁ hw₁,
    hB.restrict_pos lam mu [i, j, i] [i, i, j] hw₂ hw₁,
    hB.restrict_pos lam mu [j, i, i] [i, i, j] hw₃ hw₁, f11, f21, f31] at p1
  rw [hB.restrict_pos lam mu [i, i, j] [i, j, i] hw₁ hw₂,
    hB.restrict_pos lam mu [i, j, i] [i, j, i] hw₂ hw₂,
    hB.restrict_pos lam mu [j, i, i] [i, j, i] hw₃ hw₂, f12, f22, f32] at p2
  rw [← show C.pairing i j = C.pairing j i from C.symm i j] at p1 p2
  rw [zpow_add₀ RatFunc.X_ne_zero, zpow_add₀ RatFunc.X_ne_zero] at p2
  set a : RatFunc ℚ := RatFunc.X ^ (-C.pairing i i) with ha
  set b : RatFunc ℚ := RatFunc.X ^ (-C.pairing i j) with hb
  set K : RatFunc ℚ := ((1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) ^ 2 *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ 2)⁻¹ with hK
  have hK0 : K ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (one_sub_sq_ne_zero C i)))
      (inv_ne_zero (one_sub_sq_ne_zero C j))
  have ha0 : 1 + a ≠ 0 := one_add_X_zpow_ne_zero _
  have q1 : 1 - t * b + b ^ 2 = 0 := by
    have : (1 + a) * K * (1 - t * b + b ^ 2) = 0 := by linear_combination p1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero ha0 hK0)
  have q2 : 2 * b * (1 + a) - t * (1 + a * b ^ 2) = 0 := by
    have : K * (2 * b * (1 + a) - t * (1 + a * b ^ 2)) = 0 := by linear_combination p2
    exact (mul_eq_zero.1 this).resolve_left hK0
  have q3 : (b ^ 2 - 1) * (1 - a * b ^ 2) = 0 := by
    linear_combination b * q2 - (1 + a * b ^ 2) * q1
  have hd : (C.d i : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (C.d_pos i).ne'
  rcases mul_eq_zero.1 q3 with q4 | q4
  · have hb2 : (RatFunc.X : RatFunc ℚ) ^ (2 * -C.pairing i j) = 1 := by
      rw [mul_comm, zpow_mul, ← hb, zpow_ofNat]
      linear_combination q4
    have hp : 2 * -C.pairing i j ≠ 0 := by
      rw [CartanDatum.pairing]
      exact mul_ne_zero two_ne_zero (neg_ne_zero.2 (mul_ne_zero hd h0))
    exact ratFunc_X_zpow_ne_one hp hb2
  · have hab : (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i i + 2 * -C.pairing i j) = 1 := by
      rw [zpow_add₀ RatFunc.X_ne_zero, mul_comm 2, zpow_mul, ← ha, ← hb, zpow_ofNat]
      linear_combination -q4
    have hp : -C.pairing i i + 2 * -C.pairing i j ≠ 0 := by
      rw [CartanDatum.pairing, CartanDatum.pairing, C.cartan_diag]
      intro h2
      have h3 : 2 * ((C.d i : ℤ) * (C.cartan i j + 1)) = 0 := by linear_combination -h2
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left two_ne_zero) with h4 | h4
      · exact hd h4
      · exact h1 (by linarith)
    exact ratFunc_X_zpow_ne_one hp hab
