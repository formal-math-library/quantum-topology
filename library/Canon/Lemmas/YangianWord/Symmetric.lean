/-
Recovering elementary symmetric functions from a product of transfer factors.
-/
import Canon.Lemmas.YangianWord.Chain

/-!
# Symmetric functions from transfer factors

Let `Q` be the monic polynomial with roots `z` and `R` the product of the transfer factors of the
`z`, the ratio of `Q (u - b)` to `Q (u + b)` at infinity.  The coefficient of `t ^ (k + 1)` of
`R * (Q (u + b)).reverse = (Q (u - b)).reverse` determines the `k`-th coefficient of `Q` from the
ones before it, since it occurs with the factor `2 b k`.

## Main declarations

* `YangianWord.rootPolynomial l`: the monic polynomial with roots `l`.
* `YangianWord.coeff_rootPolynomial_mem`: its coefficients lie in every subalgebra containing the
  coefficients of the product of transfer factors.
-/

noncomputable section

open PowerSeries (coeff)
open Finset (antidiagonal)

namespace YangianWord

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]

/-- The monic polynomial with a given list of roots. -/
def rootPolynomial (l : List A) : Polynomial A :=
  (l.map fun z => Polynomial.X - Polynomial.C z).prod

omit [Algebra K A] in
/-- The polynomial of roots is monic. -/
theorem monic_rootPolynomial (l : List A) : (rootPolynomial l).Monic := by
  simpa [rootPolynomial] using Polynomial.monic_multisetProd_X_sub_C (l : Multiset A)

omit [Algebra K A] in
/-- The translate of the polynomial of roots, reversed, as a product. -/
theorem coe_reverse_rootPolynomial_comp (l : List A) (c : A) :
    (((rootPolynomial l).comp (Polynomial.X + Polynomial.C c)).reverse : PowerSeries A)
      = (l.map fun z => 1 - PowerSeries.C (z - c) * PowerSeries.X).prod := by
  rw [rootPolynomial, Polynomial.list_prod_comp, List.map_map,
    show ((fun p : Polynomial A => p.comp (Polynomial.X + Polynomial.C c)) ∘
        fun z => Polynomial.X - Polynomial.C z)
      = (fun w => Polynomial.X - Polynomial.C w) ∘ fun z => z - c from funext fun z => by
        simp; ring,
    ← List.map_map, coe_reverse_prod_X_sub_C, List.map_map]
  rfl

omit [Algebra K A] in
/-- The transfer factors turn one translate into the other. -/
theorem prod_transfer_mul_reverse (l : List A) (b : A) :
    (l.map (transfer b)).prod
        * (((rootPolynomial l).comp (Polynomial.X + Polynomial.C b)).reverse : PowerSeries A)
      = (((rootPolynomial l).comp (Polynomial.X + Polynomial.C (-b))).reverse : PowerSeries A) := by
  rw [coe_reverse_rootPolynomial_comp, coe_reverse_rootPolynomial_comp, ← List.prod_map_mul]
  exact congrArg _ (List.map_congr_left fun z _ => by rw [transfer_mul, sub_neg_eq_add])

omit [Algebra K A] in
/-- A coefficient of a translate of a monic polynomial, counted from the top. -/
theorem coeff_reverse_comp_X_add_C {Q : Polynomial A} (hQ : Q.Monic) (c : A) {m : ℕ}
    (hm : m ≤ Q.natDegree) :
    coeff m ((Q.comp (Polynomial.X + Polynomial.C c)).reverse : PowerSeries A)
      = ∑ i ∈ Finset.range (m + 1),
          ((Q.natDegree - m + i).choose (Q.natDegree - m) : A)
            * Q.coeff (Q.natDegree - m + i) * c ^ i := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim _ _
  have hdeg : (Q.comp (Polynomial.X + Polynomial.C c)).natDegree = Q.natDegree := by
    rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero] <;> simp [hQ.leadingCoeff]
  rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hm,
    ← Polynomial.taylor_apply, Polynomial.taylor_coeff,
    Polynomial.eval_eq_sum_range' (n := m + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le Q _) (by omega))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.hasseDeriv_coeff, add_comm i]

/-- **The coefficients of the polynomial of roots come from the transfer factors.** -/
theorem coeff_rootPolynomial_mem [CharZero K] {T : Subalgebra K A} (l : List A) (d : K) (hd : d ≠ 0)
    (hT : ∀ n, coeff n (l.map (transfer (algebraMap K A d))).prod ∈ T) (j : ℕ) :
    (rootPolynomial l).coeff j ∈ T := by
  set Q := rootPolynomial l
  set b := algebraMap K A d
  set N := Q.natDegree
  have hQ : Q.Monic := monic_rootPolynomial l
  set S : A → ℕ → A := fun c m =>
    coeff m ((Q.comp (Polynomial.X + Polynomial.C c)).reverse : PowerSeries A)
  suffices H : ∀ k ≤ N, Q.coeff (N - k) ∈ T by
    rcases le_or_gt j N with h | h
    · simpa [Nat.sub_sub_self h] using H (N - j) (Nat.sub_le _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · rw [Nat.sub_zero, hQ.coeff_natDegree]; exact one_mem _
    have hcoef : ∀ m, m ≤ k → Q.coeff (N - m) ∈ T := fun m hm => ih m (by omega) (by omega)
    have hlow : ∀ c ∈ T, ∀ m ≤ k, S c m ∈ T := fun c hc m hm => by
      simp only [S, coeff_reverse_comp_X_add_C hQ c (show m ≤ N by omega)]
      refine sum_mem fun i hi => mul_mem (mul_mem (T.natCast_mem _) ?_) (pow_mem hc i)
      rw [Finset.mem_range] at hi
      rw [show N - m + i = N - (m - i) by omega]
      exact hcoef _ (by omega)
    have hmid : ∀ c ∈ T, S c (k + 1) - Q.coeff (N - (k + 1)) ∈ T := fun c hc => by
      simp only [S, show Q.natDegree = N from rfl, coeff_reverse_comp_X_add_C hQ c hk,
        Finset.sum_range_succ' _ (k + 1), add_zero,
        Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one, add_sub_cancel_right]
      refine sum_mem fun i hi => mul_mem (mul_mem (T.natCast_mem _) ?_) (pow_mem hc _)
      rw [Finset.mem_range] at hi
      rw [show N - (k + 1) + (i + 1) = N - (k - i) by omega]
      exact hcoef _ (by omega)
    have hhigh : ∀ c ∈ T,
        S c (k + 2) - S 0 (k + 2) - ((N - (k + 1) : ℕ) : A) * Q.coeff (N - (k + 1)) * c ∈ T := by
      intro c hc
      rcases le_or_gt (k + 2) N with h | h
      · have h0 : ∑ i ∈ Finset.range (k + 1), ((N - (k + 2) + (i + 1 + 1)).choose (N - (k + 2)) : A)
            * Q.coeff (N - (k + 2) + (i + 1 + 1)) * c ^ (i + 1 + 1) ∈ T := by
          refine sum_mem fun i hi => mul_mem (mul_mem (T.natCast_mem _) ?_) (pow_mem hc _)
          rw [Finset.mem_range] at hi
          rw [show N - (k + 2) + (i + 1 + 1) = N - (k - i) by omega]
          exact hcoef _ (by omega)
        convert h0 using 1
        simp only [S, coeff_reverse_comp_X_add_C hQ _ h, Finset.sum_range_succ' _ (k + 2),
          Finset.sum_range_succ' _ (k + 1), zero_add, pow_zero, pow_one, add_zero, mul_zero,
          zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero]
        rw [show N - (k + 2) + 1 = N - (k + 1) by omega,
          show (N - (k + 1)).choose (N - (k + 2)) = N - (k + 1) by
            rw [show N - (k + 1) = N - (k + 2) + 1 by omega, Nat.choose_succ_self_right]]
        ring
      · have hzero : ∀ c, S c (k + 2) = 0 := fun c => by
          rcases subsingleton_or_nontrivial A with hA | hA
          · exact Subsingleton.elim _ _
          simp only [S, Polynomial.coeff_coe]
          refine Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.reverse_natDegree_le _).trans_lt ?_)
          rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero] <;> simp [hQ.leadingCoeff]
          omega
        rw [hzero, hzero, show N - (k + 1) = 0 by omega]
        simp
    have hb : b ∈ T := T.algebraMap_mem d
    set R := (l.map (transfer b)).prod
    have heq : ∀ m, ∑ p ∈ antidiagonal m, coeff p.1 R * S b p.2 = S (-b) m := fun m => by
      rw [← PowerSeries.coeff_mul, prod_transfer_mul_reverse]
    have hR0 : coeff 0 R = 1 := by
      simp [R, map_list_prod, List.map_map, Function.comp_def,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hR1 : coeff 1 R = -2 * (N : A) * b := by
      have h1 := heq 1
      have hS : ∀ c, S c 1 = Q.coeff (N - 1) + (N : A) * c := fun c => by
        simp only [S, show Q.natDegree = N from rfl,
          coeff_reverse_comp_X_add_C hQ c (show 1 ≤ N by omega), Finset.sum_range_succ,
          Finset.sum_range_zero]
        rw [show N - 1 + 1 = N by omega,
          show N.choose (N - 1) = N by
            conv_lhs => rw [show N = N - 1 + 1 by omega, Nat.add_sub_cancel,
              Nat.choose_succ_self_right]
            omega, hQ.coeff_natDegree, add_zero, Nat.choose_self]
        simp
      have hS0 : S b 0 = 1 := by
        simp only [S, coeff_reverse_comp_X_add_C hQ b (Nat.zero_le _), Finset.sum_range_succ,
          Finset.sum_range_zero]
        simp [hQ.coeff_natDegree]
      rw [Finset.Nat.sum_antidiagonal_succ (n := 0), Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hR0, zero_add, hS, hS0, hS] at h1
      linear_combination h1
    have h2 := heq (k + 2)
    rw [Finset.Nat.sum_antidiagonal_succ (n := k + 1), Finset.Nat.sum_antidiagonal_succ (n := k),
      hR0, show (0 + 1 : ℕ) = 1 from rfl, hR1] at h2
    have hrest : ∑ p ∈ antidiagonal k, coeff (p.1 + 1 + 1) R * S b p.2 ∈ T :=
      sum_mem fun p hp => mul_mem (hT _)
        (hlow b hb _ (by have := Finset.mem_antidiagonal.1 hp; omega))
    have hN : (N : A) = ((N - (k + 1) : ℕ) : A) + ((k + 1 : ℕ) : A) := by
      rw [← Nat.cast_add]; congr 1; omega
    have key : (-2 * d * (k + 1 : ℕ) : K) • Q.coeff (N - (k + 1)) ∈ T := by
      have h3 : (-2 * d * (k + 1 : ℕ) : K) • Q.coeff (N - (k + 1))
          = (S (-b) (k + 2) - S 0 (k + 2) - ((N - (k + 1) : ℕ) : A) * Q.coeff (N - (k + 1)) * (-b))
            - (S b (k + 2) - S 0 (k + 2) - ((N - (k + 1) : ℕ) : A) * Q.coeff (N - (k + 1)) * b)
            - (∑ p ∈ antidiagonal k, coeff (p.1 + 1 + 1) R * S b p.2)
            + 2 * (N : A) * b * (S b (k + 1) - Q.coeff (N - (k + 1))) := by
        rw [Algebra.smul_def, map_mul, map_mul, map_neg, map_ofNat, map_natCast, hN]
        rw [hN] at h2
        linear_combination h2
      rw [h3]
      exact add_mem (sub_mem (sub_mem (hhigh _ (neg_mem hb)) (hhigh b hb)) hrest)
        (mul_mem (mul_mem (mul_mem (T.natCast_mem 2) (T.natCast_mem N)) hb) (hmid b hb))
    have hne : (-2 * d * (k + 1 : ℕ) : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) hd) (Nat.cast_ne_zero.2 k.succ_ne_zero)
    have := T.smul_mem key (-2 * d * (k + 1 : ℕ) : K)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

end YangianWord
