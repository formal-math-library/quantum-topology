/-
The terms of MacMahon's series, and its convergence for a matrix that is triangular modulo an
ideal.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.Matrix.MacMahon
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# MacMahon's series for matrices that are triangular modulo an ideal

`Matrix.symCoeff B a` is the sum over the integer matrices with row and column sums `a` of
products of multinomial coefficients and powers of the entries of `B`.  If the entries of `B`
outside an ideal `J` strictly lower a rank bounded by `m`, every such term with
`(m + 1) * D ≤ |a|` lies in `J ^ D`, so MacMahon's master theorem holds modulo `J ^ D`.

## Main results

* `Matrix.symCoeff_eq_sum_flows`
* `Matrix.flowTerm_mem_pow_of_rank`
* `Matrix.sum_flowTerm_mul_det_sub_one_mem`
-/

open MvPolynomial Finset

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrices of natural numbers all of whose row sums and column sums are given by `a`. -/
def flows (a : n →₀ ℕ) : Finset (n → n → ℕ) :=
  (Fintype.piFinset fun i => Finset.piAntidiag univ (a i)).filter fun M => ∀ j, ∑ i, M i j = a j

/-- The term of a matrix `M` of natural numbers in MacMahon's series of `B`. -/
def flowTerm (B : Matrix n n R) (M : n → n → ℕ) : R :=
  ∏ i, ((Nat.multinomial univ (M i) : R) * ∏ j, B i j ^ M i j)

/-- The matrices in `flows a` are those with row sums and column sums `a`. -/
theorem mem_flows {a : n →₀ ℕ} {M : n → n → ℕ} :
    M ∈ flows a ↔ (∀ i, ∑ j, M i j = a i) ∧ ∀ j, ∑ i, M i j = a j := by
  simp [flows, Fintype.mem_piFinset]

/-- `symCoeff B a` is the sum of the terms of the matrices with row and column sums `a`. -/
theorem symCoeff_eq_sum_flows (B : Matrix n n R) (a : n →₀ ℕ) :
    symCoeff B a = ∑ M ∈ flows a, flowTerm B M := by
  have h : ∏ i, B.toMvPolynomial i ^ a i =
      ∑ M ∈ Fintype.piFinset fun i => Finset.piAntidiag univ (a i),
        monomial (Finsupp.equivFunOnFinite.symm fun j => ∑ i, M i j) (flowTerm B M) := by
    rw [Finset.prod_congr rfl fun i _ => by
      rw [toMvPolynomial_eq_sum_C_mul_X, Finset.sum_pow_eq_sum_piAntidiag], Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have h1 : ∀ i, (Nat.multinomial univ (M i) : MvPolynomial n R) *
        ∏ j, (C (B i j) * X j) ^ M i j =
        C ((Nat.multinomial univ (M i) : R) * ∏ j, B i j ^ M i j) * ∏ j, X j ^ M i j := by
      intro i
      simp only [map_mul, map_natCast, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib,
        mul_assoc]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, ← map_prod, ← flowTerm,
      monomial_eq, Finsupp.prod_fintype _ _ fun j => by rw [pow_zero], Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [symCoeff, h, coeff_sum, flows, Finset.sum_filter]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [coeff_monomial]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff]

/-- If the entries of `B` outside an ideal `J` strictly lower a rank `rk ≤ m`, the term of a
matrix with equal row and column sums lies in `J ^ D` when the total is at least
`(m + 1) * D`. -/
theorem flowTerm_mem_pow_of_rank (J : Ideal R) (B : Matrix n n R) (rk : n → ℕ) {m : ℕ}
    (hm : ∀ i, rk i ≤ m) (hB : ∀ i j, B i j ∈ J ∨ rk j < rk i) {a : n →₀ ℕ} {M : n → n → ℕ}
    (hM : M ∈ flows a) {D : ℕ} (hD : (m + 1) * D ≤ Finsupp.degree a) :
    flowTerm B M ∈ J ^ D := by
  classical
  obtain ⟨hrow, hcol⟩ := mem_flows.mp hM
  set up : n × n → Prop := fun p => rk p.1 ≤ rk p.2 with hup
  set T := ∑ p ∈ univ.filter up, M p.1 p.2 with hT
  -- the entries that do not lower the rank carry at least the part `1 / (m + 1)` of the total
  have key : Finsupp.degree a ≤ (m + 1) * T := by
    have hR : ∑ p : n × n, M p.1 p.2 * rk p.2 = ∑ p : n × n, M p.1 p.2 * rk p.1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← Finset.sum_mul, hrow, hcol]
    have hdeg : Finsupp.degree a = ∑ p : n × n, M p.1 p.2 := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
      simp only [hrow]
    have hle : ∀ p : n × n, M p.1 p.2 + M p.1 p.2 * rk p.2 ≤
        M p.1 p.2 * rk p.1 + if up p then (m + 1) * M p.1 p.2 else 0 := by
      intro p
      split_ifs with hp
      · nlinarith [hm p.2, Nat.zero_le (M p.1 p.2 * rk p.1)]
      · nlinarith [Nat.lt_of_not_le hp]
    have h2 := Finset.sum_le_sum fun p (_ : p ∈ univ) => hle p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hdeg, hR, ← Finset.sum_filter,
      ← Finset.mul_sum, ← hT] at h2
    omega
  have hTD : D ≤ T := Nat.le_of_mul_le_mul_left (hD.trans key) (Nat.succ_pos m)
  have hmem : ∏ p ∈ univ.filter up, B p.1 p.2 ^ M p.1 p.2 ∈ J ^ T := by
    rw [hT, ← Finset.prod_pow_eq_pow_sum]
    refine Ideal.prod_mem_prod fun p hp => Ideal.pow_mem_pow ?_ _
    exact (hB p.1 p.2).resolve_right (not_lt.mpr (Finset.mem_filter.mp hp).2)
  have hall : ∏ i, ∏ j, B i j ^ M i j ∈ J ^ T := by
    rw [← Fintype.prod_prod_type (f := fun p : n × n => B p.1 p.2 ^ M p.1 p.2),
      ← Finset.prod_filter_mul_prod_filter_not univ up]
    exact Ideal.mul_mem_right _ _ hmem
  rw [flowTerm, Finset.prod_mul_distrib]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hTD hall)

/-- **MacMahon's master theorem for a matrix triangular modulo an ideal.** If the entries of `B`
outside `J` strictly lower a rank `rk ≤ m`, then for `(m + 1) * D + card n ≤ K` the sum of the
terms of total less than `K` is an inverse of `det (1 - B)` modulo `J ^ D`. -/
theorem sum_flowTerm_mul_det_sub_one_mem (J : Ideal R) (B : Matrix n n R) (rk : n → ℕ) {m : ℕ}
    (hm : ∀ i, rk i ≤ m) (hB : ∀ i j, B i j ∈ J ∨ rk j < rk i) {D K : ℕ}
    (hK : (m + 1) * D + Fintype.card n + 1 ≤ K) :
    (∑ a ∈ (Finsupp.finite_of_degree_lt K).toFinset, ∑ M ∈ flows a, flowTerm B M) *
        det (1 - B) - 1 ∈ J ^ D := by
  simp_rw [← symCoeff_eq_sum_flows]
  refine sum_symCoeff_mul_det_sub_one_mem_of_tail J B K D (by omega) fun a _ ha => ?_
  rw [symCoeff_eq_sum_flows]
  exact Ideal.sum_mem _ fun M hM => flowTerm_mem_pow_of_rank J B rk hm hB hM (by omega)

end Matrix
