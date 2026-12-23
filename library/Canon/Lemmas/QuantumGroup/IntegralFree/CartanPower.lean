/-
The binomial elements of a power of `K` lie in the integral form of the Cartan part of rank one.
-/
import Canon.Lemmas.QuantumGroup.IntegralFree.CartanRankOne
import Canon.QuantumGroup.RestrictedWeight
import Mathlib.LinearAlgebra.Lagrange

/-!
# Binomial elements of a power of `K`

Let `v` be a unit of a field `k` which is not a root of unity, and `K`, `K'` mutually inverse
elements of a commutative `k`-algebra.  For a simple root of square length `2 d` the element `K_i`
of the quantum group is a `d`-th power `K ^ d`, and its binomial elements `[K ^ d; c choose t]` are
taken at `v ^ d`.  They are combinations of the elements `K ^ δ [K; 0 choose s]` with coefficients
in every subring that contains `v` and `v⁻¹`: up to a power of `K` they are polynomials in `K²`
whose values at the `v ^ (2 n)` lie in the subring, and Newton's interpolation formula expresses
such a polynomial by the `K ^ s [K; 0 choose s]`.

## Main results

* `QuantumGroup.KBinomial.aeval_sq_mem_binomSpan`: interpolation.
* `QuantumGroup.KBinomial.kBinom_pow_mem_binomSpan`: the elements `[K ^ d; c choose t]`.
-/

open Polynomial

namespace QuantumGroup.KBinomial

variable {k : Type*} [Field k]

/-- The polynomial whose value at `K²` is `K ^ (d t) [K ^ d; c choose t]`, at `v ^ d`. -/
noncomputable def powPoly (v : kˣ) (d : ℕ) (c : ℤ) : ℕ → k[X]
  | 0 => 1
  | t + 1 => powPoly v d c t * (C ((qInt (v ^ d) ((t : ℤ) + 1))⁻¹ *
      (((v ^ d : kˣ) : k) - ((v ^ d : kˣ) : k)⁻¹)⁻¹) *
        (C (((v ^ d : kˣ) : k) ^ (c - t)) * X ^ d - C (((v ^ d : kˣ) : k) ^ (-(c - t)))))

theorem natDegree_powPoly_le (v : kˣ) (d : ℕ) (c : ℤ) (t : ℕ) :
    (powPoly v d c t).natDegree ≤ d * t := by
  induction t with
  | zero => simp [powPoly]
  | succ t ih =>
    rw [powPoly, mul_add, mul_one]
    refine natDegree_mul_le_of_le ih ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le_of_le (m := d) (n := d) ?_ ?_).trans
      (max_self d).le)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le d)
    · rw [natDegree_C]
      exact Nat.zero_le d

theorem aeval_powPoly {H : Type*} [CommRing H] [Algebra k H] {K K' : H} (hKK' : K * K' = 1)
    (v : kˣ) (d : ℕ) (c : ℤ) (t : ℕ) :
    aeval (K ^ 2) (powPoly v d c t) = K ^ (d * t) * kBinom (v ^ d) (K ^ d) (K' ^ d) c t := by
  induction t with
  | zero => simp [powPoly, kBinom]
  | succ t ih =>
    have hd : K ^ d * K' ^ d = 1 := by rw [← mul_pow, hKK', one_pow]
    have h : aeval (K ^ 2) (C (((v ^ d : kˣ) : k) ^ (c - t)) * X ^ d -
        C (((v ^ d : kˣ) : k) ^ (-(c - t)))) =
        K ^ d *
          (((v ^ d : kˣ) : k) ^ (c - t) • K ^ d - ((v ^ d : kˣ) : k) ^ (-(c - t)) • K' ^ d) := by
      rw [map_sub, map_mul, aeval_C, map_pow, aeval_X, aeval_C, mul_sub, mul_smul_comm,
        mul_smul_comm, hd, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, ← pow_mul, ← pow_add, two_mul]
    rw [powPoly, map_mul, ih, map_mul, aeval_C, h, kBinom, kBracket, smul_smul,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_add, mul_one, pow_add]
    simp only [mul_smul_comm]
    congr 1
    ring

/-- The value at `v ^ (2 n)`. -/
theorem eval_powPoly {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {d : ℕ} (hd : d ≠ 0) (c : ℤ)
    (t n : ℕ) : (powPoly v d c t).eval ((v : k) ^ (2 * n)) =
      (v : k) ^ (n * (d * t)) * qBinomialInt (v ^ d) (n + c) t := by
  have hv' : ∀ n : ℕ, n ≠ 0 → (v ^ d) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]
    exact hv _ (Nat.mul_ne_zero hd hn)
  have h := kBinom_smul_eq (K := ((v : k) ^ n) ^ d) (K' := (((v : k) ^ n)⁻¹) ^ d) (x := (1 : k)) hv'
    (n : ℤ) (by rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_right_comm])
    (by rw [zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, pow_right_comm, inv_pow]) c t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one, prod_qInt_eq_ite hv'] at h
  rw [← coe_aeval_eq_eval, mul_comm 2 n, pow_mul,
    aeval_powPoly (mul_inv_cancel₀ (pow_ne_zero n v.ne_zero)), h, ← pow_mul]
  rfl

section Interpolation

variable {A H : Type*} [CommRing A] [CommRing H] [Algebra A k] [Algebra k H] [Algebra A H]
  [IsScalarTower A k H] {v : kˣ} {K K' : H} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
  (hvA : (v : k) ∈ (algebraMap A k).range) (hvA' : ((v⁻¹ : kˣ) : k) ∈ (algebraMap A k).range)
include hv hvA hvA'

theorem pow_mul_mem_binomSpan (hKK' : K * K' = 1) {x : H} (hx : x ∈ binomSpan A v K K') (n : ℕ) :
    K ^ n * x ∈ binomSpan A v K K' ∧ K' ^ n * x ∈ binomSpan A v K K' := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ⟨mul_mem_binomSpan hv hvA hvA' hKK' ih.1, mul_mem_binomSpan' hv hvA hvA' hKK' ih.2⟩

/-- **Interpolation.**  If the values of a polynomial at all `v ^ (2 n)` lie in the image of `A`,
its value at `K²` is a combination over `A` of the elements `K ^ δ [K; 0 choose t]`. -/
theorem aeval_sq_mem_binomSpan (hKK' : K * K' = 1) (P : k[X])
    (hP : ∀ n : ℕ, P.eval ((v : k) ^ (2 * n)) ∈ (algebraMap A k).range) :
    aeval (K ^ 2) P ∈ binomSpan A v K K' := by
  have key : ∀ j : ℕ, ∃ Q : k[X], Q.degree < j ∧
      (∀ n < j, Q.eval ((v : k) ^ (2 * n)) = P.eval ((v : k) ^ (2 * n))) ∧
      (∀ n : ℕ, Q.eval ((v : k) ^ (2 * n)) ∈ (algebraMap A k).range) ∧
      aeval (K ^ 2) Q ∈ binomSpan A v K K' := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp, by simp, fun n => by simp, by simp⟩
    | succ j ih =>
      obtain ⟨Q, h1, h2, h3, h4⟩ := ih
      have hB (n : ℕ) : (powPoly v 1 0 j).eval ((v : k) ^ (2 * n)) =
          (v : k) ^ (n * j) * qBinomial v n j := by
        rw [eval_powPoly hv one_ne_zero, one_mul, pow_one, add_zero, qBinomialInt,
          if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
      have hBA (n : ℕ) : (powPoly v 1 0 j).eval ((v : k) ^ (2 * n)) ∈ (algebraMap A k).range := by
        rw [hB]
        exact mul_mem (pow_mem hvA _) (qBinomial_mem _ v hvA hvA' n j)
      set e := (v : k) ^ (-((j * j : ℕ) : ℤ)) *
        (P.eval ((v : k) ^ (2 * j)) - Q.eval ((v : k) ^ (2 * j))) with he
      have heA : e ∈ (algebraMap A k).range :=
        mul_mem (zpow_mem_range hvA hvA' _) (sub_mem (hP j) (h3 j))
      refine ⟨Q + C e * powPoly v 1 0 j, ?_, fun n hn => ?_, fun n => ?_, ?_⟩
      · refine (degree_add_le _ _).trans_lt
          (max_lt (h1.trans (by exact_mod_cast j.lt_succ_self)) ?_)
        refine (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
          ((natDegree_powPoly_le v 1 0 j).trans (one_mul j).le))).trans_lt ?_
        exact_mod_cast j.lt_succ_self
      · rw [eval_add, eval_C_mul, hB]
        obtain hn | rfl := Nat.lt_succ_iff_lt_or_eq.1 hn
        · rw [qBinomial_eq_zero_of_lt v hn, mul_zero, mul_zero, add_zero, h2 n hn]
        · rw [qBinomial_self, mul_one, he, mul_right_comm, ← zpow_natCast (v : k) (n * n),
            ← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero, one_mul, add_sub_cancel]
      · rw [eval_add, eval_C_mul]
        exact add_mem (h3 n) (mul_mem heA (hBA n))
      · rw [map_add, map_mul, aeval_C, ← Algebra.smul_def, aeval_powPoly hKK', one_mul, pow_one,
          pow_one, pow_one]
        exact add_mem h4 (smul_mem_of_mem_range' _ heA (pow_mul_mem_binomSpan hv hvA hvA' hKK'
          (kBinom_zero_mem_binomSpan j) j).1)
  obtain ⟨Q, h1, h2, -, h4⟩ := key (P.natDegree + 1)
  have hinj : Function.Injective fun n : ℕ => (v : k) ^ (2 * n) := fun m n h => by
    by_contra hmn
    wlog hlt : m < n generalizing m n
    · exact this n m h.symm (Ne.symm hmn) (by omega)
    refine hv (2 * (n - m)) (by omega) (Units.ext ?_)
    refine mul_left_cancel₀ (pow_ne_zero (2 * m) v.ne_zero) ?_
    rw [Units.val_pow_eq_pow_val, ← pow_add, Units.val_one, mul_one, ← mul_add,
      Nat.add_sub_cancel' hlt.le]
    exact h.symm
  have hQ : Q = P := eq_of_degrees_lt_of_eval_index_eq (Finset.range (P.natDegree + 1))
    (v := fun n : ℕ => (v : k) ^ (2 * n)) hinj.injOn (by rwa [Finset.card_range])
    (by
      rw [Finset.card_range]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast P.natDegree.lt_succ_self))
    fun n hn => h2 n (Finset.mem_range.1 hn)
  exact hQ ▸ h4

/-- The binomial elements of a power `K ^ d`, taken at `v ^ d`, are combinations over `A` of the
elements `K ^ δ [K; 0 choose t]`. -/
theorem kBinom_pow_mem_binomSpan (hKK' : K * K' = 1) {d : ℕ} (hd : d ≠ 0) (c : ℤ) (t : ℕ) :
    kBinom (v ^ d) (K ^ d) (K' ^ d) c t ∈ binomSpan A v K K' := by
  have h := aeval_sq_mem_binomSpan (K := K) hv hvA hvA' hKK' (powPoly v d c t) fun n => by
    rw [eval_powPoly hv hd]
    refine mul_mem (pow_mem hvA _) ?_
    have h1 : ((v ^ d : kˣ) : k) ∈ (algebraMap A k).range := by
      rw [Units.val_pow_eq_pow_val]
      exact pow_mem hvA d
    have h2 : (((v ^ d)⁻¹ : kˣ) : k) ∈ (algebraMap A k).range := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem hvA' d
    rw [qBinomialInt]
    split_ifs
    · exact qBinomial_mem _ _ h1 h2 _ _
    · exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (qBinomial_mem _ _ h1 h2 _ _)
  have h' := (pow_mul_mem_binomSpan hv hvA hvA' hKK' h (d * t)).2
  rwa [aeval_powPoly hKK', ← mul_assoc, ← mul_pow, mul_comm K' K, hKK', one_pow, one_mul] at h'

end Interpolation

end QuantumGroup.KBinomial
