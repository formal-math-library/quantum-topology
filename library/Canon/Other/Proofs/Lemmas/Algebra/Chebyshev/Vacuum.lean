import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.OrderOfElement

/-!
# The polynomial that keeps the vacuum colour

For a unit `q` of order `2M + 1` or `2M + 2` in a field, the numbers `μ j = -(q^(j+1) + q^(-j-1))`
with `j < M` are distinct roots of `S_M - S_(M-1)`, resp. `S_M`. The product of the `X - μ j` over
`0 < j < M` is a combination of `S_0, …, S_(M-1)` in which `S_0` appears, and its value at `μ 0`
is not zero.

## Main results

* `Canon.ChebyshevVacuum.prod_eq_sub`
* `Canon.ChebyshevVacuum.exists_prod_eq_sum`
* `Canon.ChebyshevVacuum.eval_prod_ne_zero`
-/

noncomputable section

open Polynomial Finset

namespace Canon.ChebyshevVacuum

variable {K : Type*} [Field K] {q : Kˣ} {M : ℕ}

/-- The eigenvalue of a meridian on the colour `j`. -/
def eigenvalue (q : Kˣ) (j : ℕ) : K := -((q : K) ^ (j + 1) + ((q⁻¹ : Kˣ) : K) ^ (j + 1))

/-- The values of the Chebyshev polynomials at `-(x + x⁻¹)`. -/
theorem sub_mul_eval_S (x : Kˣ) (n : ℕ) :
    ((x : K) - ((x⁻¹ : Kˣ) : K)) * (Chebyshev.S K n).eval (-((x : K) + ((x⁻¹ : Kˣ) : K))) =
      (-1) ^ n * ((x : K) ^ (n + 1) - ((x⁻¹ : Kˣ) : K) ^ (n + 1)) := by
  set P : K := (x : K)
  set Q : K := ((x⁻¹ : Kˣ) : K)
  have hPQ : P * Q = 1 := x.mul_inv
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n h0 h1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, eval_sub,
      eval_mul, eval_X, mul_sub, mul_left_comm,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, h1, h0]
    linear_combination (norm := ring_nf) (-1) ^ n * (P ^ (n + 1) - Q ^ (n + 1)) * hPQ

variable (hq : orderOf q = 2 * M + 1 ∨ orderOf q = 2 * M + 2)
include hq

/-- A power of `q` below its order is not one. -/
lemma pow_ne_one {k : ℕ} (hk : k ≠ 0) (hk' : k ≤ 2 * M) : (q : K) ^ k ≠ 1 := fun h =>
  pow_ne_one_of_lt_orderOf hk (by omega) (Units.ext (by simpa using h) : q ^ k = 1)

/-- The eigenvalues of the colours below `M` are distinct. -/
theorem eigenvalue_injOn : Set.InjOn (eigenvalue q) (range M : Finset ℕ) := by
  suffices h : ∀ i j, i < j → j < M → eigenvalue q i ≠ eigenvalue q j by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | hlt | hlt
    exacts [absurd hij (h i j hlt hj), hlt, absurd hij.symm (h j i hlt hi)]
  intro i j hlt hj hij
  have hPQ : (q : K) * ((q⁻¹ : Kˣ) : K) = 1 := q.mul_inv
  have e1 : (q : K) ^ (i + 1) * ((q⁻¹ : Kˣ) : K) ^ (i + 1) = 1 := by
    rw [← mul_pow, hPQ, one_pow]
  have e2 : (q : K) ^ (j + 1) * ((q⁻¹ : Kˣ) : K) ^ (j + 1) = 1 := by
    rw [← mul_pow, hPQ, one_pow]
  simp only [eigenvalue, neg_inj] at hij
  have key : ((q : K) ^ (j + 1) - (q : K) ^ (i + 1)) *
      ((q : K) ^ (i + 1) * (q : K) ^ (j + 1) - 1) = 0 := by
    linear_combination -((q : K) ^ (i + 1) * (q : K) ^ (j + 1)) * hij -
      (q : K) ^ (i + 1) * e2 + (q : K) ^ (j + 1) * e1
  rcases mul_eq_zero.1 key with h | h
  · refine pow_ne_one hq (k := j - i) (by omega) (by omega) ?_
    rw [show j + 1 = j - i + (i + 1) by omega, pow_add] at h
    exact mul_right_cancel₀ (pow_ne_zero (i + 1) q.ne_zero)
      (show (q : K) ^ (j - i) * (q : K) ^ (i + 1) = 1 * (q : K) ^ (i + 1) by linear_combination h)
  · exact pow_ne_one hq (k := i + 1 + (j + 1)) (by omega) (by omega)
      (by rw [pow_add]; exact sub_eq_zero.1 h)

/-- The eigenvalues below `M` are the roots of `S_M - ε S_(M-1)`, with `ε` one for odd order and
zero for even order. -/
theorem prod_eq_sub (hM : 1 ≤ M) :
    ∏ j ∈ range M, (X - C (eigenvalue q j)) = Chebyshev.S K M -
      (if orderOf q = 2 * M + 1 then Chebyshev.S K (M - 1 : ℕ) else 0) := by
  classical
  obtain ⟨hmon, hdeg⟩ := chebyshevS_monic_and_natDegree K M
  obtain ⟨hmon', hdeg'⟩ := chebyshevS_monic_and_natDegree K (M - 1)
  set T := Chebyshev.S K M -
    (if orderOf q = 2 * M + 1 then Chebyshev.S K (M - 1 : ℕ) else 0)
  have hlt : (if orderOf q = 2 * M + 1 then Chebyshev.S K (M - 1 : ℕ) else 0).degree <
      (Chebyshev.S K M).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    split_ifs
    · rw [degree_eq_natDegree hmon'.ne_zero, hdeg']
      exact_mod_cast (by omega : M - 1 < M)
    · exact WithBot.bot_lt_coe _
  have hT : T.Monic := hmon.sub_of_left hlt
  have hTd : T.natDegree = M :=
    (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)).trans hdeg
  rw [← prod_image (f := fun t => X - C t) (eigenvalue_injOn hq)]
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hT
    (Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
      fun t ht => ?_) ?_).symm
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
    rw [Finset.mem_range] at hj
    set x : Kˣ := q ^ (j + 1)
    have hx : eigenvalue q j = -((x : K) + ((x⁻¹ : Kˣ) : K)) := by
      simp [eigenvalue, x, ← inv_pow]
    have hne : (x : K) - ((x⁻¹ : Kˣ) : K) ≠ 0 := fun h => by
      refine pow_ne_one hq (k := 2 * (j + 1)) (by omega) (by omega) ?_
      rw [mul_comm, pow_mul, sq]
      calc (q : K) ^ (j + 1) * (q : K) ^ (j + 1) = (x : K) * ((x⁻¹ : Kˣ) : K) := by
            rw [← sub_eq_zero.1 h]; simp [x]
        _ = 1 := x.mul_inv
    refine dvd_iff_isRoot.2 ((mul_eq_zero.1 ?_).resolve_left hne)
    rw [hx]
    show ((x : K) - ((x⁻¹ : Kˣ) : K)) * T.eval (-((x : K) + ((x⁻¹ : Kˣ) : K))) = 0
    have hord : (x : K) ^ orderOf q = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow,
        Units.val_one]
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have inv_of : ∀ a b : ℕ, (x : K) ^ (a + b) = 1 → ((x⁻¹ : Kˣ) : K) ^ b = (x : K) ^ a :=
      fun a b h => by
        rw [pow_add] at h
        calc ((x⁻¹ : Kˣ) : K) ^ b = (x : K) ^ a * (x : K) ^ b * ((x⁻¹ : Kˣ) : K) ^ b := by
              rw [h, one_mul]
          _ = (x : K) ^ a := by rw [mul_assoc, ← mul_pow, x.mul_inv, one_pow, mul_one]
    by_cases h : orderOf q = 2 * (m + 1) + 1
    · simp only [T, if_pos h, eval_sub, mul_sub, sub_mul_eval_S, Nat.add_sub_cancel]
      rw [h] at hord
      rw [inv_of (m + 1) (m + 1 + 1) (by rw [← hord]; ring_nf),
        inv_of (m + 1 + 1) (m + 1) (by rw [← hord]; ring_nf)]
      ring
    · simp only [T, if_neg h, sub_zero, sub_mul_eval_S]
      rw [hq.resolve_left h] at hord
      rw [inv_of (m + 1 + 1) (m + 1 + 1) (by rw [← hord]; ring_nf)]
      ring
  · rw [natDegree_finsetProd_X_sub_C_eq_card, card_image_of_injOn (eigenvalue_injOn hq), card_range,
      hTd]

/-- The product over the colours above the vacuum is a combination of the first `M` Chebyshev
polynomials in which the vacuum colour appears. -/
theorem exists_prod_eq_sum (hM : 1 ≤ M) :
    ∃ c : ℕ → K, c 0 ≠ 0 ∧ ∏ j ∈ Ico 1 M, (X - C (eigenvalue q j)) =
      ∑ k ∈ range M, C (c k) * Chebyshev.S K k := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  set d := eigenvalue q 0
  let s : ℕ → K := fun k => (Chebyshev.S K k).eval d
  -- the Christoffel–Darboux identity
  have hcd : ∀ n : ℕ, (X - C d) * ∑ k ∈ range (n + 1), C (s k) * Chebyshev.S K k =
      C (s n) * Chebyshev.S K (n + 1 : ℕ) - C (s (n + 1)) * Chebyshev.S K n := fun n => by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      have e : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      simp only [s, e, Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, map_sub, map_mul]
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
      ring
  set ε : K := if orderOf q = 2 * (m + 1) + 1 then 1 else 0
  have hψ : ∏ j ∈ range (m + 1), (X - C (eigenvalue q j)) =
      Chebyshev.S K (m + 1 : ℕ) - C ε * Chebyshev.S K m := by
    rw [prod_eq_sub hq hM]
    simp only [ε, Nat.add_sub_cancel]
    split_ifs <;> simp
  have hd : s (m + 1) = ε * s m := by
    have h := congrArg (Polynomial.eval d) hψ
    rw [eval_prod, prod_eq_zero (i := 0) (by simp) (by simp [d]), eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.1 h.symm
  have hne : X - C d ≠ 0 := X_sub_C_ne_zero d
  have hsum : ∑ k ∈ range (m + 1), C (s k) * Chebyshev.S K k =
      C (s m) * ∏ j ∈ Ico 1 (m + 1), (X - C (eigenvalue q j)) := by
    refine mul_left_cancel₀ hne ((hcd m).trans ?_)
    rw [hd, map_mul, show C (s m) * Chebyshev.S K (m + 1 : ℕ) - C ε * C (s m) * Chebyshev.S K m =
      C (s m) * (Chebyshev.S K (m + 1 : ℕ) - C ε * Chebyshev.S K m) by ring, ← hψ,
      range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega : 0 < m + 1)]
    ring
  have hsm : s m ≠ 0 := fun h0 => by
    have h1 := congrArg (Polynomial.coeff · m) hsum
    simp only [h0, map_zero, zero_mul, coeff_zero, finsetSum_coeff] at h1
    have hzero : ∀ k, k ≤ m → s k = 0 := by
      have h2 : s (m + 1) = 0 := by rw [hd, h0, mul_zero]
      have step : ∀ k, k ≤ m → s (m - k) = 0 ∧ s (m - k + 1) = 0 := fun k => by
        induction k with
        | zero => exact fun _ => ⟨h0, h2⟩
        | succ k ih =>
          intro hk
          obtain ⟨a, b⟩ := ih (by omega)
          obtain ⟨i, hi⟩ : ∃ i, m - k = i + 1 := ⟨m - k - 1, by omega⟩
          rw [hi] at a b
          rw [show m - (k + 1) = i by omega]
          refine ⟨?_, a⟩
          simp only [s] at a b ⊢
          rw [show ((i + 1 + 1 : ℕ) : ℤ) = (i : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
            eval_sub, eval_mul, eval_X, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
            a, mul_zero, zero_sub, neg_eq_zero] at b
          exact b
      intro k hk
      simpa [show m - (m - k) = k by omega] using (step (m - k) (by omega)).1
    simpa [s] using hzero 0 (by omega)
  refine ⟨fun k => s k / s m, by simp [s] at hsm ⊢; exact hsm, ?_⟩
  refine mul_left_cancel₀ (C_ne_zero.2 hsm) ?_
  rw [← hsum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hsm]

/-- The product over the colours above the vacuum does not vanish at the vacuum eigenvalue. -/
theorem eval_prod_ne_zero :
    (∏ j ∈ Ico 1 M, (X - C (eigenvalue q j))).eval (eigenvalue q 0) ≠ 0 := by
  rw [eval_prod, prod_ne_zero_iff]
  intro j hj
  rw [mem_Ico] at hj
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun h => absurd (eigenvalue_injOn hq (by simp; omega) (by simp; omega) h) (by omega)

end Canon.ChebyshevVacuum
