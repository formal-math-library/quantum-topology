/-
Sums of shifted products over interpolation nodes.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination

/-!
# Sums of shifted products over interpolation nodes

For distinct nodes `v a`, `a ∈ s`, the sums of `∏ (v a - v z - d) / ∏ (v a - v z)` over `z ≠ a`,
weighted or not by a linear factor, are the next-to-leading coefficients of the polynomials
`∏ (X - v z ± d)`.  These are the identities behind the symmetrised relations of the Yangian.

## Main declarations

* `YangianWord.sum_prod_sub_div`: the sum of the ratios is the number of nodes.
* `YangianWord.sum_serre_div`: the Serre sum.
-/

noncomputable section

open Polynomial

namespace YangianWord

variable {F : Type*} [Field F] {α : Type*} [DecidableEq α] (v : α → F) (d : F)

/-- The product `∏ (X - v z + d)` over a finite set of nodes. -/
def shiftedNodal (s : Finset α) : F[X] := Lagrange.nodal s fun z => v z - d

/-- The top coefficients of the sum and difference of the two shifts of a nodal polynomial. -/
theorem shiftedNodal_coeff (s : Finset α) :
    (∀ k, s.card ≤ k + 1 → (shiftedNodal v d s + shiftedNodal v (-d) s
        - 2 * shiftedNodal v 0 s).coeff k = 0) ∧
    (∀ k, s.card = k + 2 → (shiftedNodal v d s + shiftedNodal v (-d) s
        - 2 * shiftedNodal v 0 s).coeff k = s.card * (s.card - 1) * d ^ 2) ∧
    (∀ k, s.card ≤ k → (shiftedNodal v d s - shiftedNodal v (-d) s).coeff k = 0) ∧
    (∀ k, s.card = k + 1 → (shiftedNodal v d s - shiftedNodal v (-d) s).coeff k
        = 2 * s.card * d) ∧
    (∀ k, s.card < k → (shiftedNodal v 0 s).coeff k = 0) ∧
      (shiftedNodal v 0 s).coeff s.card = 1 := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun k _ => by norm_num [shiftedNodal], fun k hk => by simp at hk,
      fun k _ => by simp [shiftedNodal], fun k hk => by simp at hk,
      fun k hk => ?_, by simp [shiftedNodal]⟩
    simp [shiftedNodal, coeff_one, Finset.card_empty ▸ hk |>.ne']
  | @insert z s hz ih =>
    obtain ⟨hs0, hs1, hd0, hd1, hn0, hn1⟩ := ih
    have hi : ∀ e, shiftedNodal v e (insert z s) = (X - C (v z - e)) * shiftedNodal v e s :=
      fun e => Lagrange.nodal_insert_eq_nodal hz
    set Qp := shiftedNodal v d s
    set Qm := shiftedNodal v (-d) s
    set Q := shiftedNodal v 0 s
    have hsum : shiftedNodal v d (insert z s) + shiftedNodal v (-d) (insert z s)
        - 2 * shiftedNodal v 0 (insert z s)
          = (X - C (v z)) * (Qp + Qm - 2 * Q) + C d * (Qp - Qm) := by
      rw [hi, hi, hi]; simp only [sub_zero, map_sub, map_neg]; ring
    have hdiff : shiftedNodal v d (insert z s) - shiftedNodal v (-d) (insert z s)
        = (X - C (v z)) * (Qp - Qm) + C d * (Qp + Qm - 2 * Q) + C (2 * d) * Q := by
      rw [hi, hi]; simp only [map_sub, map_neg, map_mul, map_ofNat]; ring
    have hnod : shiftedNodal v 0 (insert z s) = (X - C (v z)) * Q := by rw [hi, sub_zero]
    rw [Finset.card_insert_of_notMem hz, hsum, hdiff, hnod]
    simp only [sub_mul, coeff_sub, coeff_add, coeff_C_mul] at hs0 hs1 hd0 hd1 hn0 hn1 ⊢
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
    · rw [hs0 k (by omega), hd0 k (by omega)]
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul, coeff_sub, coeff_add, hs0 k (by omega)]; simp
    · rw [hs0 k (by omega), hd1 k (by omega)]
      cases k with
      | zero =>
        simp only [mul_coeff_zero, coeff_X_zero, zero_mul, zero_sub, mul_zero, neg_zero, zero_add]
        rw [show s.card = 1 by omega]; push_cast; ring
      | succ k =>
        rw [coeff_X_mul, coeff_sub, coeff_add, hs1 k (by omega)]; push_cast; ring
    · rw [hd0 k (by omega), hs0 k (by omega), hn0 k (by omega)]
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul, coeff_sub, hd0 k (by omega)]; simp
    · rw [hd0 k (by omega), hs0 k (by omega), show k = s.card by omega, hn1]
      cases hc : s.card with
      | zero => simp
      | succ m => rw [coeff_X_mul, coeff_sub, hd1 m hc, hc]; push_cast; ring
    · rw [hn0 k (by omega)]
      cases k with
      | zero => omega
      | succ k => rw [coeff_X_mul, hn0 k (by omega)]; simp
    · rw [coeff_X_mul, hn1, hn0 _ (Nat.lt_succ_self _)]; simp

/-- The value of a shifted nodal polynomial at a node. -/
theorem eval_shiftedNodal {s : Finset α} {a : α} (ha : a ∈ s) (e : F) :
    (shiftedNodal v e s).eval (v a) = e * ∏ z ∈ s.erase a, (v a - v z + e) := by
  rw [shiftedNodal, Lagrange.nodal, eval_prod, ← Finset.mul_prod_erase s _ ha]
  simp only [eval_sub, eval_X, eval_C]
  congr 1
  · ring
  · exact Finset.prod_congr rfl fun z _ => by ring

/-- The sum over the nodes of `∏ (v a - v z - d) / ∏ (v a - v z)` is their number. -/
theorem sum_prod_sub_div [CharZero F] (hd : d ≠ 0) {s : Finset α} (hv : Set.InjOn v s) :
    ∑ a ∈ s, (∏ z ∈ s.erase a, (v a - v z - d)) / ∏ z ∈ s.erase a, (v a - v z)
      = (s.card : F) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨hs0, -, hd0, hd1, -, -⟩ := shiftedNodal_coeff v d s
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  set P := shiftedNodal v (-d) s - shiftedNodal v 0 s
  have htwo : (2 : F[X]) * P = (shiftedNodal v d s + shiftedNodal v (-d) s
      - 2 * shiftedNodal v 0 s) - (shiftedNodal v d s - shiftedNodal v (-d) s) := by
    simp only [P]; ring
  have hco : ∀ k, (2 : F) * P.coeff k = ((2 : F[X]) * P).coeff k := fun k => by
    rw [← Polynomial.C_ofNat, coeff_C_mul]
  have hdeg : P.degree < s.card := (degree_lt_iff_coeff_zero _ _).2 fun k hk => by
    have := hco k
    rw [htwo, coeff_sub (shiftedNodal v d s + _ - _), hs0 k (by omega), hd0 k hk, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hlead : P.coeff n = -(s.card : F) * d := by
    have := hco n
    rw [htwo, coeff_sub (shiftedNodal v d s + _ - _), hs0 n (by omega), hd1 n hn] at this
    linear_combination this / 2
  have h := Lagrange.coeff_eq_sum hv hdeg
  rw [show s.card - 1 = n by omega, hlead] at h
  have hev : ∀ a ∈ s, P.eval (v a) = -d * ∏ z ∈ s.erase a, (v a - v z - d) := fun a ha => by
    rw [eval_sub, eval_shiftedNodal v ha, eval_shiftedNodal v ha, zero_mul, sub_zero]
    simp only [← sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun a ha => by rw [hev a ha, mul_div_assoc], ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (neg_ne_zero.2 hd) (h.symm.trans (by ring))

/-- The Serre sum over the nodes. -/
theorem sum_serre_div [CharZero F] (hd : d ≠ 0) (w c : F) {s : Finset α} (hv : Set.InjOn v s) :
    ∑ a ∈ s, ((v a - w - c) * ∏ z ∈ s.erase a, (v a - v z - d)
        - (v a - w + c) * ∏ z ∈ s.erase a, (v a - v z + d)) / ∏ z ∈ s.erase a, (v a - v z)
      = -(s.card : F) * ((s.card - 1) * d + 2 * c) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨hs0, hs1, hd0, hd1, -, -⟩ := shiftedNodal_coeff v d s
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  set S := shiftedNodal v d s + shiftedNodal v (-d) s - 2 * shiftedNodal v 0 s
  set D := shiftedNodal v d s - shiftedNodal v (-d) s
  set H := (X - C w) * S + C c * D
  have hXS : ∀ k, (X * S).coeff (k + 1) = S.coeff k := fun k => coeff_X_mul S k
  have hdeg : H.degree < s.card := (degree_lt_iff_coeff_zero _ _).2 fun k hk => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [H, sub_mul, coeff_add, coeff_sub, coeff_C_mul, hXS, hs0 k (by omega),
      hs0 (k + 1) (by omega), hd0 (k + 1) hk, mul_zero, sub_zero, add_zero]
  have hlead : H.coeff n = s.card * (s.card - 1) * d ^ 2 + c * (2 * s.card * d) := by
    simp only [H, sub_mul, coeff_add, coeff_sub, coeff_C_mul, hs0 n (by omega), hd1 n hn,
      mul_zero, sub_zero]
    cases n with
    | zero => simp [hn]
    | succ m => rw [hXS, hs1 m (by omega)]
  have h := Lagrange.coeff_eq_sum hv hdeg
  rw [show s.card - 1 = n by omega, hlead] at h
  have hev : ∀ a ∈ s, H.eval (v a) = -d * ((v a - w - c) * ∏ z ∈ s.erase a, (v a - v z - d)
      - (v a - w + c) * ∏ z ∈ s.erase a, (v a - v z + d)) := fun a ha => by
    simp only [H, S, D, eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_ofNat,
      eval_shiftedNodal v ha, zero_mul, mul_zero, sub_zero, ← sub_eq_add_neg]
    ring
  rw [Finset.sum_congr rfl fun a ha => by rw [hev a ha, mul_div_assoc], ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (neg_ne_zero.2 hd) (h.symm.trans (by ring))

end YangianWord
