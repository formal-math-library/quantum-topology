import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Raising
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Products of raising operators

The raising operators of one colour multiply as divided powers.

## Main statements

* `Canon.DividedPresentation.sum_choose_mul_choose`: the identity of binomial coefficients.
* `Canon.DividedPresentation.raising_raising`: the product rule.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace DividedPresentation

/-- The binomial identity behind the product of two divided powers that pass a third one. -/
theorem sum_choose_mul_choose (N : ℤ) {p q r : ℕ} (hr : r ≤ p + q) :
    ∑ t ∈ range (r + 1), (if t ≤ q then
      Ring.choose (N - p) t * Ring.choose (N + q - t) (r - t) * ((p + q - r).choose (q - t) : ℤ)
      else 0) = ((p + q).choose q : ℤ) * Ring.choose N r := by
  obtain ⟨J, hJ⟩ : ∃ J, p + q - r = J := ⟨_, rfl⟩
  rw [hJ]
  have hsplit : ∀ t ∈ range (r + 1), (if t ≤ q then
      Ring.choose (N - p) t * Ring.choose (N + q - t) (r - t) * (J.choose (q - t) : ℤ) else 0) =
      ∑ i ∈ range (r + 1), if t ≤ i ∧ i ≤ q then Ring.choose N (r - i) *
        (J.choose (q - i) : ℤ) * (Ring.choose (N - p) t * ((J - (q - i)).choose (i - t) : ℤ))
        else 0 := fun t ht => by
    have ht' := mem_range.1 ht
    split_ifs with htq
    swap
    · exact (sum_eq_zero fun i _ => if_neg fun h => htq (h.1.trans h.2)).symm
    rw [show N + q - t = ((q - t : ℕ) : ℤ) + N by omega,
      Ring.add_choose_eq _ (Commute.all _ _), mul_sum, sum_mul]
    refine Finset.sum_bij_ne_zero (fun jk _ _ => t + jk.1) (fun jk hjk _ => ?_)
      (fun a ha _ b hb _ e => ?_) (fun i hi h => ?_) fun jk hjk h => ?_
    · have := mem_antidiagonal.1 hjk
      exact mem_range.2 (by omega)
    · have := mem_antidiagonal.1 ha
      have := mem_antidiagonal.1 hb
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 h).1
      rw [if_pos ⟨h1, h2⟩] at h
      have hi' := mem_range.1 hi
      refine ⟨(i - t, r - i), mem_antidiagonal.2 (by omega), fun h0 => h ?_, by omega⟩
      refine Eq.trans ?_ h0
      have := Nat.choose_mul (n := J) (k := q - t) (s := q - i) (by omega)
      rw [show (q - t) - (q - i) = i - t by omega] at this
      rw [Ring.choose_natCast, ← Nat.choose_symm (show i - t ≤ q - t by omega),
        show q - t - (i - t) = q - i by omega]
      have := congrArg (Nat.cast : ℕ → ℤ) this
      push_cast at this
      linear_combination (-(Ring.choose N (r - i) * Ring.choose (N - p) t)) * this
    · have hjk' := mem_antidiagonal.1 hjk
      have hj : jk.1 ≤ q - t := by
        by_contra hlt
        apply h
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (not_le.1 hlt)]
        simp
      rw [if_pos ⟨by omega, by omega⟩, show r - (t + jk.1) = jk.2 by omega,
        show t + jk.1 - t = jk.1 by omega]
      have := Nat.choose_mul (n := J) (k := q - t) (s := q - (t + jk.1)) (by omega)
      rw [show (q - t) - (q - (t + jk.1)) = jk.1 by omega,
        show q - (t + jk.1) = q - t - jk.1 by omega, Nat.choose_symm hj] at this
      rw [Ring.choose_natCast, show q - (t + jk.1) = q - t - jk.1 by omega]
      have := congrArg (Nat.cast : ℕ → ℤ) this
      push_cast at this
      linear_combination (Ring.choose N jk.2 * Ring.choose (N - p) t) * this
  rw [sum_congr rfl hsplit, sum_comm]
  have hinner : ∀ i ∈ range (r + 1), (∑ t ∈ range (r + 1), if t ≤ i ∧ i ≤ q then
      Ring.choose N (r - i) * (J.choose (q - i) : ℤ) *
        (Ring.choose (N - p) t * ((J - (q - i)).choose (i - t) : ℤ)) else 0) =
      if i ≤ q then (r.choose i * J.choose (q - i) : ℕ) * Ring.choose N r else 0 := fun i hi => by
    have hi' := mem_range.1 hi
    split_ifs with hiq
    swap
    · exact sum_eq_zero fun t _ => if_neg fun h => hiq h.2
    simp only [hiq, and_true]
    rw [← sum_filter, show (range (r + 1)).filter (· ≤ i) = range (i + 1) by
      ext t; simp only [mem_filter, mem_range]; omega, ← mul_sum]
    rcases lt_or_ge J (q - i) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    have hv : ∑ t ∈ range (i + 1), Ring.choose (N - p) t * ((J - (q - i)).choose (i - t) : ℤ) =
        Ring.choose (N - (r - i : ℕ)) i := by
      rw [show N - (r - i : ℕ) = (N - p) + ((J - (q - i) : ℕ) : ℤ) by omega,
        Ring.add_choose_eq _ (Commute.all _ _), Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => Ring.choose (N - p) a * Ring.choose ((J - (q - i) : ℕ) : ℤ) b)]
      simp only [Ring.choose_natCast]
    rw [hv]
    have := Ring.choose_smul_choose N (show r - i ≤ r by omega)
    rw [show r - (r - i) = i by omega, Nat.choose_symm (show i ≤ r by omega), nsmul_eq_mul] at this
    push_cast
    linear_combination (-(J.choose (q - i) : ℤ)) * this
  rw [sum_congr rfl hinner]
  have hsum : ∑ i ∈ range (r + 1), (if i ≤ q then r.choose i * J.choose (q - i) else 0) =
      (p + q).choose q := by
    rw [show p + q = r + J by omega, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => r.choose a * J.choose b), ← sum_filter]
    refine sum_subset (fun i hi => ?_) fun i hi hi' => ?_
    · simp only [mem_filter, mem_range] at hi ⊢
      omega
    · simp only [mem_filter, mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (show r < i by omega), zero_mul]
  rw [← hsum, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The raising operators of one colour multiply as divided powers. -/
theorem raising_raising (l : I → ℤ) (i : I) (p q : ℕ) (u : DividedPresentation C R) :
    raising l i p (raising l i q u) = (p + q).choose q • raising l i (p + q) u := by
  classical
  induction u using induction_weightPiece with
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | piece ν u hu =>
    rw [weightPiece_eq_span] at hu
    induction hu using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, hu, hv, smul_add]
    | smul r u _ hu => simp only [map_smul, hu, smul_comm r]
    | mem v hv =>
      obtain ⟨w, -, rfl⟩ := hv
      clear ν
      induction w generalizing p q with
      | nil =>
        simp only [List.map_nil, List.prod_nil, raising_one]
        rcases eq_or_ne q 0 with rfl | hq
        · simp [raising_one]
        · simp [hq]
      | cons a w ih =>
        obtain ⟨j, n⟩ := a
        simp only [List.map_cons, List.prod_cons]
        dsimp only at ih
        have hu := prod_mem_weightPiece (C := C) (R := R) w
        generalize (w.map fun a => Finsupp.single a.1 a.2).sum = ν at hu
        generalize (w.map fun a => (x a.1 a.2 : DividedPresentation C R)).prod = u at hu ih
        rcases eq_or_ne j i with rfl | hji
        swap
        · rw [raising_x_mul_of_ne l hji, raising_x_mul_of_ne l hji, raising_x_mul_of_ne l hji, ih,
            mul_smul_comm]
        set N : ℤ := stringWeight C l j ν + p + q - n with hN
        have hL : raising l j p (raising l j q (x j n * u)) =
            ∑ t ∈ range (n + 1), ∑ s ∈ range (n + 1 - t), if t ≤ q ∧ s ≤ p then
              (Ring.choose (N - p) t * Ring.choose (N + q - t) s *
                ((p - s + (q - t)).choose (q - t) : ℤ)) •
                  (x j (n - t - s) * raising l j (p - s + (q - t)) u) else 0 := by
          rw [raising_x_mul_self l j n q hu, map_sum]
          refine (sum_congr rfl fun t ht => ?_).trans
            (sum_subset (range_subset_range.2 (by omega)) fun t ht ht' => ?_)
          · have ht' := mem_range.1 ht
            rw [map_zsmul]
            by_cases hqν : q - t ≤ ν j
            swap
            · rw [raising_eq_zero_of_lt l (not_le.1 hqν) hu, mul_zero, map_zero, smul_zero]
              refine (sum_eq_zero fun s _ => ?_).symm
              split_ifs with h
              · rw [raising_eq_zero_of_lt l (by omega) hu, mul_zero, smul_zero]
              · rfl
            have hmem := raising_mem_weightPiece l (μ := ν - Finsupp.single j (q - t))
              (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hqν)) hu
            rw [raising_x_mul_self l j (n - t) p hmem, smul_sum]
            refine (sum_congr rfl fun s hs => ?_).trans
              (sum_subset (range_subset_range.2 (by omega)) fun s hs hs' => ?_)
            · have hs' := mem_range.1 hs
              have hw : stringWeight C l j (ν - Finsupp.single j (q - t)) =
                  stringWeight C l j ν + 2 * (q - t : ℕ) := by
                conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hqν)]
                rw [stringWeight, stringWeight, Finsupp.sum_add_index' (fun _ => by simp)
                  fun _ b c => by push_cast; ring, Finsupp.sum_single_index (by simp), C.a_self]
                ring
              rw [if_pos ⟨by omega, by omega⟩, ih, mul_smul_comm, ← natCast_zsmul, smul_smul,
                smul_smul, hw]
              congr 1
              rw [show stringWeight C l j ν + q - n = N - p by omega,
                show stringWeight C l j ν + 2 * ((q - t : ℕ) : ℤ) + p - (n - t : ℕ) = N + q - t by
                  omega]
            · rw [mem_range] at hs hs'
              exact if_neg fun h => hs' (by omega)
          · rw [mem_range] at ht ht'
            exact sum_eq_zero fun s _ => if_neg fun h => ht' (by omega)
        rw [hL, ← sum_range_diag_flip, raising_x_mul_self l j n (p + q) hu, smul_sum]
        refine (sum_subset (range_subset_range.2 (by omega : min n (p + q) + 1 ≤ n + 1))
          fun r hr hr' => ?_).symm.trans (sum_congr rfl fun r hr => ?_)
        · rw [mem_range] at hr hr'
          exact sum_eq_zero fun t ht => if_neg fun h => hr' (by
            have := mem_range.1 ht
            omega)
        rw [← natCast_zsmul, smul_smul]
        have hrpq : r ≤ p + q := by have := mem_range.1 hr; omega
        rw [show stringWeight C l j ν + (p + q : ℕ) - n = N by omega,
          ← sum_choose_mul_choose N hrpq, sum_smul]
        refine sum_congr rfl fun t ht => ?_
        have ht' := mem_range.1 ht
        by_cases htq : t ≤ q
        swap
        · rw [if_neg fun h => htq h.1, if_neg htq, zero_smul]
        by_cases hsp : r - t ≤ p
        · rw [if_pos ⟨htq, hsp⟩, if_pos htq, show p - (r - t) + (q - t) = p + q - r by omega,
            show n - t - (r - t) = n - r by omega]
        · rw [if_neg fun h => hsp h.2, if_pos htq, Nat.choose_eq_zero_of_lt (n := p + q - r)
            (k := q - t) (by omega)]
          simp

end DividedPresentation

end Canon

end
