import Canon.Lemmas.TorusLinkHomology.DyckSweep
import Mathlib.Data.Nat.Choose.Basic

/-!
# The weight of a Dyck set in the sweep of Hogancamp and Mellit

The product of the weights `RationalDyck.stepWeight` of all levels of a Dyck set `S` is brought
into the shape of the summands of Mellit's formula: a factor `q * t ^ (-ℓ)` for every lattice point
strictly below the path and a factor `1 + a * t ^ (-ℓ)` for every outer vertex, where `ℓ` is the
number of vertical steps crossed by the line through the point. The powers of `t` at the outer
vertices cancel against those at the inner vertices: if `L` is the number of ones of the state,
an outer vertex lowers `L` by one and has `ℓ = L - 1`, an inner vertex raises it by one and has
`ℓ = L`, so that `t ^ (L * (L - 1) / 2)` is a potential for the two kinds of factors.

## Main results

* `RationalDyck.ell_eq_card`: the number `ell` as the number of elements of a set.
* `RationalDyck.prod_stepWeight_eq`: the product of the weights of all levels.
-/

noncomputable section

namespace RationalDyck

open HogancampMellit

/-- The number of ones in a window is the number of its levels that are in the set while their
shift is not. -/
theorem count_true_window (d len : ℕ) (S : Finset ℕ) (k : ℕ) :
    (window d len S k).count true =
      ((Finset.Ioc k (k + len)).filter fun i => i ∈ S ∧ i + d ∉ S).card := by
  induction len with
  | zero => simp [window]
  | succ len ih =>
    rw [window_succ', List.count_append, ih, Finset.card_filter, Finset.card_filter,
      ← Nat.add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right k len), Nat.add_comm]
    congr 1
    by_cases h1 : k + len + 1 ∈ S
    · by_cases h2 : k + len + 1 + d ∈ S
      · rw [digit_eq_false h1 h2, if_neg (fun h => h.2 h2)]
        rfl
      · rw [digit_eq_true h1 h2, if_pos ⟨h1, h2⟩]
        rfl
    · rw [digit_of_notMem h1, if_neg (fun h => h1 h.1)]
      rfl

/-- The number `ell` at the level `j` is the number of the levels strictly between `j` and
`j + m` that are in the set while their shift by `n` is not. -/
theorem ell_eq_card {m n : ℕ} (hm : 0 < m) (S : Finset ℕ) (j : ℕ) :
    ell m n S j = ((Finset.Ioo j (j + m)).filter fun i => i ∈ S ∧ i + n ∉ S).card := by
  rw [ell, count_true_window]
  congr 2
  ext i
  rw [Finset.mem_Ioc, Finset.mem_Ioo]
  omega

/-- The normalised weight of the level `j` in the sweep over a Dyck set `S`: a factor
`q * t ^ (-ℓ)` if `j + m + n` is in `S` (a lattice point strictly below the path) and a factor
`1 + a * t ^ (-ℓ)` if `j` is in `S` and `j + m`, `j + n` are not (an outer vertex), where
`ℓ = ell m n S j`. -/
def normWeight (m n : ℕ) (S : Finset ℕ) (j : ℕ) : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  (if j + m + n ∈ S then q * t⁻¹ ^ ell m n S j else 1) *
    if j ∈ S ∧ j + m ∉ S ∧ j + n ∉ S then 1 + a * t⁻¹ ^ ell m n S j else 1

/-- The weight of a level and its normalised weight differ by the change of the potential
`t ^ (L * (L - 1) / 2)`, where `L` is the number of ones of the state. -/
theorem stepWeight_mul_pow {m n : ℕ} (hm : 0 < m) {S : Finset ℕ} (hS : IsDyckSet m n S) (k : ℕ) :
    stepWeight m n S (k + 1) * t ^ ((window n m S (k + 1)).count true).choose 2 =
      normWeight m n S (k + 1) * t ^ ((window n m S k).count true).choose 2 := by
  have ht := t_ne_zero
  have hell : ell m n S (k + 1) = (window n (m - 1) S (k + 1)).count true := rfl
  have hch : ∀ c : ℕ, (c + 1).choose 2 = c.choose 2 + c := by
    intro c
    rw [Nat.choose_succ_succ' c 1, Nat.choose_one_right, Nat.add_comm]
  have hinv : ∀ c : ℕ, t⁻¹ ^ c * t ^ c = 1 := by
    intro c
    rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
  rw [window_pred hm S k, window_pred' hm S (k + 1), List.count_append, List.count_append,
    stepWeight, normWeight, hell]
  by_cases hj : k + 1 ∈ S
  · by_cases hjm : k + 1 + m ∈ S
    · by_cases hjn : k + 1 + n ∈ S
      · by_cases hc : k + 1 + m + n ∈ S
        · rw [digit_eq_false hj hjn, digit_eq_false hjm hc, if_pos hj, if_pos hjm, if_pos hjn,
            if_pos hc, if_pos hc, if_neg (fun h => h.2.1 hjm)]
          simp
        · rw [digit_eq_false hj hjn, digit_eq_true hjm hc, if_pos hj, if_pos hjm, if_pos hjn,
            if_neg hc, if_neg hc, if_neg (fun h => h.2.1 hjm)]
          simp only [Option.toList_some, List.count_singleton_self, List.count_cons_of_ne,
            List.count_nil, Nat.add_zero, one_mul, ne_eq, Bool.false_eq_true,
            not_false_eq_true]
          rw [Nat.add_comm 1, hch, pow_add, mul_comm (t ^ _), ← mul_assoc, hinv, one_mul]
      · have hc : k + 1 + m + n ∉ S := fun h =>
          hjn (hS.2.2.2.1 _ (by omega) (by rwa [Nat.add_right_comm] at h))
        rw [digit_eq_true hj hjn, digit_eq_true hjm hc, if_pos hj, if_pos hjm, if_neg hjn,
          if_neg hc, if_neg (fun h => h.2.1 hjm)]
        simp only [Option.toList_some, List.count_singleton_self, one_mul]
        rw [Nat.add_comm 1]
    · have hc : k + 1 + m + n ∉ S := fun h => hjm (hS.2.2.2.2 _ (by omega) h)
      by_cases hjn : k + 1 + n ∈ S
      · rw [digit_eq_false hj hjn, digit_of_notMem hjm, if_pos hj, if_neg hjm, if_pos hjn,
          if_neg hc, if_neg (fun h => h.2.2 hjn)]
        simp
      · rw [digit_eq_true hj hjn, digit_of_notMem hjm, if_pos hj, if_neg hjm, if_neg hjn,
          if_neg hc, if_pos ⟨hj, hjm, hjn⟩]
        simp only [Option.toList_some, Option.toList_none, List.count_singleton_self,
          List.count_nil, Nat.zero_add, one_mul]
        rw [hch, pow_add, add_mul, add_mul, one_mul, mul_assoc a, ← mul_assoc (t⁻¹ ^ _),
          mul_comm (t⁻¹ ^ _) (t ^ _), mul_assoc (t ^ _), hinv, mul_one, mul_comm (t ^ _)]
  · have hjm : k + 1 + m ∉ S := fun h => hj (hS.2.2.2.1 _ (by omega) h)
    have hc : k + 1 + m + n ∉ S := fun h => hjm (hS.2.2.2.2 _ (by omega) h)
    rw [digit_of_notMem hj, digit_of_notMem hjm, if_neg hj, if_neg hc,
      if_neg (fun h => hj h.1)]
    simp

/-- For coprime positive `m` and `n`, the product of the weights of all levels of a Dyck set
`S`: a factor `q * t ^ (-ℓ)` for each level `j` with `j + m + n` in `S` and a factor
`1 + a * t ^ (-ℓ)` for each level `j` of `S` with `j + m` and `j + n` not in `S`. -/
theorem prod_stepWeight_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {S : Finset ℕ} (hS : IsDyckSet m n S) :
    ∏ j ∈ Finset.Ioc 0 (m * n), stepWeight m n S j =
      (∏ j ∈ (Finset.Ioc 0 (m * n)).filter (fun j => j + m + n ∈ S),
          q * t⁻¹ ^ ell m n S j) *
        ∏ j ∈ (Finset.Ioc 0 (m * n)).filter (fun j => j ∈ S ∧ j + m ∉ S ∧ j + n ∉ S),
          (1 + a * t⁻¹ ^ ell m n S j) := by
  have key : ∀ k : ℕ, (∏ j ∈ Finset.Ioc 0 k, stepWeight m n S j) *
        t ^ ((window n m S k).count true).choose 2 =
      (∏ j ∈ Finset.Ioc 0 k, normWeight m n S j) *
        t ^ ((window n m S 0).count true).choose 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Ioc_succ_top (Nat.zero_le k), Finset.prod_Ioc_succ_top (Nat.zero_le k),
        mul_assoc, stepWeight_mul_pow hm hS k, mul_left_comm, ih, mul_left_comm, mul_assoc]
  have h0 : ((window n m S 0).count true).choose 2 = 0 := by
    rw [hS.window_zero_eq hm hn]
    simp [List.count_replicate]
  have h1 : ((window n m S (m * n)).count true).choose 2 = 0 := by
    rw [window_eq_nil fun j hj hjS => absurd (hS.le_mul hm hn hmn hjS) (by omega)]
    rfl
  have := key (m * n)
  rw [h0, h1, pow_zero, mul_one, mul_one] at this
  rw [this, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  rfl

end RationalDyck
