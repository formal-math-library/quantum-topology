import Canon.Lemmas.TorusLinkHomology.DyckSet
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The recursion of Hogancamp and Mellit as a sweep over the levels of a Dyck path

For coprime `m` and `n` this file evaluates the family `p(v, w)` of Hogancamp and Mellit at
`(1 0^(m-1), 1 0^(n-1))` as a sum over the `(m, n)`-Dyck sets, `RationalDyck.dyckSets`.

A line parallel to the diagonal is moved away from it through the levels `1, 2, …`. The state of
a Dyck set `S` after the level `k` is the pair of binary sequences `window n m S k` and
`window m n S k`: the first records the points where the line crosses the vertical grid lines
under the path (a one where it crosses a vertical step of the path), the second the points where
it crosses the horizontal grid lines (a one at a horizontal step). Passing the lattice point of
level `k + 1` is one of the five rules of the recursion; the rule with two summands decides
whether `k + 1 + m + n` belongs to the set, that is whether the lattice point is an inner vertex
of the path or lies strictly below it.

## Main results

* `RationalDyck.poly_window_step`: one step of the sweep.
* `RationalDyck.poly_cons_replicate_eq_sum`, `RationalDyck.poly_replicate_eq_sum_dyckSets`: the
  values `p(1 0^(m-1), 1 0^(n-1))` and `p(0^m, 0^n)` as sums over Dyck sets of the products of the
  weights `RationalDyck.stepWeight`.
-/

noncomputable section

namespace RationalDyck

open HogancampMellit

/-- The digit that a Dyck set `S` shows at the level `j` in the direction `d`: nothing if `j` is
not in `S`, and otherwise a one exactly when `j + d` is not in `S`. -/
def digit (d : ℕ) (S : Finset ℕ) (j : ℕ) : Option Bool :=
  if j ∈ S then some (decide (j + d ∉ S)) else none

/-- The binary sequence that `S` shows on the levels `k + len, …, k + 1`, read in this order. -/
def window (d len : ℕ) (S : Finset ℕ) (k : ℕ) : List Bool :=
  (List.range' (k + 1) len).reverse.filterMap (digit d S)

/-- A level outside the set shows no digit. -/
theorem digit_of_notMem {d : ℕ} {S : Finset ℕ} {j : ℕ} (h : j ∉ S) : digit d S j = none :=
  if_neg h

/-- A level of the set whose shift is not in the set shows a one. -/
theorem digit_eq_true {d : ℕ} {S : Finset ℕ} {j : ℕ} (h : j ∈ S) (h' : j + d ∉ S) :
    digit d S j = some true := by
  rw [digit, if_pos h, decide_eq_true h']

/-- A level of the set whose shift is in the set shows a zero. -/
theorem digit_eq_false {d : ℕ} {S : Finset ℕ} {j : ℕ} (h : j ∈ S) (h' : j + d ∈ S) :
    digit d S j = some false := by
  rw [digit, if_pos h, decide_eq_false (not_not.2 h')]

/-- The last entry of a window comes from its lowest level. -/
theorem window_succ (d len : ℕ) (S : Finset ℕ) (k : ℕ) :
    window d (len + 1) S k = window d len S (k + 1) ++ (digit d S (k + 1)).toList := by
  rw [window, List.range'_succ, List.reverse_cons, List.filterMap_append, window]
  cases h : digit d S (k + 1) <;> simp [h]

/-- The first entry of a window comes from its highest level. -/
theorem window_succ' (d len : ℕ) (S : Finset ℕ) (k : ℕ) :
    window d (len + 1) S k = (digit d S (k + len + 1)).toList ++ window d len S k := by
  have e : k + 1 + 1 * len = k + len + 1 := by omega
  rw [window, List.range'_concat, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.filterMap_cons, window, e]
  cases h : digit d S (k + len + 1) <;> simp

/-- A window only depends on the part of the set between its lowest level and its highest level
raised by `d`. -/
theorem window_congr {d len : ℕ} {S S' : Finset ℕ} {k : ℕ}
    (h : ∀ j, k < j → j ≤ k + len + d → (j ∈ S ↔ j ∈ S')) :
    window d len S k = window d len S' k := by
  refine List.filterMap_congr fun j hj => ?_
  rw [List.mem_reverse, List.mem_range'_1] at hj
  have h1 := h j (by omega) (by omega)
  have h2 := h (j + d) (by omega) (by omega)
  unfold digit
  simp only [h1, h2]

/-- The ones of a window are the levels in `S` whose shift by `d` is not in `S`. -/
theorem true_mem_window {d len : ℕ} {S : Finset ℕ} {k : ℕ} :
    true ∈ window d len S k ↔ ∃ j, k < j ∧ j ≤ k + len ∧ j ∈ S ∧ j + d ∉ S := by
  rw [window, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, hd⟩
    rw [List.mem_reverse, List.mem_range'_1] at hj
    refine ⟨j, by omega, by omega, ?_⟩
    unfold digit at hd
    split_ifs at hd with h1
    simp at hd
    exact ⟨h1, hd⟩
  · rintro ⟨j, h1, h2, h3, h4⟩
    refine ⟨j, ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_range'_1]; omega
    · simp [digit, h3, h4]

/-- A window of positive length ends with the digit of its lowest level. -/
theorem window_pred {d len : ℕ} (hlen : 0 < len) (S : Finset ℕ) (k : ℕ) :
    window d len S k = window d (len - 1) S (k + 1) ++ (digit d S (k + 1)).toList := by
  obtain ⟨len', rfl⟩ : ∃ len', len = len' + 1 := ⟨len - 1, by omega⟩
  exact window_succ d len' S k

/-- A window of positive length starts with the digit of its highest level. -/
theorem window_pred' {d len : ℕ} (hlen : 0 < len) (S : Finset ℕ) (k : ℕ) :
    window d len S k = (digit d S (k + len)).toList ++ window d (len - 1) S k := by
  obtain ⟨len', rfl⟩ : ∃ len', len = len' + 1 := ⟨len - 1, by omega⟩
  exact window_succ' d len' S k

/-- A window above the set is empty. -/
theorem window_eq_nil {d len : ℕ} {S : Finset ℕ} {k : ℕ} (h : ∀ j, k < j → j ∉ S) :
    window d len S k = [] := by
  rw [window, List.filterMap_eq_nil_iff]
  intro j hj
  rw [List.mem_reverse, List.mem_range'_1] at hj
  rw [digit, if_neg (h j (by omega))]

/-- The number of ones that a Dyck set shows on the `m - 1` levels after `j`: the number of
vertical steps of the path that the line of level `j` parallel to the diagonal crosses. -/
def ell (m n : ℕ) (S : Finset ℕ) (j : ℕ) : ℕ :=
  (window n (m - 1) S j).count true

/-- The number `ell` at the level `j` only depends on the part of the set strictly between `j`
and `j + m + n`. -/
theorem ell_congr {m n : ℕ} {S S' : Finset ℕ} {j : ℕ}
    (h : ∀ i, j < i → i ≤ j + (m - 1) + n → (i ∈ S ↔ i ∈ S')) : ell m n S j = ell m n S' j := by
  unfold ell
  rw [window_congr h]

/-- The weight of the level `j` in the sweep over a Dyck set `S`: `t ^ ℓ + a` at an outer vertex
of the path (`j` is in `S`, `j + m` and `j + n` are not), `t ^ (-ℓ)` at an inner vertex
(`j`, `j + m`, `j + n` are in `S`, `j + m + n` is not), `q * t ^ (-ℓ)` at a lattice point
strictly below the path (`j + m + n` is in `S`), and `1` otherwise, where `ℓ = ell m n S j`. -/
def stepWeight (m n : ℕ) (S : Finset ℕ) (j : ℕ) : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  if j ∈ S then
    if j + m ∈ S then
      if j + n ∈ S then (if j + m + n ∈ S then q else 1) * t⁻¹ ^ ell m n S j else 1
    else if j + n ∈ S then 1 else t ^ ell m n S j + a
  else 1

/-- The weight of the level `j` only depends on the part of the set up to `j + m + n`. -/
theorem stepWeight_congr {m n : ℕ} (hm : 0 < m) {S S' : Finset ℕ} {j : ℕ}
    (h : ∀ i, i ≤ j + m + n → (i ∈ S ↔ i ∈ S')) : stepWeight m n S j = stepWeight m n S' j := by
  unfold stepWeight
  rw [ell_congr (S := S) (S' := S') fun i _ h2 => h i (by omega)]
  simp only [h j (by omega), h (j + m) (by omega), h (j + n) (by omega), h (j + m + n) le_rfl]

/-- One step of the sweep: the value of the family of Hogancamp and Mellit on the state after the
level `k` of a Dyck set `J` without elements above `k + m + n`, in terms of the states after the
level `k + 1` of `J` and, when `k + 1 + m` and `k + 1 + n` are in `J`, of `J` with
`k + 1 + m + n` added. -/
theorem poly_window_step {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {J : Finset ℕ} (hJ : IsDyckSet m n J) (k : ℕ) (hJk : ∀ i ∈ J, i < k + 1 + m + n) :
    poly (window n m J k) (window m n J k) =
      stepWeight m n J (k + 1) * poly (window n m J (k + 1)) (window m n J (k + 1)) +
        if k + 1 + m ∈ J ∧ k + 1 + n ∈ J then
          stepWeight m n (insert (k + 1 + m + n) J) (k + 1) *
            poly (window n m (insert (k + 1 + m + n) J) (k + 1))
              (window m n (insert (k + 1 + m + n) J) (k + 1))
        else 0 := by
  have hc : k + 1 + m + n ∉ J := fun h => lt_irrefl _ (hJk _ h)
  have hc' : k + 1 + n + m ∉ J := by rwa [Nat.add_right_comm]
  have hell : ell m n J (k + 1) = (window n (m - 1) J (k + 1)).count true := rfl
  rw [window_pred (d := n) hm J k, window_pred (d := m) hn J k,
    window_pred' (d := n) hm J (k + 1), window_pred' (d := m) hn J (k + 1)]
  by_cases hj : k + 1 ∈ J
  · by_cases hjm : k + 1 + m ∈ J
    · by_cases hjn : k + 1 + n ∈ J
      · -- a lattice point with both neighbours under the path
        have hl : (window n (m - 1) J (k + 1)).count true ≠ 0 := by
          obtain ⟨i, h1, h2, h3, h4⟩ := hJ.exists_mem_add_not_mem hm hmn hj hjn
          exact (List.count_pos_iff.2 (true_mem_window.2 ⟨i, h1, by omega, h3, h4⟩)).ne'
        have hJ' : ∀ i, i < k + 1 + m + n → (i ∈ insert (k + 1 + m + n) J ↔ i ∈ J) := by
          intro i hi
          rw [Finset.mem_insert]
          constructor
          · rintro (h | h)
            · omega
            · exact h
          · exact Or.inr
        have hR : window n (m - 1) (insert (k + 1 + m + n) J) (k + 1) =
            window n (m - 1) J (k + 1) := window_congr fun i _ h2 => hJ' i (by omega)
        have hR' : window m (n - 1) (insert (k + 1 + m + n) J) (k + 1) =
            window m (n - 1) J (k + 1) := window_congr fun i _ h2 => hJ' i (by omega)
        have hell' : ell m n (insert (k + 1 + m + n) J) (k + 1) =
            (window n (m - 1) J (k + 1)).count true := by
          rw [← hell]
          exact ell_congr fun i _ h2 => hJ' i (by omega)
        have e1 : stepWeight m n J (k + 1) =
            t⁻¹ ^ (window n (m - 1) J (k + 1)).count true := by
          rw [stepWeight, if_pos hj, if_pos hjm, if_pos hjn, if_neg hc, one_mul, hell]
        have e2 : stepWeight m n (insert (k + 1 + m + n) J) (k + 1) =
            q * t⁻¹ ^ (window n (m - 1) J (k + 1)).count true := by
          rw [stepWeight, if_pos (Finset.mem_insert_of_mem hj),
            if_pos (Finset.mem_insert_of_mem hjm), if_pos (Finset.mem_insert_of_mem hjn),
            if_pos (Finset.mem_insert_self _ _), hell']
        rw [if_pos (show k + 1 + m ∈ J ∧ k + 1 + n ∈ J from ⟨hjm, hjn⟩), e1, e2,
          window_pred' (d := n) hm (insert (k + 1 + m + n) J) (k + 1),
          window_pred' (d := m) hn (insert (k + 1 + m + n) J) (k + 1), hR, hR',
          digit_eq_false hj hjn, digit_eq_false hj hjm, digit_eq_true hjm hc,
          digit_eq_true hjn hc',
          digit_eq_false (Finset.mem_insert_of_mem hjm) (Finset.mem_insert_self _ _),
          digit_eq_false (S := insert (k + 1 + m + n) J) (Finset.mem_insert_of_mem hjn)
            (by rw [Nat.add_right_comm]; exact Finset.mem_insert_self _ _)]
        simp only [Option.toList_some, List.singleton_append]
        rw [poly_append_false_false_of_ne _ _ hl]
      · -- a lattice point in the middle of a vertical run of the path
        have e1 : stepWeight m n J (k + 1) = 1 := by
          rw [stepWeight, if_pos hj, if_pos hjm, if_neg hjn]
        rw [if_neg (show ¬(k + 1 + m ∈ J ∧ k + 1 + n ∈ J) from fun h => hjn h.2), e1,
          digit_eq_true hj hjn, digit_eq_false hj hjm, digit_eq_true hjm hc,
          digit_of_notMem hjn]
        simp only [Option.toList_some, Option.toList_none, List.singleton_append,
          List.nil_append, one_mul, add_zero]
        rw [poly_append_true_false]
    · by_cases hjn : k + 1 + n ∈ J
      · -- a lattice point in the middle of a horizontal run of the path
        have e1 : stepWeight m n J (k + 1) = 1 := by
          rw [stepWeight, if_pos hj, if_neg hjm, if_pos hjn]
        rw [if_neg (show ¬(k + 1 + m ∈ J ∧ k + 1 + n ∈ J) from fun h => hjm h.1), e1,
          digit_eq_false hj hjn, digit_eq_true hj hjm, digit_of_notMem hjm,
          digit_eq_true hjn hc']
        simp only [Option.toList_some, Option.toList_none, List.singleton_append,
          List.nil_append, one_mul, add_zero]
        rw [poly_append_false_true]
      · -- an outer vertex of the path
        have e1 : stepWeight m n J (k + 1) =
            t ^ (window n (m - 1) J (k + 1)).count true + a := by
          rw [stepWeight, if_pos hj, if_neg hjm, if_neg hjn, hell]
        rw [if_neg (show ¬(k + 1 + m ∈ J ∧ k + 1 + n ∈ J) from fun h => hjn h.2), e1,
          digit_eq_true hj hjn, digit_eq_true hj hjm, digit_of_notMem hjm,
          digit_of_notMem hjn]
        simp only [Option.toList_some, Option.toList_none, List.nil_append, add_zero]
        rw [poly_append_true_true]
  · -- a lattice point above the path
    have hjm : k + 1 + m ∉ J := fun h => hj (hJ.2.2.2.1 _ (by omega) h)
    have hjn : k + 1 + n ∉ J := fun h => hj (hJ.2.2.2.2 _ (by omega) h)
    have e1 : stepWeight m n J (k + 1) = 1 := by
      rw [stepWeight, if_neg hj]
    rw [if_neg (show ¬(k + 1 + m ∈ J ∧ k + 1 + n ∈ J) from fun h => hjn h.2), e1,
      digit_of_notMem hj, digit_of_notMem hj, digit_of_notMem hjm, digit_of_notMem hjn]
    simp only [Option.toList_none, List.nil_append, List.append_nil, one_mul, add_zero]

/-- The sets whose part below `c` is `J` are those whose part below `c + 1` is `J` or is `J`
with `c` added. -/
theorem sum_filter_lt_succ {α : Type*} [AddCommMonoid α] (D : Finset (Finset ℕ)) (c : ℕ)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, i < c) (f : Finset ℕ → α) :
    ∑ S ∈ D.filter (fun S => S.filter (· < c) = J), f S =
      ∑ S ∈ D.filter (fun S => S.filter (· < c + 1) = J), f S +
        ∑ S ∈ D.filter (fun S => S.filter (· < c + 1) = insert c J), f S := by
  have hcJ : c ∉ J := fun h => lt_irrefl _ (hJ c h)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hcS : c ∈ S
  · have e : S.filter (· < c + 1) = insert c (S.filter (· < c)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
        · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl h3
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨h ▸ hcS, by omega⟩
        · exact ⟨h1, by omega⟩
    have hne : ¬S.filter (· < c + 1) = J := fun h => hcJ (by
      rw [← h, e]
      exact Finset.mem_insert_self _ _)
    have hcS' : c ∉ S.filter (· < c) := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
    have hiff : S.filter (· < c) = J ↔ S.filter (· < c + 1) = insert c J := by
      rw [e]
      constructor
      · intro h
        rw [h]
      · intro h
        have := congrArg (fun A => A.erase c) h
        simpa only [Finset.erase_insert hcS', Finset.erase_insert hcJ] using this
    rw [if_neg hne, zero_add]
    exact if_congr hiff rfl rfl
  · have e : S.filter (· < c + 1) = S.filter (· < c) := by
      refine Finset.filter_congr fun i hi => ?_
      have : i ≠ c := fun h => hcS (h ▸ hi)
      omega
    have hne : ¬S.filter (· < c) = insert c J := fun h => hcS (by
      have : c ∈ S.filter (· < c) := by
        rw [h]
        exact Finset.mem_insert_self _ _
      exact (Finset.mem_filter.1 this).1)
    rw [e, if_neg hne, add_zero]

/-- The sweep, started after the level `k`: the value of the family of Hogancamp and Mellit on
the state of a Dyck set `J` without elements above `k + m + n` is the sum, over the Dyck sets
with the same part up to `k + m + n`, of the products of the weights of the levels after `k`. -/
theorem poly_window_eq_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (d : ℕ) :
    ∀ k : ℕ, k + d = m * n → ∀ J : Finset ℕ, IsDyckSet m n J → (∀ i ∈ J, i < k + 1 + m + n) →
      poly (window n m J k) (window m n J k) =
        ∑ S ∈ (dyckSets m n).filter (fun S => S.filter (· < k + 1 + m + n) = J),
          ∏ j ∈ Finset.Ioc k (m * n), stepWeight m n S j := by
  induction d with
  | zero =>
    intro k hk J hJ hJk
    have hk' : k = m * n := by omega
    have hJle : ∀ i ∈ J, i ≤ m * n := fun i hi => hJ.le_mul hm hn hmn hi
    have hcl : (dyckSets m n).filter (fun S => S.filter (· < k + 1 + m + n) = J) = {J} := by
      ext S
      rw [Finset.mem_filter, Finset.mem_singleton, mem_dyckSets_iff]
      constructor
      · rintro ⟨⟨hsub, -⟩, h⟩
        rw [← h]
        refine (Finset.filter_true_of_mem fun i hi => ?_).symm
        have := (Finset.mem_Icc.1 (hsub hi)).2
        omega
      · rintro rfl
        refine ⟨⟨fun i hi => Finset.mem_Icc.2 ⟨hJ.pos hi, hJle i hi⟩, hJ⟩, ?_⟩
        exact Finset.filter_true_of_mem fun i hi => hJk i hi
    rw [hcl, Finset.sum_singleton, hk', Finset.Ioc_self, Finset.prod_empty,
      window_eq_nil fun j hj hjJ => absurd (hJle j hjJ) (by omega),
      window_eq_nil fun j hj hjJ => absurd (hJle j hjJ) (by omega), poly_nil]
  | succ d ih =>
    intro k hk J hJ hJk
    have hkmn : k < m * n := by omega
    have hprod : ∀ S : Finset ℕ, ∏ j ∈ Finset.Ioc k (m * n), stepWeight m n S j =
        stepWeight m n S (k + 1) * ∏ j ∈ Finset.Ioc (k + 1) (m * n), stepWeight m n S j := by
      intro S
      rw [← Finset.prod_Ioc_consecutive _ (Nat.le_succ k) (Nat.succ_le_of_lt hkmn),
        Nat.Ioc_succ_singleton, Finset.prod_singleton]
    have hclass : ∀ J₁ : Finset ℕ,
        ∑ S ∈ (dyckSets m n).filter (fun S => S.filter (· < k + 1 + m + n + 1) = J₁),
          ∏ j ∈ Finset.Ioc k (m * n), stepWeight m n S j =
        stepWeight m n J₁ (k + 1) *
          ∑ S ∈ (dyckSets m n).filter (fun S => S.filter (· < k + 1 + 1 + m + n) = J₁),
            ∏ j ∈ Finset.Ioc (k + 1) (m * n), stepWeight m n S j := by
      intro J₁
      have e : k + 1 + m + n + 1 = k + 1 + 1 + m + n := by omega
      rw [e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hprod]
      congr 1
      have hS' := (Finset.mem_filter.1 hS).2
      refine stepWeight_congr hm fun i hi => ?_
      rw [← hS', Finset.mem_filter]
      exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
    rw [sum_filter_lt_succ _ _ _ hJk, hclass, hclass, poly_window_step hm hn hmn hJ k hJk,
      ← ih (k + 1) (by omega) J hJ fun i hi => by have := hJk i hi; omega]
    congr 1
    by_cases hboth : k + 1 + m ∈ J ∧ k + 1 + n ∈ J
    · rw [if_pos hboth, ← ih (k + 1) (by omega) _ (hJ.insert (Nat.succ_pos k) hboth.1 hboth.2)]
      intro i hi
      rcases Finset.mem_insert.1 hi with h | h
      · omega
      · have := hJk i h
        omega
    · rw [if_neg hboth, Finset.filter_false_of_mem, Finset.sum_empty, mul_zero]
      intro S hS hSJ
      have hSd := (mem_dyckSets_iff.1 hS).2
      have hcS : k + 1 + m + n ∈ S := by
        have : k + 1 + m + n ∈ S.filter (· < k + 1 + 1 + m + n) := by
          rw [hSJ]
          exact Finset.mem_insert_self _ _
        exact (Finset.mem_filter.1 this).1
      have hmem : ∀ i, i < k + 1 + m + n → i ∈ S → i ∈ J := by
        intro i hi hiS
        have : i ∈ S.filter (· < k + 1 + 1 + m + n) := Finset.mem_filter.2 ⟨hiS, by omega⟩
        rw [hSJ] at this
        rcases Finset.mem_insert.1 this with h | h
        · omega
        · exact h
      refine hboth ⟨hmem _ (by omega) (hSd.2.2.2.2 _ (by omega) hcS), ?_⟩
      refine hmem _ (by omega) (hSd.2.2.2.1 _ (by omega) ?_)
      rwa [Nat.add_right_comm]

/-- After the level `0` every Dyck set shows a one followed by `m - 1` zeros on the vertical
grid lines. -/
theorem IsDyckSet.window_zero_eq {m n : ℕ} {S : Finset ℕ} (h : IsDyckSet m n S) (hm : 0 < m)
    (hn : 0 < n) : window n m S 0 = true :: List.replicate (m - 1) false := by
  have key : ∀ len, len < m → window n len S 0 = List.replicate len false := by
    intro len
    induction len with
    | zero => intro _; rfl
    | succ len ih =>
      intro hlen
      rw [window_succ', ih (by omega), Nat.zero_add,
        digit_eq_false (h.2.1 _ (by omega) (by omega)) (h.2.1 _ (by omega) (by omega))]
      rfl
  rw [window_pred' hm, key _ (by omega), Nat.zero_add,
    digit_eq_true (h.2.1 _ hm (by omega)) h.2.2.1]
  rfl

/-- **The sweep over all levels.** For coprime positive `m` and `n`, the value of the family of
Hogancamp and Mellit at `(1 0^(m-1), 1 0^(n-1))` is the sum over the `(m, n)`-Dyck sets of the
products of the weights of the levels `1, …, m * n`. -/
theorem poly_cons_replicate_eq_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    poly (true :: List.replicate (m - 1) false) (true :: List.replicate (n - 1) false) =
      ∑ S ∈ dyckSets m n, ∏ j ∈ Finset.Ioc 0 (m * n), stepWeight m n S j := by
  have hJ : IsDyckSet m n (Finset.Ioo 0 (m + n)) := by
    refine ⟨by simp, fun j h1 h2 => Finset.mem_Ioo.2 ⟨h1, h2⟩, by simp, ?_, ?_⟩
    · intro j h1 h2
      rw [Finset.mem_Ioo] at h2 ⊢
      omega
    · intro j h1 h2
      rw [Finset.mem_Ioo] at h2 ⊢
      omega
  have hmain := poly_window_eq_sum hm hn hmn (m * n) 0 (Nat.zero_add _) _ hJ
    (fun i hi => by have := (Finset.mem_Ioo.1 hi).2; omega)
  rw [hJ.window_zero_eq hm hn, hJ.symm.window_zero_eq hn hm] at hmain
  rw [hmain, Finset.filter_true_of_mem]
  intro S hS
  have hSd := (mem_dyckSets_iff.1 hS).2
  ext i
  rw [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : i ≠ m + n := fun h => hSd.2.2.1 (h ▸ h1)
    exact ⟨hSd.pos h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hSd.2.1 i h1 h2, by omega⟩

/-- For coprime positive `m` and `n`, the value `p(0^m, 0^n)` of the family of Hogancamp and
Mellit is `(1 - q)⁻¹` times the sum over the `(m, n)`-Dyck sets of the products of the weights of
the levels `1, …, m * n`. -/
theorem poly_replicate_eq_sum_dyckSets {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : Nat.Coprime m n) :
    poly (List.replicate m false) (List.replicate n false) =
      (1 - q)⁻¹ * ∑ S ∈ dyckSets m n, ∏ j ∈ Finset.Ioc 0 (m * n), stepWeight m n S j := by
  rw [← poly_cons_replicate_eq_sum hm hn hmn, ← poly_replicate_succ,
    Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]

end RationalDyck
