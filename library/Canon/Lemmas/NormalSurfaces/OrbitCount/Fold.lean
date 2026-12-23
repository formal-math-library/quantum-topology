/-
Counting the orbits of interval pairings: folding piecewise constant functions.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Moves
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Ring

/-!
# Jumps

The value of a list of jumps, the jumps of marked intervals, and the proof that `fold` gives on
`[0, e)` the sums of the values along the folding.
-/

namespace NormalSurfaces.OrbitCount

open Finset

variable {M : Type*} [AddCommGroup M]

/-- No jumps: the function is zero. -/
theorem valueAt_nil (i : ℕ) : valueAt ([] : List (ℕ × M)) i = 0 := rfl

/-- The first jump counts from its position on. -/
theorem valueAt_cons (j : ℕ × M) (J : List (ℕ × M)) (i : ℕ) :
    valueAt (j :: J) i = (if j.1 ≤ i then j.2 else 0) + valueAt J i := by
  unfold valueAt
  by_cases h : j.1 ≤ i <;> simp [h]

/-- Jumps of two lists add. -/
theorem valueAt_append (J J' : List (ℕ × M)) (i : ℕ) :
    valueAt (J ++ J') i = valueAt J i + valueAt J' i := by
  simp [valueAt]

/-- Jumps from `e` on are invisible below `e`. -/
theorem valueAt_filter_lt (J : List (ℕ × M)) {e i : ℕ} (hi : i < e) :
    valueAt (J.filter fun j => j.1 < e) i = valueAt J i := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    rw [valueAt_cons, List.filter_cons]
    by_cases h : j.1 < e
    · simp [h, valueAt_cons, ih]
    · simp [h, ih, show ¬ j.1 ≤ i by omega]

/-- On `[e, N)` only the value at `e` and the jumps inside count. -/
theorem valueAt_items (J : List (ℕ × M)) {e N i : ℕ} (he : e ≤ i) (hi : i < N) :
    valueAt J i =
      valueAt ((e, valueAt J e) :: J.filter fun j => decide (e < j.1) && decide (j.1 < N)) i := by
  induction J with
  | nil => simp [valueAt_cons, valueAt_nil]
  | cons j J ih =>
    rw [valueAt_cons, ih, valueAt_cons, valueAt_cons, valueAt_cons, List.filter_cons,
      if_pos he, if_pos he]
    by_cases h : j.1 ≤ e
    · simp [show ¬ e < j.1 by omega, h, show j.1 ≤ i by omega, add_assoc]
    · by_cases hN : j.1 < N
      · simp [show e < j.1 by omega, hN, h, valueAt_cons]
        abel
      · simp [hN, h, show ¬ j.1 ≤ i by omega]

/-- The jumps of marked intervals count the intervals that cover a point. -/
theorem valueAt_markJumps (L : List (ℕ × ℕ)) (hL : ∀ l ∈ L, l.1 ≤ l.2) (i : ℕ) :
    valueAt (markJumps L) i = (L.countP fun l => decide (l.1 ≤ i) && decide (i < l.2) : ℕ) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have hl := hL l List.mem_cons_self
    have ih' := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    rw [markJumps, List.flatMap_cons, valueAt_append, List.countP_cons,
      show L.flatMap (fun l => [(l.1, (1 : ℤ)), (l.2, -1)]) = markJumps L from rfl, ih']
    simp only [valueAt_cons, valueAt_nil, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> push_cast <;> omega

/-- How many numbers below `L` have the residue `u`. -/
theorem card_filter_mod (L : ℕ) {t u : ℕ} (hu : u < t) :
    ((range L).filter fun x => x % t = u).card = L / t + if u < L % t then 1 else 0 := by
  have h := Nat.count_modEq_card L (show 0 < t by omega) u
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt hu] at h
  rw [← h]
  exact congrArg card (filter_congr fun x _ => by rw [Nat.ModEq, Nat.mod_eq_of_lt hu])

/-- The points of `[e, N)` folded onto a point, counted from a position on. -/
theorem card_fold {g : Pairing} (hg : g.IsNormal) {e p q : ℕ} (he : g.high ≤ e) (hep : e ≤ p)
    (hp : p ≤ g.top) (hq : q < e) :
    ((((Ico e g.top).filter fun i => p ≤ i ∧ (g.foldTo e i).1 = q).card : ℕ) : ℤ) =
      if g.rev then
        (if g.low ≤ q then 1 else 0) - (if g.low + (g.top - p) ≤ q then 1 else 0)
      else
        (if e - g.shift ≤ q then
            (((g.top - e) / g.shift : ℕ) : ℤ) - (((p - e) / g.shift : ℕ) : ℤ) else 0) -
          (if e - g.shift + (g.top - e) % g.shift ≤ q then 1 else 0) +
          (if e - g.shift + (p - e) % g.shift ≤ q then 1 else 0) := by
  obtain ⟨hw, hn⟩ := hg
  cases hrev : g.rev
  · simp only [hrev, Bool.false_eq_true, if_false] at hn ⊢
    have hts : g.shift = g.high - g.low := rfl
    have ht : 0 < g.shift := by omega
    set t := g.shift
    have hfold : ∀ i, e ≤ i → (g.foldTo e i).1 = e - t + (i - e) % t := by
      intro i hi
      have hdiv := Nat.div_add_mod' (i - e) t
      simp only [Pairing.foldTo, show ¬ i < e by omega, hrev, Bool.false_eq_true, if_false,
        Nat.add_mul, Nat.one_mul, show g.shift = t from rfl]
      omega
    by_cases hqw : e - t ≤ q
    · have hset : (Ico e g.top).filter (fun i => p ≤ i ∧ (g.foldTo e i).1 = q) =
          (((range (g.top - e)).filter fun x => x % t = q - (e - t)) \
            ((range (p - e)).filter fun x => x % t = q - (e - t))).map (addLeftEmbedding e) := by
        ext i
        simp only [mem_filter, mem_Ico, mem_map, mem_sdiff, mem_range, addLeftEmbedding_apply]
        constructor
        · rintro ⟨⟨hei, hiN⟩, hpi, hi⟩
          rw [hfold i hei] at hi
          exact ⟨i - e, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · rintro ⟨x, ⟨⟨hxN, hx⟩, hxp⟩, rfl⟩
          refine ⟨⟨by omega, by omega⟩, Nat.le_of_not_lt fun h => hxp ⟨by omega, hx⟩, ?_⟩
          rw [hfold _ (by omega), show e + x - e = x by omega]
          omega
      rw [hset, card_map, card_sdiff_of_subset (filter_subset_filter _ (range_mono (by omega))),
        Nat.cast_sub (card_le_card (filter_subset_filter _ (range_mono (by omega)))),
        card_filter_mod _ (by omega), card_filter_mod _ (by omega), if_pos hqw]
      have h₁ := Nat.mod_lt (g.top - e) ht
      have h₂ := Nat.mod_lt (p - e) ht
      split_ifs <;> push_cast <;> omega
    · rw [if_neg hqw, if_neg (by omega), if_neg (by omega)]
      simp only [sub_zero, add_zero, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_Ico]
      rintro i ⟨hei, -⟩ ⟨-, hi⟩
      rw [hfold i hei] at hi
      omega
  · simp only [hrev, if_true] at hn ⊢
    have hfold : ∀ i, e ≤ i → (g.foldTo e i).1 = g.low + (g.top - 1 - i) := fun i hi => by
      simp only [Pairing.foldTo, show ¬ i < e by omega, hrev, if_false, if_true]
    by_cases hqw : g.low ≤ q ∧ q < g.low + (g.top - p)
    · rw [if_pos hqw.1, if_neg (by omega)]
      rw [show (Ico e g.top).filter (fun i => p ≤ i ∧ (g.foldTo e i).1 = q) =
        {g.low + g.top - 1 - q} from ?_, card_singleton]
      · rfl
      ext i
      simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨hei, hiN⟩, -, hi⟩
        rw [hfold i hei] at hi
        omega
      · rintro rfl
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        rw [hfold _ (by omega)]
        omega
    · rw [show (Ico e g.top).filter (fun i => p ≤ i ∧ (g.foldTo e i).1 = q) = ∅ from ?_]
      · simp only [card_empty, Nat.cast_zero]
        split_ifs <;> omega
      simp only [filter_eq_empty_iff, mem_Ico]
      rintro i ⟨hei, hiN⟩ ⟨hpi, hi⟩
      rw [hfold i hei] at hi
      omega

/-- Below the cut, the folded jumps give the sum of the values folded onto a point. -/
theorem valueAt_fold {g : Pairing} (hg : g.IsNormal) {e q : ℕ} (he : g.high ≤ e)
    (heN : e ≤ g.top) (hq : q < e) (J : List (ℕ × M)) :
    valueAt (fold g e J) q =
      ∑ i ∈ (range g.top).filter (fun i => (g.foldTo e i).1 = q), valueAt J i := by
  set F := (Ico e g.top).filter fun i => (g.foldTo e i).1 = q with hF
  have hsplit : (range g.top).filter (fun i => (g.foldTo e i).1 = q) = insert q F := by
    ext i
    simp only [hF, mem_filter, mem_range, mem_insert, mem_Ico]
    constructor
    · rintro ⟨hi, h⟩
      by_cases hie : i < e
      · left
        simpa [Pairing.foldTo, hie] using h
      · exact .inr ⟨⟨Nat.le_of_not_lt hie, hi⟩, h⟩
    · rintro (rfl | ⟨⟨_, hi⟩, h⟩)
      · exact ⟨by omega, by simp [Pairing.foldTo, hq]⟩
      · exact ⟨hi, h⟩
  rw [hsplit, sum_insert (by simp [hF]; omega)]
  set items := (e, valueAt J e) :: J.filter fun j => decide (e < j.1) && decide (j.1 < g.top)
    with hitems
  -- each jump contributes as often as points are folded from beyond it
  have hcard : ∀ j ∈ items, ∑ i ∈ F, (if j.1 ≤ i then j.2 else 0) =
      ((((Ico e g.top).filter fun i => j.1 ≤ i ∧ (g.foldTo e i).1 = q).card : ℕ) : ℤ) • j.2 := by
    intro j _
    rw [← sum_filter, sum_const, natCast_zsmul, hF, filter_filter]
    congr 2
    exact filter_congr fun i _ => and_comm
  have hrange : ∀ j ∈ items, e ≤ j.1 ∧ j.1 ≤ g.top := by
    intro j hj
    simp only [hitems, List.mem_cons, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hj
    rcases hj with rfl | ⟨-, h₁, h₂⟩ <;> omega
  rw [show ∑ i ∈ F, valueAt J i = ∑ i ∈ F, valueAt items i from sum_congr rfl fun i hi => by
    simp only [hF, mem_filter, mem_Ico] at hi
    exact valueAt_items J hi.1.1 hi.1.2]
  unfold fold
  rw [valueAt_append, valueAt_filter_lt J hq, ← hitems]
  congr 1
  clear_value items
  clear hitems
  induction items with
  | nil => cases g.rev <;> simp [valueAt_cons, valueAt_nil]
  | cons j items ih =>
    specialize ih (fun k hk => hcard k (List.mem_cons_of_mem _ hk))
      (fun k hk => hrange k (List.mem_cons_of_mem _ hk))
    have hj := hrange j List.mem_cons_self
    simp only [valueAt_cons j items, sum_add_distrib, hcard j List.mem_cons_self,
      card_fold hg he hj.1 hj.2 hq]
    rw [← ih]
    cases hrev : g.rev <;>
      simp only [Bool.false_eq_true, if_false, if_true, List.map_cons, List.sum_cons,
        valueAt_cons]
    · have hmono : (j.1 - e) / g.shift ≤ (g.top - e) / g.shift := Nat.div_le_div_right (by omega)
      rw [← natCast_zsmul j.2 ((g.top - e) / g.shift - (j.1 - e) / g.shift), Nat.cast_sub hmono]
      split_ifs <;> simp only [add_zsmul, sub_zsmul, zero_zsmul, one_zsmul] <;> abel
    · split_ifs <;> simp only [sub_zsmul, zero_zsmul, one_zsmul] <;> abel

end NormalSurfaces.OrbitCount
