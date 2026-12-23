/-
The places along the rim of a region, numbered from the tail of one of its darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Pattern
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Positions on the rim of a region

Following `succPlace` from the tail of a dart meets every place of its region once before coming
back.  So the cyclic order `Between` of the places becomes the cyclic order of natural numbers
below the length of the rim.

## Main definitions

* `PatternedComplex.rimOffset`: the places before the `k`-th dart after a dart.
* `PatternedComplex.rimPlace`, `PatternedComplex.rimLength`: the places in order and their number.

## Main results

* `PatternedComplex.between_rimPlace_iff`: the cyclic order in positions.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- The number of places on the first `k` darts along a rim from a dart. -/
def rimOffset (count : Fin C.size → ℕ) (d : Fin C.size) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (count (C.next^[j] d) + 1)

/-- The place with a position along the rim from the tail of a dart. -/
def rimPlace (count : Fin C.size → ℕ) (d : Fin C.size) (n : ℕ) : Place count :=
  (succPlace count)^[n] ⟨d, 0⟩

/-- The number of places on the rim of the region of a dart. -/
noncomputable def rimLength (count : Fin C.size → ℕ) (d : Fin C.size) : ℕ :=
  rimOffset count d (minimalPeriod C.next d)

/-- The first offset on a rim is zero. -/
@[simp]
theorem rimOffset_zero (d : Fin C.size) : rimOffset count d 0 = 0 := by
  simp [rimOffset]

/-- The places on one more dart. -/
theorem rimOffset_succ (d : Fin C.size) (k : ℕ) :
    rimOffset count d (k + 1) = rimOffset count d k + (count (C.next^[k] d) + 1) :=
  Finset.sum_range_succ _ _

/-- The first places come before the later ones. -/
theorem rimOffset_mono (d : Fin C.size) {k l : ℕ} (h : k ≤ l) :
    rimOffset count d k ≤ rimOffset count d l :=
  Finset.sum_le_sum_of_subset (by simpa using h)

/-- A position on a dart comes before the positions of all later darts. -/
theorem rimOffset_add_lt {d : Fin C.size} {k l i : ℕ} (h : k < l)
    (hi : i ≤ count (C.next^[k] d)) : rimOffset count d k + i < rimOffset count d l := by
  have := rimOffset_mono (count := count) d (Nat.succ_le_iff.2 h)
  rw [rimOffset_succ] at this
  omega

/-- Every position below an offset lies on one of the darts before it. -/
theorem exists_eq_rimOffset_add {d : Fin C.size} {K n : ℕ} (h : n < rimOffset count d K) :
    ∃ k < K, ∃ i ≤ count (C.next^[k] d), n = rimOffset count d k + i := by
  induction K with
  | zero => simp at h
  | succ K ih =>
    rcases lt_or_ge n (rimOffset count d K) with h' | h'
    · obtain ⟨k, hk, hi⟩ := ih h'
      exact ⟨k, by omega, hi⟩
    · rw [rimOffset_succ] at h
      exact ⟨K, by omega, n - rimOffset count d K, by omega, by omega⟩

/-- The place at a position on the `k`-th dart after a dart. -/
theorem rimPlace_offset_add (d : Fin C.size) : ∀ (k i : ℕ) (hi : i ≤ count (C.next^[k] d)),
    rimPlace count d (rimOffset count d k + i) = ⟨C.next^[k] d, ⟨i, by omega⟩⟩ := by
  intro k
  induction k with
  | zero =>
    intro i
    induction i with
    | zero => intro _; simp [rimPlace]
    | succ i ih =>
      intro hi
      simp only [iterate_zero, id_eq] at hi
      rw [← Nat.add_assoc, rimPlace, iterate_succ_apply']
      change succPlace count (rimPlace count d (rimOffset count d 0 + i)) = _
      rw [ih (Nat.le_of_succ_le hi), succPlace, dif_pos (by simpa using hi)]
  | succ k ih =>
    intro i
    induction i with
    | zero =>
      intro _
      rw [rimOffset_succ, Nat.add_zero, ← Nat.add_assoc, rimPlace, iterate_succ_apply']
      change succPlace count (rimPlace count d (rimOffset count d k + count (C.next^[k] d))) = _
      rw [ih _ le_rfl, succPlace, dif_neg (lt_irrefl _)]
      exact Place.ext_val (by simp [iterate_succ_apply']) rfl
    | succ i ih' =>
      intro hi
      rw [← Nat.add_assoc, rimPlace, iterate_succ_apply']
      change succPlace count (rimPlace count d (rimOffset count d (k + 1) + i)) = _
      rw [ih' (Nat.le_of_succ_le hi), succPlace, dif_pos (by exact hi)]

/-- A dart comes back along the rim of its region. -/
theorem minimalPeriod_next_pos (d : Fin C.size) : 0 < minimalPeriod C.next d :=
  minimalPeriod_pos_of_mem_periodicPts (C.next.injective.mem_periodicPts d)

/-- A rim has a place. -/
theorem rimLength_pos (d : Fin C.size) : 0 < rimLength count d := by
  have := rimOffset_add_lt (count := count) (d := d) (i := 0) (minimalPeriod_next_pos d)
    (Nat.zero_le _)
  simpa [rimLength] using this

/-- The rim closes up. -/
theorem rimPlace_rimLength (d : Fin C.size) :
    rimPlace count d (rimLength count d) = ⟨d, 0⟩ := by
  have h := rimPlace_offset_add (count := count) d (minimalPeriod C.next d) 0 (Nat.zero_le _)
  rw [Nat.add_zero] at h
  exact h.trans (Place.ext_val (iterate_minimalPeriod (f := C.next)) rfl)

/-- Positions matter only up to the length of the rim. -/
theorem rimPlace_mod (d : Fin C.size) (n : ℕ) :
    rimPlace count d (n % rimLength count d) = rimPlace count d n := by
  have h : IsPeriodicPt (succPlace count) (rimLength count d) ⟨d, 0⟩ := rimPlace_rimLength d
  exact h.iterate_mod_apply n

/-- Going on from a position. -/
theorem iterate_succPlace_rimPlace (d : Fin C.size) (a j : ℕ) :
    (succPlace count)^[j] (rimPlace count d a) = rimPlace count d (a + j) := by
  rw [rimPlace, rimPlace, ← iterate_add_apply, Nat.add_comm]

/-- The position of a point on the `k`-th dart after a dart. -/
theorem rimPlace_eq_place {d : Fin C.size} {k : ℕ} (p : Point count)
    (h : C.next^[k] d = p.1) : rimPlace count d (rimOffset count d k + (p.2.1 + 1)) = p.place := by
  rw [rimPlace_offset_add d k _ (by rw [h]; exact p.2.2)]
  exact Place.ext_val h rfl

/-- Different positions below the length of the rim are different places. -/
theorem rimPlace_injOn (d : Fin C.size) {a b : ℕ} (ha : a < rimLength count d)
    (hb : b < rimLength count d) (h : rimPlace count d a = rimPlace count d b) : a = b := by
  obtain ⟨k, hk, i, hi, rfl⟩ := exists_eq_rimOffset_add ha
  obtain ⟨l, hl, j, hj, rfl⟩ := exists_eq_rimOffset_add hb
  rw [rimPlace_offset_add d k i hi, rimPlace_offset_add d l j hj] at h
  obtain rfl := iterate_injOn_Iio_minimalPeriod hk hl (congrArg Sigma.fst h)
  have := congrArg (fun x : Place count => x.2.1) h
  simp only at this
  omega

/-- Every dart of the region has a number below the period. -/
theorem exists_iterate_next_eq {d e : Fin C.size} (h : C.SameRegion d e) :
    ∃ k < minimalPeriod C.next d, C.next^[k] d = e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  refine ⟨n % minimalPeriod C.next d, Nat.mod_lt _ (minimalPeriod_next_pos d), ?_⟩
  rw [iterate_mod_minimalPeriod_eq, Perm.coe_pow]

/-- Every place of the region has a position. -/
theorem exists_rimPlace_eq {d : Fin C.size} {x : Place count} (h : C.SameRegion d x.1) :
    ∃ n < rimLength count d, rimPlace count d n = x := by
  obtain ⟨k, hk, hke⟩ := exists_iterate_next_eq h
  have hi : x.2.1 ≤ count (C.next^[k] d) := by rw [hke]; exact Nat.le_of_lt_succ x.2.2
  exact ⟨_, rimOffset_add_lt hk hi,
    (rimPlace_offset_add d k _ hi).trans (Place.ext_val hke rfl)⟩

/-- The next place is in the same region. -/
theorem sameRegion_succPlace (x : Place count) : C.SameRegion x.1 (succPlace count x).1 := by
  rw [succPlace]
  split
  · exact Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- Places reached along a rim are in one region. -/
theorem sameRegion_iterate_succPlace (x : Place count) (n : ℕ) :
    C.SameRegion x.1 ((succPlace count)^[n] x).1 := by
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ih.trans (sameRegion_succPlace _)

/-- The remainder of a number below twice the modulus. -/
theorem mod_eq_sub_of_le {x L : ℕ} (h : L ≤ x) (h' : x < 2 * L) : x % L = x - L := by
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- **The cyclic order in positions.** -/
theorem between_rimPlace_iff (d : Fin C.size) {a b c : ℕ} (ha : a < rimLength count d)
    (hb : b < rimLength count d) (hc : c < rimLength count d) :
    Between (rimPlace count d a) (rimPlace count d b) (rimPlace count d c) ↔
      a < c ∧ c < b ∨ b < a ∧ (a < c ∨ c < b) := by
  set L := rimLength count d with hL
  have key : ∀ j c', c' < L →
      ((succPlace count)^[j] (rimPlace count d a) = rimPlace count d c' ↔ (a + j) % L = c') := by
    intro j c' hc'
    rw [iterate_succPlace_rimPlace, ← rimPlace_mod d (a + j)]
    exact ⟨fun e => rimPlace_injOn d (Nat.mod_lt _ (rimLength_pos d)) hc' e, fun e => by rw [e]⟩
  have small : ∀ j, a + j < L → (a + j) % L = a + j := fun j => Nat.mod_eq_of_lt
  constructor
  · rintro ⟨k, hk, hkc, hkb⟩
    rw [key k c hc] at hkc
    have hkb' : ∀ j ≤ k, (a + j) % L ≠ b := fun j hj e => hkb j hj ((key j b hb).2 e)
    have hlt : a < b ∧ a + k < b ∨ b ≤ a ∧ a + k < b + L := by
      rcases lt_or_ge a b with h | h
      · refine Or.inl ⟨h, not_le.1 fun hle => hkb' (b - a) (by omega) ?_⟩
        rw [small _ (by omega)]
        omega
      · refine Or.inr ⟨h, not_le.1 fun hle => hkb' (b + L - a) (by omega) ?_⟩
        rw [mod_eq_sub_of_le (by omega) (by omega)]
        omega
    have hne : a ≠ b := fun e => hkb' 0 (Nat.zero_le _) (by rw [small 0 (by omega)]; omega)
    rcases lt_or_ge (a + k) L with h | h
    · rw [small k h] at hkc
      omega
    · rw [mod_eq_sub_of_le h (by omega)] at hkc
      omega
  · intro h
    refine ⟨if a < c then c - a else c + L - a, by split_ifs <;> omega, ?_, fun j hj e => ?_⟩
    · rw [key _ c hc]
      split_ifs with hac
      · rw [small _ (by omega)]
        omega
      · rw [mod_eq_sub_of_le (by omega) (by omega)]
        omega
    · rw [key j b hb] at e
      rcases lt_or_ge (a + j) L with h' | h'
      · rw [small j h'] at e
        split_ifs at hj <;> omega
      · rw [mod_eq_sub_of_le h' (by split_ifs at hj <;> omega)] at e
        split_ifs at hj <;> omega

/-- Only places of one region are between one another. -/
theorem Between.sameRegion {p q r : Place count} (h : Between p q r) : C.SameRegion p.1 r.1 := by
  obtain ⟨k, -, rfl, -⟩ := h
  exact sameRegion_iterate_succPlace p k

/-- The places of different points are different. -/
theorem Pattern.place_injective : Function.Injective (Point.place : Point count → Place count) :=
  fun p q h => Point.ext_val (congrArg (fun x : Place count => x.1) h)
    (by simpa [Point.place] using congrArg (fun x : Place count => x.2.1) h)

/-- A place is at the tail of its dart or is that of a point. -/
theorem eq_zero_or_exists_place (x : Place count) :
    x.2.1 = 0 ∨ ∃ p : Point count, p.place = x :=
  or_iff_not_imp_left.2 fun h => ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩,
    Place.ext_val rfl (by simp only [Point.place, Fin.val_succ]; omega)⟩

end NormalSurfaces.Knottedness.PatternedComplex
