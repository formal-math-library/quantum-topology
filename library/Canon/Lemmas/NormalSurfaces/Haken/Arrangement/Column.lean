/-
Parities in one stack that are even round every crossing curve.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Words
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parities along a stack

Let a parity be given on the regions of the sheets of a stack with several names of equal totals,
with even sum round every crossing curve.  The sum along the heights of one name, corrected by the
curves between that name and a number `v` at the gap, does not depend on the name and grows across
every sheet by the parity of the region that is crossed.  So it is a colour of the cells between
the sheets.

## Main definitions

* `NormalSurfaces.Haken.pathParity`: the sum along the heights of a name.
* `NormalSurfaces.Haken.stripParity`: the sum of the parities below a curve.
* `NormalSurfaces.Haken.gapParity`: the colour.

## Main results

* `NormalSurfaces.Haken.gapParity_eq`: the colour does not depend on the name.
* `NormalSurfaces.Haken.gapParity_succ`: it changes across a sheet by the parity crossed.
-/

namespace NormalSurfaces.Haken

variable (W : ℕ → ℕ → ZMod 2)

/-- The sum of the parities along the heights of the name `u` below the gap `g`. -/
def pathParity (u : ℕ → Bool) (g : ℕ) : ZMod 2 :=
  ∑ k ∈ Finset.range g, W k (stackHeight u k)

/-- The sum of the parities of the two regions below the curve `c` at the gap `g`. -/
def stripParity (g c : ℕ) : ZMod 2 := W (g - 1) (2 * c) + W (g - 1) (2 * c + 1)

/-- The parity of the strips at the gap `g` between the numbers `a` and `b`, below `T`. -/
def stripsBetween (T g a b : ℕ) : ZMod 2 :=
  ∑ c ∈ Finset.range T, if (c < a ↔ c < b) then 0 else stripParity W g c

/-- The colour of the cell `v` at the gap `g`, reached along the name `u`. -/
def gapParity (T : ℕ) (u : ℕ → Bool) (g v : ℕ) : ZMod 2 :=
  pathParity W u g + stripsBetween W T g (Nat.count (fun i => u i = true) g) v

variable {W}

/-- Strips between numbers add. -/
theorem stripsBetween_add {T g a b d : ℕ} :
    stripsBetween W T g a b + stripsBetween W T g b d = stripsBetween W T g a d := by
  rw [stripsBetween, stripsBetween, stripsBetween, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases ha : c < a <;> by_cases hb : c < b <;> by_cases hd : c < d <;>
    simp [ha, hb, hd, CharTwo.add_self_eq_zero]

/-- A sum over pairs of neighbours between two numbers has the parity of its ends. -/
theorem sum_neighbours_between (f : ℕ → ZMod 2) {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    (∑ h ∈ Finset.range m, if (h < a ↔ h < b) then 0 else f h + f (h + 1)) = f a + f b := by
  induction m generalizing a b with
  | zero =>
    obtain rfl := Nat.le_zero.1 ha
    obtain rfl := Nat.le_zero.1 hb
    simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    have hcut : ∀ {a b}, (∑ h ∈ Finset.range m, if (h < a ↔ h < b) then 0 else f h + f (h + 1)) =
        ∑ h ∈ Finset.range m, if (h < min a m ↔ h < min b m) then 0 else f h + f (h + 1) :=
      fun {a b} => Finset.sum_congr rfl fun h hh => by
        have := Finset.mem_range.1 hh
        congr 1
        simp [this]
    rw [Finset.sum_range_succ, hcut, ih (min_le_right _ _) (min_le_right _ _)]
    rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;> rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · simp [CharTwo.add_self_eq_zero]
    · rw [min_eq_right (by omega : m ≤ m + 1), min_eq_left (by omega : b ≤ m),
        if_neg (by omega)]
      linear_combination (norm := ring_nf) CharTwo.add_self_eq_zero (f m)
    · rw [min_eq_right (by omega : m ≤ m + 1), min_eq_left (by omega : a ≤ m),
        if_neg (by omega)]
      linear_combination (norm := ring_nf) CharTwo.add_self_eq_zero (f m)
    · rw [min_eq_left (by omega : a ≤ m), min_eq_left (by omega : b ≤ m), if_pos (by omega),
        add_zero]

/-- The parities are even round every curve between two of the names. -/
def IsEvenAtCurves {ι : Type*} (W : ℕ → ℕ → ZMod 2) (names : ι → ℕ → Bool) (n : ℕ) : Prop :=
  ∀ s t k c, k + 1 < n → Crosses (names s) (names t) (k + 1) c →
    W k (2 * c) + W k (2 * c + 1) + W (k + 1) (2 * c + 1) + W (k + 1) (2 * c + 2) = 0

variable {ι : Type*} {names : ι → ℕ → Bool} {n T : ℕ}

/-- Between two regions of a sheet that lie between heights, the parities differ by the strips. -/
theorem add_eq_stripsBetween (hW : IsEvenAtCurves W names n) {k h h' : ℕ} (hk : k < n)
    (hT : h ≤ 2 * T) (hT' : h' ≤ 2 * T)
    (hlo : ∃ s, stackHeight (names s) k ≤ h ∧ stackHeight (names s) k ≤ h')
    (hhi : ∃ s, h ≤ stackHeight (names s) k ∧ h' ≤ stackHeight (names s) k) :
    W k h + W k h' = stripsBetween W T k (h / 2) (h' / 2) +
      stripsBetween W T (k + 1) ((h + 1) / 2) ((h' + 1) / 2) := by
  obtain ⟨s, hs, hs'⟩ := hlo
  obtain ⟨t, ht, ht'⟩ := hhi
  rw [← sum_neighbours_between (W k) hT hT', stripsBetween, stripsBetween,
    ← Finset.sum_add_distrib]
  clear hT hT'
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2 * (T + 1) = 2 * T + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]
    refine congrArg (_ + ·) ?_
    have hodd : (if (2 * T + 1 < h ↔ 2 * T + 1 < h') then 0
          else W k (2 * T + 1) + W k (2 * T + 1 + 1)) =
        if (T < h / 2 ↔ T < h' / 2) then 0 else stripParity W k T := by
      by_cases hc : 2 * T + 1 < h ↔ 2 * T + 1 < h'
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega), stripParity]
        have hcross : Crosses (names s) (names t) k T :=
          crosses_iff_two_mul_succ_lt.2 (by omega)
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun hk0 => by
          subst hk0
          exact not_crosses_of_count_eq (by simp) T hcross
        have h0 := hW s t j T hk hcross
        rw [Nat.add_sub_cancel]
        linear_combination (norm := ring_nf) h0 -
          CharTwo.add_self_eq_zero (W j (2 * T) + W j (2 * T + 1))
    have heven : (if (2 * T < h ↔ 2 * T < h') then 0 else W k (2 * T) + W k (2 * T + 1)) =
        if (T < (h + 1) / 2 ↔ T < (h' + 1) / 2) then 0 else stripParity W (k + 1) T := by
      rw [stripParity, Nat.add_sub_cancel]
      congr 1
      simp only [eq_iff_iff]
      omega
    rw [heven, hodd, add_comm]

/-- The halves of a height are the counts of the gaps of its sheet. -/
theorem stackHeight_halves (u : ℕ → Bool) (k : ℕ) :
    stackHeight u k / 2 = Nat.count (fun i => u i = true) k ∧
      (stackHeight u k + 1) / 2 = Nat.count (fun i => u i = true) (k + 1) := by
  rw [stackHeight, Nat.count_succ]
  split <;> omega

/-- The sums along two names differ by the strips between their counts. -/
theorem pathParity_add (hW : IsEvenAtCurves W names n)
    (hT : ∀ s, Nat.count (fun i => names s i = true) n = T) (s t : ι) {g : ℕ} (hg : g ≤ n) :
    pathParity W (names s) g + pathParity W (names t) g =
      stripsBetween W T g (Nat.count (fun i => names s i = true) g)
        (Nat.count (fun i => names t i = true) g) := by
  induction g with
  | zero => simp [pathParity, stripsBetween]
  | succ g ih =>
    have hb : ∀ s, stackHeight (names s) g ≤ 2 * T := fun s => by
      have h1 := Nat.count_monotone (fun i => names s i = true) hg
      have h2 := Nat.count_monotone (fun i => names s i = true) (g.le_succ.trans hg)
      rw [hT s] at h1 h2
      unfold stackHeight
      omega
    have hadd : W g (stackHeight (names s) g) + W g (stackHeight (names t) g) =
        stripsBetween W T g (stackHeight (names s) g / 2) (stackHeight (names t) g / 2) +
          stripsBetween W T (g + 1) ((stackHeight (names s) g + 1) / 2)
            ((stackHeight (names t) g + 1) / 2) := by
      rcases le_total (stackHeight (names s) g) (stackHeight (names t) g) with h | h
      · exact add_eq_stripsBetween hW hg (hb s) (hb t) ⟨s, le_rfl, h⟩ ⟨t, h, le_rfl⟩
      · exact add_eq_stripsBetween hW hg (hb s) (hb t) ⟨t, h, le_rfl⟩ ⟨s, le_rfl, h⟩
    rw [(stackHeight_halves _ _).1, (stackHeight_halves _ _).1, (stackHeight_halves _ _).2,
      (stackHeight_halves _ _).2] at hadd
    have ih' := ih (g.le_succ.trans hg)
    rw [pathParity, pathParity, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [pathParity, pathParity] at ih'
    linear_combination (norm := ring_nf) ih' + hadd +
      CharTwo.add_self_eq_zero (stripsBetween W T g (Nat.count (fun i => names s i = true) g)
        (Nat.count (fun i => names t i = true) g))

/-- **The colour does not depend on the name.** -/
theorem gapParity_eq (hW : IsEvenAtCurves W names n)
    (hT : ∀ s, Nat.count (fun i => names s i = true) n = T) (s t : ι) {g : ℕ} (hg : g ≤ n)
    (v : ℕ) : gapParity W T (names s) g v = gapParity W T (names t) g v := by
  have h := pathParity_add hW hT s t hg
  rw [gapParity, gapParity, ← stripsBetween_add (a := Nat.count (fun i => names s i = true) g)
    (b := Nat.count (fun i => names t i = true) g) (d := v), ← h]
  linear_combination (norm := ring_nf) CharTwo.add_self_eq_zero (pathParity W (names s) g)

/-- **The colour changes across a sheet by the parity of the region crossed.** -/
theorem gapParity_succ (hW : IsEvenAtCurves W names n)
    (hT : ∀ s, Nat.count (fun i => names s i = true) n = T) {k h : ℕ} (hk : k < n)
    (hh : h ≤ 2 * T) (hlo : ∃ s, stackHeight (names s) k ≤ h)
    (hhi : ∃ s, h ≤ stackHeight (names s) k) (s : ι) :
    gapParity W T (names s) (k + 1) ((h + 1) / 2) =
      gapParity W T (names s) k (h / 2) + W k h := by
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨b, hb⟩ := hhi
  rw [gapParity_eq hW hT s a (g := k + 1) hk ((h + 1) / 2), gapParity_eq hW hT s a hk.le (h / 2)]
  have hadd := add_eq_stripsBetween hW hk
    (h := stackHeight (names a) k) (h' := h) (by omega) hh ⟨a, le_rfl, ha⟩ ⟨b, ha.trans hb, hb⟩
  rw [(stackHeight_halves _ _).1, (stackHeight_halves _ _).2] at hadd
  rw [gapParity, gapParity, pathParity, Finset.sum_range_succ, ← pathParity]
  linear_combination (norm := ring_nf) hadd - CharTwo.add_self_eq_zero (W k h) +
    CharTwo.add_self_eq_zero (stripsBetween W T (k + 1)
      (Nat.count (fun i => names a i = true) (k + 1)) ((h + 1) / 2))

end NormalSurfaces.Haken
