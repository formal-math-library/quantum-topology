import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeIdeal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The idempotent on `n` strands splits on `n + 1` strands

In a nilHecke algebra on `n + 1` strands the idempotent `e = L n * δ n` of the first `n` strands
is a sum of `n + 1` orthogonal copies of the idempotent `L (n + 1) * δ (n + 1)`, one in each of
the degrees `0, 2, …, 2 n`. The powers of `-x n` are dual to the elementary symmetric polynomials
in the other dots under the divided difference of the cycle.

## Main statements

* `Canon.NilHeckeRelations.ascending_elementary_pow`: the duality.
* `Canon.NilHeckeRelations.sum_splitLeft_mul_splitRight`,
  `Canon.NilHeckeRelations.splitRight_mul_splitLeft`: the decomposition.
-/

namespace Canon

open Finset

variable {A : Type*} [Ring A]

/-- The idempotent `L n * δ n`. -/
def nilHeckeIdempotent (t x : ℕ → A) (n : ℕ) : A := longestWord t n * staircase x n

/-- The projection to the `r`-th copy. -/
def splitLeft (t x : ℕ → A) (n r : ℕ) : A :=
  nilHeckeIdempotent t x n * (-x n) ^ r * nilHeckeIdempotent t x (n + 1)

/-- The inclusion of the `r`-th copy. -/
def splitRight (t x : ℕ → A) (n r : ℕ) : A :=
  longestWord t (n + 1) * elementaryWord x n (n - r) * staircase x n * nilHeckeIdempotent t x n

namespace NilHeckeRelations

variable {n : ℕ} {t x : ℕ → A}

lemma commute_dot_initialProduct (h : NilHeckeRelations n t x) {a : ℕ} (ha : a < n) :
    ∀ j, j ≤ n → Commute (x a) (initialProduct x j)
  | 0, _ => Commute.one_right _
  | j + 1, hj =>
    (commute_dot_initialProduct h ha j (by omega)).mul_right (h.dots a j ha (by omega))

lemma commute_dot_staircase (h : NilHeckeRelations n t x) {a : ℕ} (ha : a < n) :
    ∀ j, j ≤ n → Commute (x a) (staircase x j)
  | 0, _ => Commute.one_right _
  | j + 1, hj => (h.commute_dot_initialProduct ha j (by omega)).mul_right
      (commute_dot_staircase h ha j (by omega))

lemma commute_dot_longestWord (h : NilHeckeRelations n t x) {a : ℕ} (ha : a < n) :
    ∀ j, j ≤ a → Commute (x a) (longestWord t j)
  | 0, _ => Commute.one_right _
  | j + 1, hj => (commute_dot_longestWord h ha j (by omega)).mul_right (by
    have : ∀ l ≤ j, Commute (x a) (descendingWord t l) := by
      intro l hl
      induction l with
      | zero => exact Commute.one_right _
      | succ l ih =>
        exact (h.dot_far l a (by omega) ha (by omega) (by omega)).symm.mul_right (ih (by omega))
    exact this j le_rfl)

lemma commute_elementaryWord_longestWord (h : NilHeckeRelations n t x) {j : ℕ} (hj : j ≤ n)
    (s : ℕ) : ∀ l, l ≤ j → Commute (longestWord t l) (elementaryWord x j s)
  | 0, _ => Commute.one_left _
  | l + 1, hl => (commute_elementaryWord_longestWord h hj s l (by omega)).mul_left (by
    have : ∀ m ≤ l, Commute (descendingWord t m) (elementaryWord x j s) := by
      intro m hm
      induction m with
      | zero => exact Commute.one_left _
      | succ m ih =>
        exact (h.commute_elementaryWord (by omega) j s hj (by omega)).mul_left (ih (by omega))
    exact this l le_rfl)

lemma commute_dot_ascendingWord (h : NilHeckeRelations n t x) {a : ℕ} (ha : a < n) :
    ∀ j, j < a → Commute (x a) (ascendingWord t j)
  | 0, _ => Commute.one_right _
  | j + 1, hj => (commute_dot_ascendingWord h ha j (by omega)).mul_right
      (h.dot_far j a (by omega) ha (by omega) (by omega)).symm

/-- The powers of `-x j` are dual to the elementary symmetric polynomials in `x 0, …, x (j - 1)`
under the word `t 0 * ⋯ * t (j - 1)`. -/
lemma ascending_elementary_pow (h : NilHeckeRelations n t x) {N : ℕ} (hN : N ≤ n) :
    ∀ j, j < N → ∀ a s, s ≤ j →
      ascendingWord t j * (elementaryWord x j a * ((-x j) ^ s * longestWord t N)) =
        if a + s = j then longestWord t N else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ a s hs
    obtain rfl : s = 0 := by omega
    cases a <;> simp [ascendingWord, elementaryWord]
  | succ j ih =>
    intro hj a s hs
    set L := longestWord t N
    set z := -x j
    set w := -x (j + 1)
    let T : ℕ → A := fun s => ∑ p ∈ range s, z ^ p * (w ^ (s - 1 - p) * L)
    have htw : t j * w = z * t j + 1 := by
      have h1 := h.dot_cross j (by omega)
      simp only [w, z, mul_neg, neg_mul]
      rw [← h1]
      abel
    have hzw : Commute z w := ((h.dots j (j + 1) (by omega) (by omega)).neg_left).neg_right
    have hT : ∀ s, t j * (w ^ s * L) = T s := by
      intro s
      induction s with
      | zero => simp [T, L, h.mul_longestWord (i := j) (j := N) (by omega) hN]
      | succ s ihs =>
        rw [pow_succ', mul_assoc, ← mul_assoc (t j), htw, add_mul, one_mul, mul_assoc, ihs]
        simp only [T, mul_sum, ← mul_assoc, ← pow_succ']
        rw [sum_range_succ', add_comm]
        simp only [pow_zero, one_mul, Nat.add_sub_cancel, tsub_zero]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun p hp => ?_
        rw [show s - (p + 1) = s - 1 - p by omega]
    have htz : ∀ s, t j * (x j * (w ^ s * L)) = w ^ s * L - w * T s := by
      intro s
      rw [← mul_assoc, sub_eq_iff_eq_add.mp (h.cross_dot j (by omega)), add_mul, one_mul,
        mul_assoc, hT]
      simp only [w, neg_mul, sub_neg_eq_add]
    have hasc : Commute w (ascendingWord t j) :=
      (h.commute_dot_ascendingWord (by omega) j (by omega)).neg_left
    have hce : ∀ r, Commute w (elementaryWord x j r) := fun r =>
      (h.commute_dot_elementaryWord (j + 1) (by omega) j (by omega) r).neg_left
    have hmove : ∀ (r c : ℕ), ascendingWord t j * (elementaryWord x j r * (w ^ c * L)) =
        if r = j then w ^ c * L else 0 := by
      intro r c
      have h0 := ih (by omega) r 0 (Nat.zero_le j)
      rw [pow_zero, one_mul, add_zero] at h0
      rw [← mul_assoc (elementaryWord x j r), ← ((hce r).pow_left c).eq, mul_assoc, ← mul_assoc,
        ← (hasc.pow_left c).eq, mul_assoc, h0]
      split_ifs <;> simp
    have hmoveT : ∀ (r s b : ℕ), s ≤ j + 1 →
        ascendingWord t j * (elementaryWord x j r * (w ^ b * T s)) =
          if r ≤ j ∧ j < r + s then w ^ (b + (s - 1 - (j - r))) * L else 0 := by
      intro r s b hs
      simp only [T, mul_sum]
      have hterm : ∀ p ∈ range s,
          ascendingWord t j * (elementaryWord x j r * (w ^ b * (z ^ p * (w ^ (s - 1 - p) * L)))) =
            if r + p = j then w ^ (b + (s - 1 - p)) * L else 0 := by
        intro p hp
        rw [mem_range] at hp
        have h0 := ih (by omega) r p (by omega)
        rw [← mul_assoc (w ^ b), ((hzw.pow_pow p b).symm).eq, mul_assoc, ← mul_assoc (w ^ b),
          ← pow_add, ← mul_assoc (z ^ p), (hzw.pow_pow p _).eq, mul_assoc,
          ← mul_assoc (elementaryWord x j r), ← ((hce r).pow_left _).eq, mul_assoc, ← mul_assoc,
          ← (hasc.pow_left _).eq, mul_assoc, h0]
        split_ifs <;> simp [L]
      rw [sum_congr rfl hterm]
      by_cases hr : r ≤ j ∧ j < r + s
      · rw [if_pos hr, sum_eq_single (j - r) (fun p _ hp => if_neg (by omega))
          (fun hp => absurd (mem_range.2 (by omega)) hp), if_pos (by omega)]
      · rw [if_neg hr]
        exact sum_eq_zero fun p hp => if_neg (by rw [mem_range] at hp; omega)
    cases a with
    | zero =>
      have h0 := hmoveT 0 s 0 hs
      simp only [elementaryWord, pow_zero, one_mul, Nat.zero_le, true_and, zero_add,
        Nat.sub_zero] at h0
      rw [elementaryWord, one_mul, ascendingWord, mul_assoc, hT, h0]
      by_cases hsj : s = j + 1
      · subst hsj
        simp [L]
      · rw [if_neg (by omega), if_neg (by omega)]
    | succ a =>
      have hc : ∀ r, Commute (t j) (elementaryWord x j r) := fun r =>
        h.commute_elementaryWord (by omega) j r (by omega) (by omega)
      have e1 : t j * (x j * (elementaryWord x j a * (w ^ s * L))) =
          elementaryWord x j a * (w ^ s * L) - elementaryWord x j a * (w ^ 1 * T s) := by
        have hx := h.commute_dot_elementaryWord j (by omega) j (by omega) a
        rw [← mul_assoc (x j), hx.eq, mul_assoc, ← mul_assoc, (hc a).eq, mul_assoc, htz, mul_sub,
          pow_one]
      have e2 : t j * (elementaryWord x j (a + 1) * (w ^ s * L)) =
          elementaryWord x j (a + 1) * (w ^ 0 * T s) := by
        rw [← mul_assoc, (hc _).eq, mul_assoc, hT, pow_zero, one_mul]
      rw [elementaryWord, ascendingWord, mul_assoc, add_mul, mul_assoc (x j), mul_add, e1, e2,
        mul_add, mul_sub, hmove, hmoveT a s 1 hs, hmoveT (a + 1) s 0 hs]
      rcases Nat.lt_trichotomy a j with hlt | rfl | hgt
      · rw [if_neg hlt.ne]
        by_cases h1 : s = j - a
        · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega),
            show 0 + (s - 1 - (j - (a + 1))) = 0 by omega]
          simp [L]
        · by_cases h2 : j - a < s
          · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
              show 1 + (s - 1 - (j - a)) = 0 + (s - 1 - (j - (a + 1))) by omega]
            simp
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp
      · rw [if_pos rfl]
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · simp [L]
        · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
            show 1 + (s - 1 - (a - a)) = s by omega]
          simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

lemma staircase_longestWord_succ (h : NilHeckeRelations (n + 1) t x) :
    longestWord t n * staircase x n * longestWord t (n + 1) = longestWord t (n + 1) := by
  rw [longestWord, ← mul_assoc, (h.mono n.le_succ).longestWord_staircase_longestWord]

lemma nilHeckeIdempotent_mul_splitLeft (h : NilHeckeRelations (n + 1) t x) (r : ℕ) :
    nilHeckeIdempotent t x n * splitLeft t x n r = splitLeft t x n r := by
  rw [splitLeft, ← mul_assoc, ← mul_assoc, nilHeckeIdempotent,
    ((h.mono n.le_succ).isIdempotentElem).eq]

lemma splitLeft_mul_nilHeckeIdempotent (h : NilHeckeRelations (n + 1) t x) (r : ℕ) :
    splitLeft t x n r * nilHeckeIdempotent t x (n + 1) = splitLeft t x n r := by
  rw [splitLeft, mul_assoc, mul_assoc, (show IsIdempotentElem (nilHeckeIdempotent t x (n + 1)) from
    h.isIdempotentElem).eq, ← mul_assoc]

lemma nilHeckeIdempotent_mul_splitRight (h : NilHeckeRelations (n + 1) t x) (r : ℕ) :
    nilHeckeIdempotent t x (n + 1) * splitRight t x n r = splitRight t x n r := by
  simp only [splitRight, nilHeckeIdempotent, ← mul_assoc]
  rw [h.longestWord_staircase_longestWord]

lemma splitRight_mul_nilHeckeIdempotent (h : NilHeckeRelations (n + 1) t x) (r : ℕ) :
    splitRight t x n r * nilHeckeIdempotent t x n = splitRight t x n r := by
  rw [splitRight, mul_assoc, nilHeckeIdempotent, ((h.mono n.le_succ).isIdempotentElem).eq]

lemma splitLeft_eq (h : NilHeckeRelations (n + 1) t x) (r : ℕ) :
    splitLeft t x n r = (-x n) ^ r * nilHeckeIdempotent t x (n + 1) := by
  have hc : Commute (-x n) (nilHeckeIdempotent t x n) :=
    ((h.commute_dot_longestWord n.lt_succ_self n le_rfl).mul_right
      (h.commute_dot_staircase n.lt_succ_self n n.le_succ)).neg_left
  rw [splitLeft, ← (hc.pow_left r).eq, mul_assoc, nilHeckeIdempotent, nilHeckeIdempotent,
    ← mul_assoc (longestWord t n * staircase x n), h.staircase_longestWord_succ]

/-- The copies are orthogonal. -/
theorem splitRight_mul_splitLeft (h : NilHeckeRelations (n + 1) t x) {r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ n) : splitRight t x n r * splitLeft t x n s =
      if r = s then nilHeckeIdempotent t x (n + 1) else 0 := by
  have hL : Commute (longestWord t n) (elementaryWord x n (n - r)) :=
    h.commute_elementaryWord_longestWord n.le_succ _ n le_rfl
  have hx : Commute (-x n) (longestWord t n) :=
    (h.commute_dot_longestWord n.lt_succ_self n le_rfl).neg_left
  have hd : Commute (-x n) (staircase x n) :=
    (h.commute_dot_staircase n.lt_succ_self n n.le_succ).neg_left
  rw [splitRight, mul_assoc, nilHeckeIdempotent_mul_splitLeft h, h.splitLeft_eq,
    h.longestWord_eq n.lt_succ_self, mul_assoc (ascendingWord t n), hL.eq]
  simp only [nilHeckeIdempotent]
  simp only [mul_assoc]
  rw [← mul_assoc (staircase x n), ← (hd.pow_left s).eq, mul_assoc,
    ← mul_assoc (longestWord t n), ← (hx.pow_left s).eq, mul_assoc,
    ← mul_assoc (staircase x n), ← mul_assoc (longestWord t n), ← mul_assoc (longestWord t n),
    h.staircase_longestWord_succ, ← mul_assoc ((-x n) ^ s), ← mul_assoc (elementaryWord x n _),
    ← mul_assoc, h.ascending_elementary_pow le_rfl n n.lt_succ_self (n - r) s hs]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos (by omega), if_pos rfl]
  · rw [if_neg (by omega), if_neg hrs, zero_mul]

/-- The copies add up to the idempotent on `n` strands. -/
theorem sum_splitLeft_mul_splitRight (h : NilHeckeRelations (n + 1) t x) :
    ∑ r ∈ range (n + 1), splitLeft t x n r * splitRight t x n r = nilHeckeIdempotent t x n := by
  have hterm : ∀ r ∈ range (n + 1), splitLeft t x n r * splitRight t x n r =
      (-x n) ^ r * longestWord t (n + 1) * elementaryWord x n (n - r) *
        (staircase x n * nilHeckeIdempotent t x n) := fun r _ => by
    rw [h.splitLeft_eq, mul_assoc, h.nilHeckeIdempotent_mul_splitRight, splitRight]
    simp only [mul_assoc]
  rw [sum_congr rfl hterm, ← sum_mul, ← h.longestWord_eq_sum, nilHeckeIdempotent, ← mul_assoc]
  exact ((h.mono n.le_succ).isIdempotentElem).eq

end NilHeckeRelations

end Canon
