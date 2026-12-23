import Canon.Other.Proofs.Lemmas.Algebra.NilHecke
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cycles next to the longest word of a nilHecke algebra

The longest word on `m + 1` strands factors through the longest word on either block of `m`
neighbouring strands and a cycle. Between the longest word and a cycle, a power `p ≤ m` of the dot
on the moving strand vanishes unless `p = m`, and then it is a sign.

## Main statements

* `Canon.NilHeckeRelations.longestWord_mul_pow_descendingWord`,
  `Canon.NilHeckeRelations.longestWord_mul_pow_ascendingWord`: powers of the moving dot.
-/

namespace Canon

open Finset

variable {A : Type*} [Ring A]

section words

variable {c : A} {f g : ℕ → A}

lemma semiconjBy_descendingWord :
    ∀ {j : ℕ}, (∀ p < j, SemiconjBy c (f p) (g p)) →
      SemiconjBy c (descendingWord f j) (descendingWord g j)
  | 0, _ => SemiconjBy.one_right c
  | j + 1, h => (h j (by omega)).mul_right (semiconjBy_descendingWord fun p hp => h p (by omega))

lemma semiconjBy_longestWord :
    ∀ {j : ℕ}, (∀ p, p + 1 < j → SemiconjBy c (f p) (g p)) →
      SemiconjBy c (longestWord f j) (longestWord g j)
  | 0, _ => SemiconjBy.one_right c
  | j + 1, h => (semiconjBy_longestWord fun p hp => h p (by omega)).mul_right
      (semiconjBy_descendingWord fun p hp => h p (by omega))

lemma semiconjBy_initialProduct :
    ∀ {j : ℕ}, (∀ p < j, SemiconjBy c (f p) (g p)) →
      SemiconjBy c (initialProduct f j) (initialProduct g j)
  | 0, _ => SemiconjBy.one_right c
  | j + 1, h => (semiconjBy_initialProduct fun p hp => h p (by omega)).mul_right (h j (by omega))

lemma semiconjBy_staircase :
    ∀ {j : ℕ}, (∀ p, p + 1 < j → SemiconjBy c (f p) (g p)) →
      SemiconjBy c (staircase f j) (staircase g j)
  | 0, _ => SemiconjBy.one_right c
  | j + 1, h => (semiconjBy_initialProduct fun p hp => h p (by omega)).mul_right
      (semiconjBy_staircase fun p hp => h p (by omega))

lemma semiconjBy_ascendingWord :
    ∀ {j : ℕ}, (∀ p < j, SemiconjBy c (f p) (g p)) →
      SemiconjBy c (ascendingWord f j) (ascendingWord g j)
  | 0, _ => SemiconjBy.one_right c
  | j + 1, h => (semiconjBy_ascendingWord fun p hp => h p (by omega)).mul_right (h j (by omega))

/-- The longest word depends on its own crossings only. -/
lemma longestWord_congr {j : ℕ} (h : ∀ p, p + 1 < j → f p = g p) :
    longestWord f j = longestWord g j := by
  simpa [SemiconjBy] using semiconjBy_longestWord (c := (1 : A)) (f := f) (g := g) (j := j)
    fun p hp => by simp [SemiconjBy, h p hp]

/-- The staircase depends on its own dots only. -/
lemma staircase_congr {j : ℕ} (h : ∀ p, p + 1 < j → f p = g p) :
    staircase f j = staircase g j := by
  simpa [SemiconjBy] using semiconjBy_staircase (c := (1 : A)) (f := f) (g := g) (j := j)
    fun p hp => by simp [SemiconjBy, h p hp]

lemma ascendingWord_succ_eq (t : ℕ → A) :
    ∀ j, ascendingWord t (j + 1) = t 0 * ascendingWord (fun p => t (p + 1)) j
  | 0 => by simp [ascendingWord]
  | j + 1 => by
    rw [ascendingWord, ascendingWord_succ_eq t j, mul_assoc]
    rfl

/-- An additive map that carries left multiplication by letters to left multiplication by letters
does the same with descending words. -/
lemma map_descendingWord_mul {B : Type*} [Ring B] (F : A →+ B) {u : ℕ → B} :
    ∀ {j : ℕ}, (∀ p < j, ∀ z, F (f p * z) = u p * F z) →
      ∀ z, F (descendingWord f j * z) = descendingWord u j * F z
  | 0, _, z => by simp [descendingWord]
  | j + 1, h, z => by
    rw [descendingWord, descendingWord, mul_assoc, mul_assoc, h j (by omega),
      map_descendingWord_mul F (fun p hp => h p (by omega))]

lemma map_longestWord_mul {B : Type*} [Ring B] (F : A →+ B) {u : ℕ → B} :
    ∀ {j : ℕ}, (∀ p, p + 1 < j → ∀ z, F (f p * z) = u p * F z) →
      ∀ z, F (longestWord f j * z) = longestWord u j * F z
  | 0, _, z => by simp [longestWord]
  | j + 1, h, z => by
    rw [longestWord, longestWord, mul_assoc, mul_assoc,
      map_longestWord_mul F (fun p hp => h p (by omega)),
      map_descendingWord_mul F (fun p hp => h p (by omega))]

lemma map_staircase_mul {B : Type*} [Ring B] (F : A →+ B) {u : ℕ → B} :
    ∀ {j : ℕ}, (∀ p < j, ∀ z, F (f p * z) = u p * F z) →
      ∀ z, F (staircase f j * z) = staircase u j * F z
  | 0, _, z => by simp [staircase]
  | j + 1, h, z => by
    have hi : ∀ {l : ℕ}, l ≤ j → ∀ z, F (initialProduct f l * z) = initialProduct u l * F z := by
      intro l hl
      induction l with
      | zero => simp [initialProduct]
      | succ l ih =>
        intro z
        rw [initialProduct, initialProduct, mul_assoc, mul_assoc, ih (by omega),
          h l (by omega)]
    rw [staircase, staircase, mul_assoc, mul_assoc, hi le_rfl,
      map_staircase_mul F (fun p hp => h p (by omega))]

end words

namespace NilHeckeRelations

variable {n : ℕ} {t x : ℕ → A}

/-- The relations on all but the first strand. -/
lemma shift (h : NilHeckeRelations (n + 1) t x) :
    NilHeckeRelations n (fun p => t (p + 1)) (fun p => x (p + 1)) where
  sq i hi := h.sq _ (by omega)
  braid i hi := h.braid (i + 1) (by omega)
  far i j hij hj := h.far _ _ (by omega) (by omega)
  dots i j hi hj := h.dots _ _ (by omega) (by omega)
  dot_far i j hi hj hne hne' := h.dot_far _ _ (by omega) (by omega) (by omega) (by omega)
  dot_cross i hi := h.dot_cross (i + 1) (by omega)
  cross_dot i hi := h.cross_dot (i + 1) (by omega)

lemma semiconjBy_descending_succ (h : NilHeckeRelations n t x) :
    ∀ {j i : ℕ}, i + 1 < j → j < n → SemiconjBy (descendingWord t j) (t (i + 1)) (t i)
  | 0, _, hi, _ => by omega
  | j + 1, i, hi, hj => by
    rcases Nat.lt_or_ge (i + 1) j with hlt | hge
    · exact SemiconjBy.mul_left (h.far i j hlt (by omega)).symm
        (h.semiconjBy_descending_succ hlt (by omega))
    · obtain rfl : j = i + 1 := by omega
      have hc := h.commute_descendingWord (i := i + 1) (j := i) (by omega) (by omega)
      show descendingWord t (i + 2) * t (i + 1) = t i * descendingWord t (i + 2)
      rw [descendingWord, descendingWord]
      simp only [mul_assoc]
      rw [← hc.eq]
      simp only [← mul_assoc]
      rw [h.braid i (by omega)]

lemma semiconjBy_ascending_succ (h : NilHeckeRelations n t x) :
    ∀ {j i : ℕ}, i + 1 < j → j < n → SemiconjBy (ascendingWord t j) (t i) (t (i + 1))
  | 0, _, hi, _ => by omega
  | j + 1, i, hi, hj => by
    rcases Nat.lt_or_ge (i + 1) j with hlt | hge
    · exact SemiconjBy.mul_left (h.semiconjBy_ascending_succ hlt (by omega))
        (h.far i j hlt (by omega)).symm
    · obtain rfl : j = i + 1 := by omega
      have hc := h.commute_ascendingWord (i := i + 1) (j := i) (by omega) (by omega)
      show ascendingWord t (i + 2) * t i = t (i + 1) * ascendingWord t (i + 2)
      rw [ascendingWord, ascendingWord]
      simp only [mul_assoc]
      rw [← mul_assoc (t (i + 1)), hc.eq, mul_assoc, ← mul_assoc (t i) (t (i + 1)) (t i),
        h.braid i (by omega)]
      simp only [mul_assoc]

lemma longestWord_eq_descending (h : NilHeckeRelations n t x) {m : ℕ} (hm : m < n) :
    longestWord t (m + 1) = descendingWord t m * longestWord (fun p => t (p + 1)) m := by
  cases m with
  | zero => simp [longestWord, descendingWord]
  | succ m =>
    rw [longestWord]
    exact (semiconjBy_longestWord fun p hp => h.semiconjBy_descending_succ hp hm).eq.symm

lemma longestWord_eq_ascending (h : NilHeckeRelations n t x) {m : ℕ} (hm : m < n) :
    longestWord t (m + 1) = longestWord (fun p => t (p + 1)) m * ascendingWord t m := by
  rw [h.longestWord_eq hm]
  exact (semiconjBy_longestWord fun p hp => h.semiconjBy_ascending_succ hp hm).eq

/-- The longest word is annihilated on the right by every crossing. -/
lemma longestWord_mul (h : NilHeckeRelations n t x) :
    ∀ {i j : ℕ}, i + 1 < j → j ≤ n → longestWord t j * t i = 0
  | i, 0, hi, _ => by omega
  | 0, 1, hi, _ => by omega
  | 0, j + 2, _, hj => by
    rw [h.longestWord_eq_descending (by omega), mul_assoc]
    induction j with
    | zero => simp [longestWord, descendingWord, h.sq 0 (by omega)]
    | succ j ih =>
      rw [← mul_assoc, ← h.longestWord_eq_descending (by omega), longestWord, mul_assoc]
      have : descendingWord t (j + 2) * t 0 = 0 := by
        clear ih
        induction j with
        | zero => simp [descendingWord, mul_assoc, h.sq 0 (by omega)]
        | succ j ihj => rw [descendingWord, mul_assoc, ihj (by omega) (by omega), mul_zero]
      rw [this, mul_zero]
  | i + 1, j + 1, hi, hj => by
    rw [longestWord, mul_assoc, (h.semiconjBy_descending_succ (j := j) (by omega) (by omega)).eq,
      ← mul_assoc, h.longestWord_mul (by omega) (by omega), zero_mul]

/-- The longest word is a left multiple of each of its crossings. -/
lemma longestWord_eq_mul (h : NilHeckeRelations n t x) {i j : ℕ} (hi : i + 1 < j) (hj : j ≤ n) :
    longestWord t j = -(longestWord t j * x (i + 1)) * t i := by
  have h1 := congrArg (longestWord t j * ·) (h.cross_dot i (by omega))
  simp only [mul_one, mul_sub, ← mul_assoc, h.longestWord_mul hi hj, zero_mul, zero_sub] at h1
  rw [neg_mul, h1]

/-- The longest word is a right multiple of each of its crossings. -/
lemma longestWord_eq_mul' (h : NilHeckeRelations n t x) {i j : ℕ} (hi : i + 1 < j) (hj : j ≤ n) :
    longestWord t j = t i * -(x (i + 1) * longestWord t j) := by
  have h1 := congrArg (· * longestWord t j) (h.dot_cross i (by omega))
  simp only [one_mul, sub_mul, mul_assoc, h.mul_longestWord hi hj, mul_zero, zero_sub] at h1
  rw [mul_neg, h1]

lemma longestWord_staircase_longestWord_succ (h : NilHeckeRelations (n + 1) t x) :
    longestWord t (n + 1) * staircase x n * longestWord t n = longestWord t (n + 1) := by
  rw [h.longestWord_eq n.lt_succ_self, mul_assoc (ascendingWord t n), mul_assoc,
    (h.mono n.le_succ).longestWord_staircase_longestWord]

lemma longestWord_staircase_longestWord_shift (h : NilHeckeRelations (n + 1) t x) :
    longestWord t (n + 1) * staircase (fun p => x (p + 1)) n *
      longestWord (fun p => t (p + 1)) n = longestWord t (n + 1) := by
  rw [h.longestWord_eq_descending n.lt_succ_self, mul_assoc (descendingWord t n), mul_assoc,
    h.shift.longestWord_staircase_longestWord]

lemma shift_longestWord_staircase_longestWord (h : NilHeckeRelations (n + 1) t x) :
    longestWord (fun p => t (p + 1)) n * staircase (fun p => x (p + 1)) n *
      longestWord t (n + 1) = longestWord t (n + 1) := by
  rw [h.longestWord_eq_ascending n.lt_succ_self, ← mul_assoc,
    h.shift.longestWord_staircase_longestWord]

/-- A dot moved through a crossing of strands of one colour, from the right strand. -/
lemma pow_dot_mul_cross (h : NilHeckeRelations n t x) {i : ℕ} (hi : i + 1 < n) :
    ∀ p, x (i + 1) ^ p * t i =
      t i * x i ^ p - ∑ r ∈ range p, x (i + 1) ^ r * x i ^ (p - 1 - r)
  | 0 => by simp
  | p + 1 => by
    have h1 : x (i + 1) * t i = t i * x i - 1 := by rw [← h.cross_dot i hi]; abel
    have h2 : ∑ r ∈ range p, x (i + 1) ^ (r + 1) * x i ^ (p + 1 - 1 - (r + 1)) =
        x (i + 1) * ∑ r ∈ range p, x (i + 1) ^ r * x i ^ (p - 1 - r) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by
        rw [← mul_assoc, ← pow_succ', show p + 1 - 1 - (r + 1) = p - 1 - r by omega]
    rw [sum_range_succ', h2, pow_succ', mul_assoc, pow_dot_mul_cross h hi p, mul_sub, ← mul_assoc,
      h1, sub_mul, one_mul, mul_assoc, ← pow_succ']
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    abel

/-- A dot moved through a crossing of strands of one colour, from the left strand. -/
lemma pow_dot_mul_cross' (h : NilHeckeRelations n t x) {i : ℕ} (hi : i + 1 < n) :
    ∀ p, x i ^ p * t i =
      t i * x (i + 1) ^ p + ∑ r ∈ range p, x i ^ r * x (i + 1) ^ (p - 1 - r)
  | 0 => by simp
  | p + 1 => by
    have h1 : x i * t i = t i * x (i + 1) + 1 := by rw [← h.dot_cross i hi]; abel
    have h2 : ∑ r ∈ range p, x i ^ (r + 1) * x (i + 1) ^ (p + 1 - 1 - (r + 1)) =
        x i * ∑ r ∈ range p, x i ^ r * x (i + 1) ^ (p - 1 - r) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by
        rw [← mul_assoc, ← pow_succ', show p + 1 - 1 - (r + 1) = p - 1 - r by omega]
    rw [sum_range_succ', h2, pow_succ', mul_assoc, pow_dot_mul_cross' h hi p, mul_add, ← mul_assoc,
      h1, add_mul, one_mul, mul_assoc, ← pow_succ']
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    abel

/-- Between the longest word and the cycle moving the last strand to the front, `p ≤ m` dots on
that strand vanish unless `p = m`. -/
theorem longestWord_mul_pow_descendingWord (h : NilHeckeRelations n t x) :
    ∀ {m p : ℕ}, m < n → p ≤ m →
      longestWord t (m + 1) * (x m ^ p * descendingWord t m) =
        if p = m then (-1) ^ m * longestWord t (m + 1) else 0
  | 0, p, _, hp => by
    obtain rfl : p = 0 := by omega
    simp [descendingWord]
  | m + 1, p, hm, hp => by
    have hc : Commute (x (m + 1)) (descendingWord t m) :=
      (semiconjBy_descendingWord fun q hq =>
        (h.dot_far q (m + 1) (by omega) hm (by omega) (by omega)).symm)
    have hterm : ∀ r ∈ range p, longestWord t (m + 2) *
        (x (m + 1) ^ r * x m ^ (p - 1 - r) * descendingWord t m) =
          if r = 0 ∧ p = m + 1 then (-1) ^ m * longestWord t (m + 2) else 0 := by
      intro r hr
      rw [mem_range] at hr
      rw [((h.dots (m + 1) m hm (by omega)).pow_pow r _).eq, mul_assoc, (hc.pow_left r).eq,
        ← mul_assoc (x m ^ _), ← mul_assoc, h.longestWord_eq hm,
        mul_assoc (ascendingWord t (m + 1)),
        longestWord_mul_pow_descendingWord h (by omega) (by omega)]
      by_cases he : p - 1 - r = m
      · obtain ⟨rfl, rfl⟩ : r = 0 ∧ p = m + 1 := ⟨by omega, by omega⟩
        rw [if_pos he, if_pos ⟨rfl, rfl⟩, pow_zero, mul_one, ← mul_assoc,
          ← ((Commute.neg_one_left (ascendingWord t (m + 1))).pow_left m).eq, mul_assoc]
      · rw [if_neg he, if_neg (fun hh => he (by omega)), mul_zero, zero_mul]
    rw [descendingWord, ← mul_assoc (x (m + 1) ^ p), h.pow_dot_mul_cross hm, sub_mul, mul_sub,
      ← mul_assoc, ← mul_assoc, h.longestWord_mul (by omega) (by omega), zero_mul, zero_mul,
      zero_sub, sum_mul, mul_sum, sum_congr rfl hterm]
    by_cases hp' : p = m + 1
    · subst hp'
      simp [sum_ite_eq', pow_succ']
    · simp [hp']

/-- Between the longest word and the cycle moving the first strand to the back, `q ≤ m` dots on
that strand vanish unless `q = m`. -/
theorem longestWord_mul_pow_ascendingWord : ∀ {m q n : ℕ} {t x : ℕ → A},
    NilHeckeRelations n t x → m < n → q ≤ m →
      longestWord t (m + 1) * (x 0 ^ q * ascendingWord t m) =
        if q = m then longestWord t (m + 1) else 0
  | 0, q, _, _, _, _, _, hq => by
    obtain rfl : q = 0 := by omega
    simp [ascendingWord]
  | _ + 1, _, 0, _, _, _, hm, _ => by omega
  | m + 1, q, n + 1, t, x, h, hm, hq => by
    have hc : Commute (x 0) (ascendingWord (fun p => t (p + 1)) m) :=
      (semiconjBy_ascendingWord fun p hp =>
        (h.dot_far (p + 1) 0 (by omega) (by omega) (by omega) (by omega)).symm)
    have hterm : ∀ r ∈ range q, longestWord t (m + 2) *
        (x 0 ^ r * x 1 ^ (q - 1 - r) * ascendingWord (fun p => t (p + 1)) m) =
          if r = 0 ∧ q = m + 1 then longestWord t (m + 2) else 0 := by
      intro r hr
      rw [mem_range] at hr
      rw [((h.dots 0 1 (by omega) (by omega)).pow_pow r _).eq, mul_assoc, (hc.pow_left r).eq,
        ← mul_assoc (x 1 ^ _), ← mul_assoc, h.longestWord_eq_descending hm,
        mul_assoc (descendingWord t (m + 1)),
        longestWord_mul_pow_ascendingWord h.shift (by omega) (by omega)]
      by_cases he : q - 1 - r = m
      · obtain ⟨rfl, rfl⟩ : r = 0 ∧ q = m + 1 := ⟨by omega, by omega⟩
        rw [if_pos he, if_pos ⟨rfl, rfl⟩, pow_zero, mul_one]
      · rw [if_neg he, if_neg (fun hh => he (by omega)), mul_zero, zero_mul]
    rw [ascendingWord_succ_eq, ← mul_assoc (x 0 ^ q), h.pow_dot_mul_cross' (by omega), add_mul,
      mul_add, ← mul_assoc, ← mul_assoc, h.longestWord_mul (by omega) (by omega), zero_mul,
      zero_mul, zero_add, sum_mul, mul_sum, sum_congr rfl hterm]
    by_cases hq' : q = m + 1
    · subst hq'
      simp [sum_ite_eq']
    · simp [hq']

end NilHeckeRelations

end Canon
