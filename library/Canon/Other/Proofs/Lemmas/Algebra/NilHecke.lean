import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Abel

/-!
# The idempotent of a nilHecke algebra

In any ring, elements satisfying the nilHecke relations on `n` strands give an idempotent: the
product of the longest word in the crossings and the staircase monomial.
-/

namespace Canon

variable {A : Type*} [Ring A]

/-- Elements `t i` (crossings of the strands `i`, `i + 1`) and `x i` (dots) satisfying the
nilHecke relations on `n` strands, with `x i * t i - t i * x (i + 1) = 1`. -/
structure NilHeckeRelations (n : ℕ) (t x : ℕ → A) : Prop where
  sq : ∀ i, i + 1 < n → t i * t i = 0
  braid : ∀ i, i + 2 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1)
  far : ∀ i j, i + 1 < j → j + 1 < n → Commute (t i) (t j)
  dots : ∀ i j, i < n → j < n → Commute (x i) (x j)
  dot_far : ∀ i j, i + 1 < n → j < n → j ≠ i → j ≠ i + 1 → Commute (t i) (x j)
  dot_cross : ∀ i, i + 1 < n → x i * t i - t i * x (i + 1) = 1
  cross_dot : ∀ i, i + 1 < n → t i * x i - x (i + 1) * t i = 1

/-- The descending word `t (j - 1) * ⋯ * t 0`. -/
def descendingWord (t : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => t j * descendingWord t j

/-- The ascending word `t 0 * ⋯ * t (j - 1)`. -/
def ascendingWord (t : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => ascendingWord t j * t j

/-- A reduced word for the longest permutation of `n` strands. -/
def longestWord (t : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => longestWord t j * descendingWord t j

/-- The product `x 0 * ⋯ * x (j - 1)`. -/
def initialProduct (x : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => initialProduct x j * x j

/-- The staircase monomial, with exponents `n - 1, …, 1, 0`. -/
def staircase (x : ℕ → A) : ℕ → A
  | 0 => 1
  | j + 1 => initialProduct x j * staircase x j

lemma map_longestWord {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (t : ℕ → R) (m : ℕ) :
    f (longestWord t m) = longestWord (fun a => f (t a)) m := by
  induction m with
  | zero => simp [longestWord]
  | succ m ih =>
    have : f (descendingWord t m) = descendingWord (fun a => f (t a)) m := by
      clear ih
      induction m with
      | zero => simp [descendingWord]
      | succ j ih => simp [descendingWord, ih]
    simp [longestWord, ih, this]

lemma map_staircase {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : ℕ → R) (m : ℕ) :
    f (staircase x m) = staircase (fun a => f (x a)) m := by
  induction m with
  | zero => simp [staircase]
  | succ m ih =>
    have : f (initialProduct x m) = initialProduct (fun a => f (x a)) m := by
      clear ih
      induction m with
      | zero => simp [initialProduct]
      | succ j ih => simp [initialProduct, ih]
    simp [staircase, ih, this]

namespace NilHeckeRelations

variable {n : ℕ} {t x : ℕ → A}

lemma mono {m : ℕ} (h : NilHeckeRelations n t x) (hm : m ≤ n) : NilHeckeRelations m t x where
  sq i hi := h.sq i (by omega)
  braid i hi := h.braid i (by omega)
  far i j hij hj := h.far i j hij (by omega)
  dots i j hi hj := h.dots i j (by omega) (by omega)
  dot_far i j hi hj hne hne' := h.dot_far i j (by omega) (by omega) hne hne'
  dot_cross i hi := h.dot_cross i (by omega)
  cross_dot i hi := h.cross_dot i (by omega)

lemma commute_descendingWord (h : NilHeckeRelations n t x) {i j : ℕ} (hj : j < i)
    (hi : i + 1 < n) : Commute (t i) (descendingWord t j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih => exact (h.far j i (by omega) hi).symm.mul_right (ih (by omega))

lemma commute_ascendingWord (h : NilHeckeRelations n t x) {i j : ℕ} (hj : j < i)
    (hi : i + 1 < n) : Commute (t i) (ascendingWord t j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih => exact (ih (by omega)).mul_right (h.far j i (by omega) hi).symm

lemma commute_longestWord (h : NilHeckeRelations n t x) {i j : ℕ} (hj : j ≤ i)
    (hi : i + 1 < n) : Commute (t i) (longestWord t j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih => exact (ih (by omega)).mul_right (h.commute_descendingWord (by omega) hi)

lemma longestWord_eq (h : NilHeckeRelations n t x) {j : ℕ} (hj : j < n) :
    longestWord t (j + 1) = ascendingWord t j * longestWord t j := by
  induction j with
  | zero => simp [longestWord, descendingWord, ascendingWord]
  | succ j ih =>
    have h₁ : longestWord t (j + 2) = longestWord t (j + 1) * (t j * descendingWord t j) := rfl
    conv_rhs => rw [ascendingWord, longestWord, ← mul_assoc, mul_assoc (ascendingWord t j),
      (h.commute_longestWord le_rfl hj).eq, ← mul_assoc, ← ih (by omega), mul_assoc]
    exact h₁

lemma mul_longestWord (h : NilHeckeRelations n t x) {i j : ℕ} (hi : i + 1 < j) (hj : j ≤ n) :
    t i * longestWord t j = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge (i + 1) j with hlt | hge
    · rw [longestWord, ← mul_assoc, ih hlt (by omega), zero_mul]
    · obtain rfl : j = i + 1 := by omega
      rw [h.longestWord_eq (by omega)]
      cases i with
      | zero =>
        rw [ascendingWord, ascendingWord, one_mul, ← mul_assoc, h.sq 0 (by omega), zero_mul]
      | succ i =>
        have hc := h.commute_ascendingWord (i := i + 1) (j := i) (by omega) (by omega)
        calc t (i + 1) * (ascendingWord t (i + 2) * longestWord t (i + 2))
            = t (i + 1) * ascendingWord t i * (t i * (t (i + 1) * longestWord t (i + 2))) := by
              simp only [ascendingWord, mul_assoc]
          _ = ascendingWord t i * (t (i + 1) * t i * t (i + 1) * longestWord t (i + 2)) := by
              rw [hc.eq]; simp only [mul_assoc]
          _ = ascendingWord t i * (t i * t (i + 1) * (t i * longestWord t (i + 2))) := by
              rw [← h.braid i (by omega)]; simp only [mul_assoc]
          _ = 0 := by rw [ih (by omega) (by omega), mul_zero, mul_zero]

lemma commute_initialProduct (h : NilHeckeRelations n t x) {i j : ℕ} (hi : i + 1 < n)
    (hj : j ≤ i) : Commute (t i) (initialProduct x j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih =>
    exact (ih (by omega)).mul_right (h.dot_far i j hi (by omega) (by omega) (by omega))

lemma commute_mul_dots (h : NilHeckeRelations n t x) {i : ℕ} (hi : i + 1 < n) :
    Commute (t i) (x i * x (i + 1)) := by
  have h₁ : t i * x i = 1 + x (i + 1) * t i := sub_eq_iff_eq_add.mp (h.cross_dot i hi)
  have h₂ : t i * x (i + 1) = x i * t i - 1 := by
    rw [← h.dot_cross i hi]; abel
  calc t i * (x i * x (i + 1)) = (1 + x (i + 1) * t i) * x (i + 1) := by rw [← mul_assoc, h₁]
    _ = x (i + 1) + x (i + 1) * (t i * x (i + 1)) := by rw [add_mul, one_mul, mul_assoc]
    _ = x (i + 1) * x i * t i := by
      rw [h₂, mul_sub, mul_one, mul_assoc]; abel
    _ = x i * x (i + 1) * t i := by rw [(h.dots _ _ hi (by omega)).eq]

lemma commute_initialProduct_above (h : NilHeckeRelations n t x) {i j : ℕ} (hi : i + 2 ≤ j)
    (hj : j ≤ n) : Commute (t i) (initialProduct x j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge (i + 1) j with hlt | hge
    · exact (ih (by omega) (by omega)).mul_right
        (h.dot_far i j (by omega) (by omega) (by omega) (by omega))
    · obtain rfl : j = i + 1 := by omega
      rw [initialProduct, initialProduct, mul_assoc]
      exact (h.commute_initialProduct (by omega) le_rfl).mul_right (h.commute_mul_dots (by omega))

lemma ascending_initial_longest (h : NilHeckeRelations n t x) {j N : ℕ} (hj : j < N)
    (hN : N ≤ n) : ascendingWord t j * (initialProduct x j * longestWord t N) =
      longestWord t N := by
  induction j with
  | zero => simp [ascendingWord, initialProduct]
  | succ j ih =>
    have h₁ : t j * x j = 1 + x (j + 1) * t j :=
      sub_eq_iff_eq_add.mp (h.cross_dot j (by omega))
    calc ascendingWord t (j + 1) * (initialProduct x (j + 1) * longestWord t N)
        = ascendingWord t j * ((t j * initialProduct x j) * (x j * longestWord t N)) := by
          simp only [ascendingWord, initialProduct, mul_assoc]
      _ = ascendingWord t j * (initialProduct x j * ((t j * x j) * longestWord t N)) := by
          rw [(h.commute_initialProduct (by omega) le_rfl).eq]; simp only [mul_assoc]
      _ = ascendingWord t j * (initialProduct x j * longestWord t N) := by
          rw [h₁, add_mul, one_mul, mul_assoc, h.mul_longestWord (by omega) hN, mul_zero, add_zero]
      _ = _ := ih (by omega)

lemma longestWord_staircase_longestWord (h : NilHeckeRelations n t x) :
    longestWord t n * staircase x n * longestWord t n = longestWord t n := by
  induction n with
  | zero => simp [longestWord, staircase]
  | succ n ih =>
    have hc : ∀ j ≤ n, Commute (longestWord t j) (initialProduct x n) := by
      intro j hj
      induction j with
      | zero => exact Commute.one_left _
      | succ j ihj =>
        refine (ihj (by omega)).mul_left ?_
        clear ihj
        have : ∀ l ≤ j, Commute (descendingWord t l) (initialProduct x n) := by
          intro l hl
          induction l with
          | zero => exact Commute.one_left _
          | succ l ihl =>
            exact (h.commute_initialProduct_above (by omega) (by omega)).mul_left (ihl (by omega))
        exact this j le_rfl
    calc longestWord t (n + 1) * staircase x (n + 1) * longestWord t (n + 1)
        = ascendingWord t n * ((longestWord t n * initialProduct x n) *
            (staircase x n * (longestWord t n * descendingWord t n))) := by
          conv_lhs => enter [1, 1]; rw [h.longestWord_eq n.lt_succ_self]
          simp only [staircase, longestWord, mul_assoc]
      _ = ascendingWord t n * (initialProduct x n *
            ((longestWord t n * staircase x n * longestWord t n) * descendingWord t n)) := by
          rw [(hc n le_rfl).eq]; simp only [mul_assoc]
      _ = longestWord t (n + 1) := by
          rw [ih (h.mono n.le_succ)]
          exact h.ascending_initial_longest n.lt_succ_self le_rfl

/-- An additive map that reverses products and fixes `1` carries the relations to those of the
reflected strands, the crossings changing sign. -/
lemma reflect {B : Type*} [Ring B] (h : NilHeckeRelations n t x) (f : A →+ B) (h1 : f 1 = 1)
    (hf : ∀ a b, f (a * b) = f b * f a) :
    NilHeckeRelations n (fun i => -f (t (n - 2 - i))) (fun i => f (x (n - 1 - i))) where
  sq i hi := by rw [neg_mul_neg, ← hf, h.sq _ (by omega), map_zero]
  braid i hi := by
    have e : n - 2 - i = n - 2 - (i + 1) + 1 := by omega
    simp only [neg_mul, mul_neg, neg_neg, ← hf]
    rw [e, ← mul_assoc, ← mul_assoc, h.braid _ (by omega)]
  far i j hij hj := by
    refine Commute.neg_left (Commute.neg_right ?_)
    show f _ * f _ = f _ * f _
    rw [← hf, ← hf, (h.far (n - 2 - j) (n - 2 - i) (by omega) (by omega)).eq]
  dots i j hi hj := by
    show f _ * f _ = f _ * f _
    rw [← hf, ← hf, (h.dots (n - 1 - i) (n - 1 - j) (by omega) (by omega)).eq]
  dot_far i j hi hj hne hne' := by
    refine Commute.neg_left ?_
    show f _ * f _ = f _ * f _
    rw [← hf, ← hf, (h.dot_far (n - 2 - i) (n - 1 - j) (by omega) (by omega) (by omega)
      (by omega)).eq]
  dot_cross i hi := by
    rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← hf, ← hf, ← map_sub,
      show n - 1 - i = n - 2 - i + 1 by omega, show n - 1 - (i + 1) = n - 2 - i by omega,
      h.dot_cross _ (by omega), h1]
  cross_dot i hi := by
    rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← hf, ← hf, ← map_sub,
      show n - 1 - i = n - 2 - i + 1 by omega, show n - 1 - (i + 1) = n - 2 - i by omega,
      h.cross_dot _ (by omega), h1]

/-- The product of the longest word and the staircase monomial is idempotent. -/
lemma isIdempotentElem (h : NilHeckeRelations n t x) :
    IsIdempotentElem (longestWord t n * staircase x n) := by
  rw [IsIdempotentElem, ← mul_assoc, h.longestWord_staircase_longestWord]

end NilHeckeRelations

end Canon
