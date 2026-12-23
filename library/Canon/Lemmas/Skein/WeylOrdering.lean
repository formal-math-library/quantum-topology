import Canon.Skein.WeylOrdering
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Basic

/-!
# Permutation invariance of the Weyl quantum ordering

The Weyl quantum ordering `Skein.weylOrdering ω a Y` of a monomial `Y 0 * ⋯ * Y (k - 1)` is
unchanged when the factors are permuted, as soon as `Y i * Y j = ω ^ (2 * a i j) • (Y j * Y i)`
and `a` is antisymmetric. The proof goes through words: for a list `l` of indices the element
`Skein.weylWord ω a Y l` is the product of the letters `Y i`, `i ∈ l`, rescaled by the sum of the
`a i j` over the pairs of positions of `l`, and it is invariant under `List.Perm`.

## Main results

* `Skein.weylWord_perm`: invariance of the Weyl ordering of a word under permutations.
* `Skein.weylOrdering_perm`: invariance of `Skein.weylOrdering` under `Equiv.Perm (Fin k)`.
-/

namespace Skein

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {ι : Type*}

/-- The sum of `a x y` over the pairs of entries `x`, `y` of a list with `x` before `y`. -/
def pairSum (a : ι → ι → ℤ) : List ι → ℤ
  | [] => 0
  | x :: l => (l.map (a x)).sum + pairSum a l

/-- The sum over the pairs of the empty list is zero. -/
theorem pairSum_nil (a : ι → ι → ℤ) : pairSum a [] = 0 := rfl

/-- The pairs of `x :: l` are the pairs `(x, y)` with `y` in `l` and the pairs of `l`. -/
theorem pairSum_cons (a : ι → ι → ℤ) (x : ι) (l : List ι) :
    pairSum a (x :: l) = (l.map (a x)).sum + pairSum a l := rfl

/-- The sum over the pairs of a mapped list is the sum of the pulled back function. -/
theorem pairSum_map {κ : Type*} (a : ι → ι → ℤ) (f : κ → ι) (l : List κ) :
    pairSum a (l.map f) = pairSum (fun i j => a (f i) (f j)) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, pairSum_cons, pairSum_cons, ih, List.map_map]
    rfl

/-- The sum of `a i j` over the pairs `i < j` of `Fin k` is the sum over the pairs of the list
`0, 1, …, k - 1`. -/
theorem sum_Ioi_eq_pairSum (k : ℕ) (a : Fin k → Fin k → ℤ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, a i j = pairSum a (List.finRange k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, pairSum_cons, pairSum_map, ← ih]
    congr 1
    · rw [Fin.Ioi_zero_eq_map, Finset.sum_map, List.map_map, Fin.sum_univ_def]
      rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.Ioi_succ, Finset.sum_map]
      rfl

/-- The Weyl quantum ordering of a word `l` in the letters `Y i`: the product of the letters of
`l`, in the order of `l`, multiplied by `ω ^ (-pairSum a l)`. -/
def weylWord (ω : Rˣ) (a : ι → ι → ℤ) (Y : ι → A) (l : List ι) : A :=
  ((ω ^ (-pairSum a l) : Rˣ) : R) • (l.map Y).prod

/-- `Skein.weylOrdering` is the Weyl ordering of the word `0, 1, …, k - 1`. -/
theorem weylOrdering_eq_weylWord (ω : Rˣ) {k : ℕ} (a : Fin k → Fin k → ℤ) (Y : Fin k → A) :
    weylOrdering ω a Y = weylWord ω a Y (List.finRange k) := by
  rw [weylOrdering, weylWord, sum_Ioi_eq_pairSum, List.ofFn_eq_map]

/-- The Weyl ordering of a mapped word is the Weyl ordering of the pulled back letters. -/
theorem weylWord_map {κ : Type*} (ω : Rˣ) (a : ι → ι → ℤ) (Y : ι → A) (f : κ → ι) (l : List κ) :
    weylWord ω a Y (l.map f) = weylWord ω (fun i j => a (f i) (f j)) (Y ∘ f) l := by
  rw [weylWord, weylWord, pairSum_map, List.map_map]

/-- The Weyl ordering of the empty word is `1`. -/
theorem weylWord_nil (ω : Rˣ) (a : ι → ι → ℤ) (Y : ι → A) : weylWord ω a Y [] = 1 := by
  rw [weylWord, pairSum_nil, neg_zero, zpow_zero, Units.val_one, one_smul, List.map_nil,
    List.prod_nil]

/-- The Weyl ordering of `x :: l` in terms of that of `l`. -/
theorem weylWord_cons (ω : Rˣ) (a : ι → ι → ℤ) (Y : ι → A) (x : ι) (l : List ι) :
    weylWord ω a Y (x :: l) =
      ((ω ^ (-(l.map (a x)).sum) : Rˣ) : R) • (Y x * weylWord ω a Y l) := by
  simp only [weylWord, pairSum_cons, List.map_cons, List.prod_cons, neg_add, zpow_add,
    Units.val_mul, mul_smul, mul_smul_comm]

/-- The Weyl quantum ordering of a word does not change when its letters are permuted, provided
that the letters commute up to the powers `ω ^ (2 * a i j)` and `a` is antisymmetric. -/
theorem weylWord_perm (ω : Rˣ) (a : ι → ι → ℤ) (Y : ι → A) (ha : ∀ i j, a j i = -a i j)
    (hY : ∀ i j, Y i * Y j = ((ω ^ (2 * a i j) : Rˣ) : R) • (Y j * Y i)) {l l' : List ι}
    (h : l.Perm l') : weylWord ω a Y l = weylWord ω a Y l' := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [weylWord_cons, weylWord_cons, ih, (h.map (a x)).sum_eq]
  | swap x y l =>
    rw [weylWord_cons, weylWord_cons, weylWord_cons, weylWord_cons]
    simp only [List.map_cons, List.sum_cons, mul_smul_comm, smul_smul, ← mul_assoc]
    rw [hY x y, smul_mul_assoc, smul_smul]
    simp only [← Units.val_mul, ← zpow_add, ha x y]
    congr 3
    ring
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- The Weyl quantum ordering does not depend on the order of the factors: if the `Y i` commute
up to the powers `ω ^ (2 * a i j)` with `a` antisymmetric, then permuting the factors, and the
exponents accordingly, does not change it. -/
theorem weylOrdering_perm (ω : Rˣ) {k : ℕ} (a : Fin k → Fin k → ℤ) (Y : Fin k → A)
    (ha : ∀ i j, a j i = -a i j)
    (hY : ∀ i j, Y i * Y j = ((ω ^ (2 * a i j) : Rˣ) : R) • (Y j * Y i)) (π : Equiv.Perm (Fin k)) :
    weylOrdering ω (fun i j => a (π i) (π j)) (Y ∘ π) = weylOrdering ω a Y := by
  rw [weylOrdering_eq_weylWord, weylOrdering_eq_weylWord, ← weylWord_map]
  exact weylWord_perm ω a Y ha hY (Equiv.Perm.map_finRange_perm π)

end Skein
