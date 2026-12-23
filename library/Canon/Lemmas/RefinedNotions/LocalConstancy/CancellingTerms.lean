/-
Sums of integral multiples whose coefficients cancel.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Abel

/-!
# Sums with cancelling coefficients

A sum of integral multiples of the values of a function is zero for every function if the
coefficients of each argument add up to zero. For lists of some thousand terms this is decided by
collecting the coefficients in a search tree.

## Main results

* `RefinedNotions.LocalConstancy.sum_eq_zero_of_cancels`: the sum is zero.
-/

namespace RefinedNotions.LocalConstancy

variable {K : Type*}

/-- The coefficients in a tree are zero. -/
def isZeroTree : BinaryTree (K × ℤ) → Bool
  | .nil => true
  | .node t l r => t.2 == 0 && isZeroTree l && isZeroTree r

/-- The sum of the multiples in a tree. -/
def treeSum {A : Type*} [AddCommGroup A] (f : K → A) : BinaryTree (K × ℤ) → A
  | .nil => 0
  | .node t l r => t.2 • f t.1 + treeSum f l + treeSum f r

theorem treeSum_eq_zero {A : Type*} [AddCommGroup A] (f : K → A) :
    ∀ T : BinaryTree (K × ℤ), isZeroTree T = true → treeSum f T = 0
  | .nil, _ => rfl
  | .node t l r, h => by
    simp only [isZeroTree, Bool.and_eq_true, beq_iff_eq] at h
    rw [treeSum, h.1.1, zero_zsmul, treeSum_eq_zero f l h.1.2, treeSum_eq_zero f r h.2, add_zero,
      add_zero]

variable [DecidableEq K]

/-- Add a multiple to a search tree, ordered by the function `hash`. -/
def insertTerm (hash : K → ℕ) (t : K × ℤ) (T : BinaryTree (K × ℤ)) : BinaryTree (K × ℤ) :=
  BinaryTree.rec (motive := fun _ => BinaryTree (K × ℤ)) (.node t .nil .nil) (fun u l r l' r' =>
    bif (hash t.1).blt (hash u.1) then .node u l' r
    else bif (hash u.1).blt (hash t.1) then .node u l r'
    else if t.1 = u.1 then .node (u.1, u.2 + t.2) l r
    else .node u l r') T

/-- The coefficients of each argument in a list add up to zero. -/
def cancels (hash : K → ℕ) (L : List (K × ℤ)) : Bool :=
  isZeroTree (L.foldl (fun T t => insertTerm hash t T) .nil)

variable {A : Type*} [AddCommGroup A] (f : K → A)

theorem treeSum_insertTerm (hash : K → ℕ) (t : K × ℤ) (T : BinaryTree (K × ℤ)) :
    treeSum f (insertTerm hash t T) = t.2 • f t.1 + treeSum f T := by
  induction T with
  | nil => simp [insertTerm, treeSum]
  | node u l r hl hr =>
    have h : insertTerm hash t (.node u l r) =
        bif (hash t.1).blt (hash u.1) then .node u (insertTerm hash t l) r
        else bif (hash u.1).blt (hash t.1) then .node u l (insertTerm hash t r)
        else if t.1 = u.1 then .node (u.1, u.2 + t.2) l r
        else .node u l (insertTerm hash t r) := rfl
    rw [h]
    cases (hash t.1).blt (hash u.1) with
    | true => simp only [cond_true, treeSum, hl]; abel
    | false =>
      cases (hash u.1).blt (hash t.1) with
      | true => simp only [cond_true, cond_false, treeSum, hr]; abel
      | false =>
        simp only [cond_false]
        split_ifs with h'
        · simp only [treeSum, h', add_zsmul]; abel
        · simp only [treeSum, hr]; abel

/-- **A sum with cancelling coefficients is zero**, for every function. -/
theorem sum_eq_zero_of_cancels {hash : K → ℕ} {L : List (K × ℤ)} (h : cancels hash L = true) :
    (L.map fun t => t.2 • f t.1).sum = 0 := by
  have key : ∀ (L : List (K × ℤ)) (T : BinaryTree (K × ℤ)),
      treeSum f (L.foldl (fun T t => insertTerm hash t T) T) =
        treeSum f T + (L.map fun t => t.2 • f t.1).sum := fun L => by
    induction L with
    | nil => simp
    | cons t L ih =>
      intro T
      rw [List.foldl_cons, ih, treeSum_insertTerm, List.map_cons, List.sum_cons]
      abel
  have := key L .nil
  rwa [treeSum_eq_zero f _ h, treeSum, zero_add, eq_comm] at this

/-- The same for arguments that are numbered in some way, with the numbers in their place. -/
theorem sum_eq_zero_of_cancels_code {K' : Type*} {code : K' → K} (hcode : code.Injective)
    (f : K' → A) {hash : K → ℕ} {L : List (K' × ℤ)}
    (h : cancels hash (L.map fun t => (code t.1, t.2)) = true) :
    (L.map fun t => t.2 • f t.1).sum = 0 := by
  have := sum_eq_zero_of_cancels (Function.extend code f 0) h
  rw [List.map_map] at this
  rw [← this]
  exact congrArg List.sum (List.map_congr_left fun t _ => by simp [hcode.extend_apply])

end RefinedNotions.LocalConstancy
