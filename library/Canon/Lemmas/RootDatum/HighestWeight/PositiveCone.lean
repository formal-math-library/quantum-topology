import Canon.Lemmas.RootDatum.HighestWeight.PositiveRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The cone of the simple roots

Sums of lists of simple roots: their coefficients are unique, a nonzero one has a positive value
at some simple coroot, and a simple reflection can make one negative only if it is a multiple of
that simple root.

## Main results

* `RootPairing.Base.count_eq_of_rootSum_eq`: uniqueness of the coefficients.
* `RootPairing.Base.exists_pos_coroot'_rootSum`: a positive value at a simple coroot.
* `RootPairing.Base.forall_mem_eq_of_reflection_rootSum`: the multiples of a simple root.
-/

noncomputable section

open Function Finset

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

/-- The sum of a list of simple roots. -/
def rootSum (b : P.Base) (w : List b.support) : X :=
  (w.map fun j : b.support => P.root (j : ι)).sum

variable (b : P.Base)

/-- The sum of a longer list. -/
@[simp] theorem rootSum_cons (i : b.support) (w : List b.support) :
    b.rootSum (i :: w) = P.root i + b.rootSum w := by
  simp [rootSum]

/-- The empty sum. -/
@[simp] theorem rootSum_nil : b.rootSum [] = 0 := by simp [rootSum]

/-- The sum of a concatenation. -/
theorem rootSum_append (v w : List b.support) :
    b.rootSum (v ++ w) = b.rootSum v + b.rootSum w := by
  simp [rootSum]

open Classical in
/-- A list sum is the combination of the simple roots by multiplicities. -/
theorem rootSum_eq_sum_count : ∀ w : List b.support,
    b.rootSum w = ∑ j : b.support, (w.count j : ℤ) • P.root j
  | [] => by simp
  | i :: w => by
    rw [rootSum_cons, rootSum_eq_sum_count w]
    simp only [List.count_cons, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp

open Classical in
/-- Two lists with one sum have the same multiplicities. -/
theorem count_eq_of_rootSum_eq {v w : List b.support} (h : b.rootSum v = b.rootSum w)
    (j : b.support) : v.count j = w.count j := by
  rw [rootSum_eq_sum_count, rootSum_eq_sum_count] at h
  exact_mod_cast Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_root
    (fun j => (v.count j : ℤ)) (fun j => (w.count j : ℤ)) h j

variable [Fintype ι] [P.IsReduced]

/-- The height of a list sum is twice the length. -/
theorem rootSum_height : ∀ w : List b.support,
    P.toLinearMap (b.rootSum w) b.flip.twoRho = 2 * w.length
  | [] => by simp
  | i :: w => by
    rw [rootSum_cons, map_add, LinearMap.add_apply, rootSum_height w,
      b.toLinearMap_root_twoRho_flip i.2, List.length_cons]
    push_cast
    ring

/-- A nonempty list sum has a positive value at some simple coroot. -/
theorem exists_pos_coroot'_rootSum {w : List b.support} (hw : w ≠ []) :
    ∃ i : b.support, 0 < P.coroot' i (b.rootSum w) := by
  by_contra! h
  have key : ∀ y ∈ AddSubmonoid.closure (P.coroot '' b.support),
      P.toLinearMap (b.rootSum w) y ≤ 0 := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact h ⟨i, hi⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; omega
  have hX : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have hY : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have : IsAddTorsionFree Y := .of_isTorsionFree ℤ Y
  have : P.flip.IsReduced := RootPairing.instFlipIsReduced P
  have h2 : P.toLinearMap (b.rootSum w) b.flip.twoRho ≤ 0 := by
    simp only [twoRho, map_sum]
    refine Finset.sum_nonpos fun j hj => key _ ?_
    classical
    simp only [mem_filter, mem_univ, true_and] at hj
    exact root_mem_closure_of_isPos (P := P.flip) b.flip hj
  rw [rootSum_height] at h2
  have := List.length_pos_of_ne_nil hw
  omega

omit [Fintype ι] [P.IsReduced] in
/-- If a simple reflection makes a list sum the negative of one, all letters are that root. -/
theorem forall_mem_eq_of_reflection_rootSum {i : b.support} {v w : List b.support}
    (h : P.reflection i (b.rootSum w) = -b.rootSum v) : ∀ j ∈ w, j = i := by
  classical
  intro j hj
  by_contra hne
  rw [reflection_apply, sub_eq_iff_eq_add, ← sub_eq_neg_add] at h
  rw [rootSum_eq_sum_count, rootSum_eq_sum_count] at h
  set c : ℤ := P.coroot' i (∑ a : b.support, (w.count a : ℤ) • P.root a) with hc
  have h' : ∑ a : b.support, ((w.count a : ℤ) + v.count a) • P.root a =
      ∑ a : b.support, (if a = i then c else 0) • P.root a := by
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [h, sub_add_cancel]
  have := Fintype.linearIndependent_iffₛ.mp b.linearIndepOn_root _ _ h' j
  rw [if_neg hne] at this
  have := List.count_pos_iff.2 hj
  omega

end RootPairing.Base
