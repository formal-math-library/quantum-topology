/-
The sign of the permutation that sorts a finite sequence.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The sign of the permutation that sorts a sequence

For an injective sequence `w` of `n` elements of a linearly ordered type, `Tuple.sort w` is the
permutation that brings it into increasing order.  Its sign is the determinant of the matrix which
says at which place of the increasing sequence every term stands, and expanding this determinant
gives the sign after a term is deleted.

## Main results

* `Published3.det_eq_sign_sort`: the sign as a determinant.
* `Published3.sign_sort_comp_succAbove`: the sign after a term is deleted.
-/

open Equiv Finset

namespace Published3

variable {α : Type*} [LinearOrder α]

/-- An injective sequence is sorted into the increasing list of its terms. -/
theorem strictMono_comp_sort {n : ℕ} {w : Fin n → α} (hw : Function.Injective w) :
    StrictMono (w ∘ Tuple.sort w) :=
  (Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective)

/-- The sign of the sorting permutation of an injective sequence is the determinant of the matrix
that compares the sequence with the sorted one. -/
theorem det_eq_sign_sort {n : ℕ} {w t : Fin n → α} (hw : Function.Injective w)
    (ht : w ∘ Tuple.sort w = t) :
    (Matrix.of fun i j => if w i = t j then (1 : ℤ) else 0).det = Perm.sign (Tuple.sort w) := by
  subst ht
  have h : (Matrix.of fun i j => if w i = (w ∘ Tuple.sort w) j then (1 : ℤ) else 0) =
      (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Tuple.sort w) := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hw.eq_iff, Matrix.submatrix_apply, id,
      Matrix.one_apply]
  rw [h, Matrix.det_permute', Matrix.det_one, mul_one, Int.cast_id]

/-- Deleting the term of an injective sequence that is the `k`-th one in increasing order changes
the sign of the sorting permutation by the parity of the sum of its two places. -/
theorem sign_sort_comp_succAbove {n : ℕ} {w : Fin (n + 1) → α} (hw : Function.Injective w)
    (k : Fin (n + 1)) :
    (Perm.sign (Tuple.sort w) : ℤ) =
      (-1) ^ (Tuple.sort w k + k : ℕ) *
        Perm.sign (Tuple.sort (w ∘ (Tuple.sort w k).succAbove)) := by
  set σ := Tuple.sort w with hσ
  have hw' : Function.Injective (w ∘ (σ k).succAbove) := hw.comp Fin.succAbove_right_injective
  have ht : (w ∘ (σ k).succAbove) ∘ Tuple.sort (w ∘ (σ k).succAbove) =
      (w ∘ σ) ∘ k.succAbove := by
    refine ((strictMono_comp_sort hw').range_inj
      ((strictMono_comp_sort hw).comp (Fin.strictMono_succAbove k))).1 ?_
    rw [(Tuple.sort _).surjective.range_comp, Set.range_comp, Set.range_comp, Fin.range_succAbove,
      Fin.range_succAbove, Set.image_comp, Set.image_compl_eq σ.bijective, Set.image_singleton]
  rw [← det_eq_sign_sort hw rfl, ← det_eq_sign_sort hw' ht, Matrix.det_succ_row _ (σ k),
    Finset.sum_eq_single k]
  · simp [Matrix.submatrix, Function.comp_def, hσ]
  · intro j _ hj
    simp [hw.eq_iff, hσ, hj.symm]
  · simp

end Published3
