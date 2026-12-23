/-
Mutation of a square matrix with one more row as mutation of a rectangular matrix.
-/
import Canon.Lemmas.Cluster.FiniteType.ChamberDescent

/-!
# Mutation of an exchange matrix with one more row

The proof of the classification of cluster algebras of finite type mutates a square exchange matrix
together with one more row, `Cluster.FiniteType.rowStep`. The official `Cluster.matrixMutation`
mutates rectangular matrices. A square matrix and a row are the same thing as a matrix with one row
more than columns, and under this bijection the first mutation is the second. So the first is the
case of the second in which every row but one is named by a column. Conversely it determines the
mutation of every exchange matrix, one further row at a time.

## Main results

* `SharedLemmas.attachRow`: the bijection.
* `SharedLemmas.attachRow_rowStep`: it carries the one mutation to the other.
* `SharedLemmas.attachRow_rowList`: the same for sequences of mutations.
* `SharedLemmas.rowStep_submatrix`: the mutation of an exchange matrix at a further row.
-/

namespace SharedLemmas

open Cluster Cluster.FiniteType

variable {W : Type*}

/-- A square matrix and a further row are a matrix with one row more than columns. -/
def attachRow : Matrix W W ℤ × (W → ℤ) ≃ Matrix (Option W) W ℤ where
  toFun p := Matrix.of fun i => i.elim p.2 p.1
  invFun B := (B.submatrix some id, B none)
  left_inv _ := rfl
  right_inv B := by
    ext i
    cases i <;> rfl

variable [DecidableEq W]

/-- An exchange matrix whose rows are named by its columns, but for some further rows, is mutated
one further row at a time. -/
theorem rowStep_submatrix {m : Type*} [DecidableEq m] {f : W → m} (hf : f.Injective)
    (B : Matrix m W ℤ) {r : m} (hr : ∀ i, r ≠ f i) (k : W) :
    rowStep (B.submatrix f id, B r) k =
      ((matrixMutation f B k).submatrix f id, matrixMutation f B k r) := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun j => ?_)
  · change matrixMutation id (B.submatrix f id) k i j = matrixMutation f B k (f i) j
    by_cases h : i = k ∨ j = k
    · rw [matrixMutation_of_eq id _ k i j h,
        matrixMutation_of_eq f B k _ j (h.imp_left (congrArg f))]
      rfl
    · rw [not_or] at h
      rw [matrixMutation_of_ne id _ k i j h.1 h.2,
        matrixMutation_of_ne f B k _ j (hf.ne h.1) h.2]
      rfl
  · by_cases hj : j = k
    · exact (if_pos hj).trans (matrixMutation_of_eq f B k r j (.inr hj)).symm
    · exact (if_neg hj).trans (matrixMutation_of_ne f B k r j (hr k) hj).symm

/-- **Mutation of a square matrix with a further row is mutation of the matrix with one row more.**
The further row is named by no column. -/
theorem attachRow_rowStep (p : Matrix W W ℤ × (W → ℤ)) (k : W) :
    attachRow (rowStep p k) = matrixMutation some (attachRow p) k :=
  (Equiv.eq_symm_apply attachRow).mp (rowStep_submatrix (Option.some_injective W) (attachRow p)
    (fun i => (Option.some_ne_none i).symm) k)

/-- A sequence of mutations of a square matrix with a further row is that sequence of mutations of
the matrix with one row more. -/
theorem attachRow_rowList (p : Matrix W W ℤ × (W → ℤ)) (ks : List W) :
    attachRow (rowList p ks) = ks.foldl (matrixMutation some) (attachRow p) := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => exact (ih _).trans (congrArg (List.foldl _ · ks) (attachRow_rowStep p k))

end SharedLemmas
