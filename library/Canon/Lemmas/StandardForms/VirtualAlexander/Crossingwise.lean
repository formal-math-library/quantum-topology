/-
Determinants of systems with one block of rows for each crossing.
-/
import Canon.Virtual.OrientedDiagram
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Row operations crossing by crossing

A system with one block of rows for each crossing may be changed by combining the rows of each
block.  Here the blocks may be indexed by any finite type, and the weights of the crossings of a
diagram by their sign are multiplied out.

## Main results

* `StandardForms.VirtualAlexander.det_blockwise_mul`: the change of the determinant.
* `StandardForms.VirtualAlexander.prod_weight_by_sign`: the product of two weights by sign.
-/

open Matrix Virtual

namespace StandardForms.VirtualAlexander

variable {R : Type*} [CommRing R]

/-- Replacing the rows of each block by combinations of them multiplies the determinant by the
product of the determinants of the combinations. -/
theorem det_blockwise_mul {C β : Type*} [Fintype C] [DecidableEq C] [Fintype β] [DecidableEq β]
    (e : C → Matrix β β R) (M : Matrix (C × β) (C × β) R) :
    (Matrix.of fun p k => ∑ j, e p.1 p.2 j * M (p.1, j) k).det = (∏ c, (e c).det) * M.det := by
  have h : (Matrix.of fun p k => ∑ j, e p.1 p.2 j * M (p.1, j) k) =
      (blockDiagonal e).submatrix (Equiv.prodComm C β) (Equiv.prodComm C β) * M := by
    ext p k
    rw [of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single p.1]
    · simp [blockDiagonal_apply]
    · intro c _ hc
      simp [blockDiagonal_apply, Ne.symm hc]
    · simp
  rw [h, det_mul, det_submatrix_equiv_self, det_blockDiagonal]

/-- The product over a numbering of the classical crossings of a weight `a` at the positive and `b`
at the negative ones. -/
theorem prod_weight_by_sign (X : OrientedDiagram) {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing)
    (a b : R) :
    (∏ i, if X.code.sign X.orientation (ν i) = 1 then a else b) =
      a ^ (Finset.univ.filter fun c : X.ClassicalCrossing =>
          X.code.sign X.orientation c = 1).card *
        b ^ (Finset.univ.filter fun c : X.ClassicalCrossing =>
          ¬ X.code.sign X.orientation c = 1).card := by
  rw [Equiv.prod_comp ν fun c : X.ClassicalCrossing =>
    if X.code.sign X.orientation c = 1 then a else b]
  simp [Finset.prod_ite]

end StandardForms.VirtualAlexander
