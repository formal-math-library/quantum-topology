/-
The determinant of the edge vectors of an ordered simplex.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Frames of edge vectors

The determinant of the images of the edge vectors out of the first vertex of an ordered simplex
changes with the order of the vertices by the sign of the permutation.

## Main definitions

* `TriangulationB.edgeFrameDet`: the determinant.

## Main results

* `TriangulationB.edgeFrameDet_comp_perm`: another order of the vertices.
-/

noncomputable section

namespace TriangulationB

/-- The determinant of the images of the edge vectors out of the first vertex. -/
def edgeFrameDet {N n : ℕ} (L : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : Fin (n + 1) → Fin N) : ℝ :=
  (Matrix.of fun i k : Fin n => L (Pi.single (v k.succ) 1 - Pi.single (v 0) 1) i).det

/-- A permutation of the vertices multiplies the frame determinant by its sign. -/
theorem edgeFrameDet_comp_perm {N n : ℕ} (L : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : Fin (n + 1) → Fin N) (π : Equiv.Perm (Fin (n + 1))) :
    edgeFrameDet L (v ∘ π) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) * edgeFrameDet L v := by
  set M : (Fin (n + 1) → Fin N) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun w =>
    Matrix.of fun k => Fin.cons (1 : ℝ) fun j => L (Pi.single (w k) 1) j
  have h : ∀ w, (M w).det = edgeFrameDet L w := by
    intro w
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k j =>
      if k = 0 then M w 0 j else M w k j - M w 0 j
    rw [Matrix.det_eq_of_forall_row_eq_smul_add_const (B := B)
      (fun k => if k = 0 then 0 else 1) 0 (if_pos rfl) fun k j => by
        by_cases hk : k = 0 <;> simp [B, hk]]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun k _ => by simp [B, M, Fin.succ_ne_zero]]
    refine Eq.trans ?_ (Matrix.det_transpose _)
    simp only [B, M, Matrix.of_apply, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, if_true,
      add_zero]
    congr 1
    ext k j
    simp [Fin.succ_ne_zero, map_sub]
  rw [← h, ← h, ← Matrix.det_permute π (M v)]
  rfl

end TriangulationB

end
