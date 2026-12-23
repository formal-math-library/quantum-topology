import Canon.Torsion.Adjoint
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The adjoint representation is unimodular

## Main results

* `SpineCalculus.det_adjointMatrixHom`, `SpineCalculus.det_adjointPSL`.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace SpineCalculus

/-- The adjoint action has determinant one. -/
theorem det_adjointMatrixHom (g : SL(2, ℂ)) : (Hyperbolic.adjointMatrixHom g).det = 1 := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  simp [Matrix.det_fin_three, Hyperbolic.adjointMatrixHom]
  linear_combination
    ((g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 + (g 0 0 * g 1 1 - g 0 1 * g 1 0) + 1) * hg

/-- The adjoint action of the projective group has determinant one. -/
theorem det_adjointPSL (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    (Hyperbolic.adjointPSL g : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
  induction g using QuotientGroup.induction_on with
  | H g => exact det_adjointMatrixHom g

end SpineCalculus

end
