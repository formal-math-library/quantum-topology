/-
Lower triangular matrices of determinant one.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Lower triangular matrices
-/

open scoped MatrixGroups

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- The lower triangular matrix which moves `∞` to `1 / w`. -/
def lower (w : ℂ) : SL(2, ℂ) := ⟨!![1, 0; w, 1], by simp [Matrix.det_fin_two]⟩

theorem det_eq_one {R : Type*} [CommRing R] (g : SL(2, R)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

theorem lower_apply (w : ℂ) :
    lower w 0 0 = 1 ∧ lower w 0 1 = 0 ∧ lower w 1 0 = w ∧ lower w 1 1 = 1 := by
  simp [lower]

end SurfaceSubgroups.NearlyFuchsian
