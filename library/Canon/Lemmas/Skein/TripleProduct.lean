/-
The determinant of three vectors of space as a triple product.
-/
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Skein.CoverFrame.Core

/-!
# The triple product

## Main results

* `Skein.basisFun_det_eq_inner_cross`: the determinant of three vectors is their triple product.
-/

open scoped InnerProductSpace

noncomputable section

namespace Skein

/-- The determinant of three vectors of Euclidean three-space in the standard basis is their
triple product. -/
theorem basisFun_det_eq_inner_cross (a b c : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] = ⟪Knot.cross a b, c⟫_ℝ := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three, Knot.inner_eq_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Knot.cross]
  ring

end Skein

end
