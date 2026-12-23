import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Positive frames of space and the triple product
-/

noncomputable section

namespace Canon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The determinant in the standard basis of space is the triple product. -/
theorem basisFun_det_eq_tripleProduct (u v w : Space) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] = tripleProduct u v w := by
  rw [Module.Basis.det_apply, tripleProduct, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

/-- A frame of `ℝ³` has the sign of its triple product. -/
theorem isPositiveFrame_euclideanOrientation_iff (ε : ℤˣ) (u v w : Space)
    (h : Module.finrank ℝ Space = 3) :
    IsPositiveFrame (if ε = 1 then euclideanOrientation 3
      else -euclideanOrientation 3) (![u, v, w] ∘ Fin.cast h) ↔
        0 < ((ε : ℤ) : ℝ) * tripleProduct u v w := by
  have hdet := basisFun_det_eq_tripleProduct u v w
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) with hb
  have hdet' : b.det (![u, v, w] ∘ Fin.cast h) = tripleProduct u v w := by
    rw [hb, Module.Basis.det_reindex, ← hdet]
    rfl
  have ho : euclideanOrientation 3 = b.orientation := rfl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl, ho, Basis.isPositiveFrame_orientation, hdet']; simp
  · rw [if_neg (by decide), ho]
    unfold Module.Basis.orientation
    rw [isPositiveFrame_neg_rayOfNeZero, hdet']
    simp

end Canon
