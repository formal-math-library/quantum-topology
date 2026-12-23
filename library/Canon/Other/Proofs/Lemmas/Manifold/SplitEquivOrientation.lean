import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.LensSpace.Orientation

/-!
# The coordinates of space as those of the cover of the solid torus

Reading `ℝ³` as `ℝ × ℂ` preserves the orientation.
-/

noncomputable section

open Module

namespace Canon.SolidTorus

/-- The coordinates of space as those of the cover of the solid torus preserve the orientation. -/
lemma preservesOrientation_splitEquiv :
    PreservesOrientation (UnknotTube.splitEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).toLinearMap (euclideanOrientation 3)
      coverOrientation := by
  have h : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  rw [euclideanOrientation, coverOrientation, Basis.orientation, Basis.orientation,
    preservesOrientation_rayOfNeZero_iff _ _ h
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)), Basis.det_self, one_mul]
  refine lt_of_lt_of_eq one_pos ((Basis.det_self _).symm.trans (congrArg _ (funext fun i => ?_)))
  have key : ∀ k : Fin 3, coverBasis k =
      UnknotTube.splitEquiv (EuclideanSpace.single k (1 : ℝ)) := fun k => by
    fin_cases k <;> refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp [UnknotTube.splitEquiv, coverBasis, Basis.coe_ofEquivFun]
  simp [frameMap, key]

end Canon.SolidTorus
