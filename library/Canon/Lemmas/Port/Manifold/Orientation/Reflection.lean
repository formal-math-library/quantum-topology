import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.LinearOrientation
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation

/-!
# Choosing the sense of rotation of a plane parametrisation by a reflection

Either a parametrisation of a surface or its composite with a reflection has a given sense of
rotation at the centre.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Port

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A parametrisation centred at a point or its composite with a given reflection has a given
sense of rotation. -/
lemma preservesOrientationAt_or_comp (o : ManifoldOrientation (𝓡 2) M)
    {c : EuclideanSpace ℝ (Fin 2) → M}
    (hc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c 0)
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : LinearMap.det T.toLinearEquiv.toLinearMap = -1) :
    PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o c 0 ∨
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (c ∘ T) 0 := by
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
    (bijective_differential hc (by simp)) with h | h
  · exact .inl h
  refine .inr ?_
  let R : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
      T.toContinuousLinearEquiv.toDiffeomorph
  have hR0 : R 0 = 0 := map_zero T
  have hcT : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c ∘ R) 0 :=
    (R.isLocalDiffeomorph 0).comp (g := c) (hg := hR0.symm ▸ hc)
  refine (preservesOrientationAt_or_neg (bijective_differential hcT (by simp))
    ).resolve_right fun hneg => ?_
  have hR : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p)
      (ManifoldOrientation.ofVectorSpace p) R 0 := by
    refine PreservesOrientationAt.of_comp_left (g := c) (o'' := -o) ?_ hneg ?_
      (R.mdifferentiable (by simp) 0)
    · rw [hR0]; exact h
    · rw [hR0]; exact hc.contMDiffAt.mdifferentiableAt (by simp)
  unfold PreservesOrientationAt differential at hR
  rw [mfderiv_eq_fderiv] at hR
  have hpos := (preservesOrientation_self_iff_det_pos _ p).1 hR
  have hd : fderiv ℝ (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0 =
      (T.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    T.toContinuousLinearEquiv.fderiv
  rw [hd] at hpos
  linarith [show LinearMap.det (T.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)).toLinearMap = -1 from hdet]

end Port
