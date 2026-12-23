/-
A diffeomorphism of the 3-sphere that preserves orientation, after the inverse stereographic
projection, is a positive chart.
-/
import Canon.Lemmas.Knot.PositiveSpaceChart
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Positive charts of the 3-sphere

Let `Φ` be a diffeomorphism of the 3-sphere that preserves orientation.  The frames
`(Φ x, ∂₁, ∂₂, ∂₃)` of `x ↦ Φ (stereoInv x)` have positive determinant at every point of `ℝ³`.

## Main results

* `StandardForms.Blanchfield.det_frame_pos`: the positivity.
-/

open scoped Manifold ContDiff
open Metric

namespace StandardForms.Blanchfield

open Knot

/-- The determinant of the basis of `ℝ⁴` is that of the matrix with the given rows. -/
theorem det_basisFun_cons (a : EuclideanSpace ℝ (Fin 4)) (v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin (3 + 1)) ℝ).toBasis.det (Fin.cons a v) =
      (Matrix.of ![a.ofLp, (v 0).ofLp, (v 1).ofLp, (v 2).ofLp]).det := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> simp [Module.Basis.toMatrix_apply] <;> rfl

/-- **Positivity.**  An orientation preserving diffeomorphism of the sphere, after the inverse
stereographic projection, has positive frames. -/
theorem det_frame_pos (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < (Matrix.of ![(Φ (stereoInv x) : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun y => (Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun y => (Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun y => (Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single 2 1)).ofLp]).det := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContDiff ℝ ∞ fun y => (Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1
      (contMDiff_coe_sphere.comp (Φ.contMDiff.comp contMDiff_stereoInv))
  have hne : ∀ y, _ ≠ (0 : ℝ) := fun y => det_frame_ne_zero
    (f := fun y => (Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4)))
    (fun y => norm_eq_of_mem_sphere _) (hsm.differentiable (by simp) y)
    (injective_fderiv_coe_diffeomorph_stereoInv Φ y)
  have hD : ∀ v, Continuous fun y =>
      fderiv ℝ (fun z => (Φ (stereoInv z) : EuclideanSpace ℝ (Fin 4))) y v := fun v =>
    (hsm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont : Continuous fun y => (Matrix.of ![(Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun z => (Φ (stereoInv z) : EuclideanSpace ℝ (Fin 4))) y
        (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun z => (Φ (stereoInv z) : EuclideanSpace ℝ (Fin 4))) y
        (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun z => (Φ (stereoInv z) : EuclideanSpace ℝ (Fin 4))) y
        (EuclideanSpace.single 2 1)).ofLp]).det := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ j).comp hsm.continuous
    all_goals exact (PiLp.continuous_apply 2 _ j).comp (hD _)
  have hst : MDifferentiableAt (𝓡 3) (𝓡 3) stereoInv (0 : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_stereoInv 0).mdifferentiableAt (by simp)
  have hΦd : MDifferentiableAt (𝓡 3) (𝓡 3) Φ (stereoInv 0) :=
    (Φ.contMDiff _).mdifferentiableAt (by simp)
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      stereoInv 0 := by
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hst, det_basisFun_cons]
    exact det_frame_stereoInv_zero
  have h2 := (hΦ (stereoInv 0)).comp h1 hΦd hst
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 (hΦd.comp 0 hst),
    det_basisFun_cons] at h2
  by_contra hx
  obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hcont ⟨not_lt.1 hx, h2.le⟩
  exact hne y hy

end StandardForms.Blanchfield
