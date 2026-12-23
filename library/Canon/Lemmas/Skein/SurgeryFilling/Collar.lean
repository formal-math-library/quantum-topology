/-
The end collar of a knot complement given by a positively oriented tube.
-/
import Canon.Lemmas.Knot.TubeShell
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.Skein.MeridianOperator.TubeOrientation
import Canon.Manifold3.OrientedSurgery

/-!
# The collar of the conjugate of a positive tube

In the coordinates (logarithm of the radius, meridian angle, parameter of the core) a positively
oriented tube is positively oriented.  The collar of the conjugate tube reads in these coordinates
as the linear map `(x, y, τ) ↦ (-τ, -x, y)` of determinant one, so it is an end collar for the
orientation of the sphere.

## Main results

* `Knot.Tube.isCollarOfEnd_tubeCollar_conj`.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

/-- The coordinates `(x, y, τ) ↦ (-τ, -x, y)` of the collar of a conjugate tube. -/
def collarShell : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toLpLin 2 2 !![0, 0, -1; -1, 0, 0; 0, 1, 0]).toContinuousLinearMap

/-- The value of the coordinates of the collar. -/
theorem collarShell_apply (x : EuclideanSpace ℝ (Fin 3)) :
    collarShell x = !₂[-x 2, -x 0, x 1] := by
  ext i
  fin_cases i <;>
    simp [collarShell, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The coordinates of the collar have determinant one. -/
theorem det_collarShell : collarShell.det = 1 := by
  rw [ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 !![(0 : ℝ), 0, -1; -1, 0, 0; 0, 1, 0]).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 !![(0 : ℝ), 0, -1; -1, 0, 0; 0, 1, 0] := rfl
  rw [collarShell, this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
  simp

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The collar of the conjugate of a positively oriented tube** is an end collar of the
complement oriented as the sphere. -/
theorem isCollarOfEnd_tubeCollar_conj (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T.conj) := by
  set oS := (Manifold.sphereOrientation 3).restrictOpens K.complement
  have hloc := isLocalDiffeomorph_tubeCollar T.conj
  set φ : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ := Lens.torusCover
  have hcomp : (Subtype.val ∘ tubeCollar T.conj) ∘ φ =
      (fun x : EuclideanSpace ℝ (Fin 3) =>
        T 0 (x 2, Complex.exp ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I))) ∘ collarShell := by
    funext x
    simp only [φ, comp_apply, Lens.torusCover_apply, coe_tubeCollar_exp, conj_apply,
      collarShell_apply]
    simp only [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add, ← Complex.exp_conj,
      map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    simp
  have hs := (T.preserves_iff_preserves_shell 0 (Manifold.sphereOrientation 3)).1 (hT 0)
  have hsd : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      T 0 (x 2, Complex.exp ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I))) :=
    (T.contMDiff_self 0).comp (ContDiff.contMDiff (by
      have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => ((x i : ℝ) : ℂ) :=
        fun i => Complex.ofRealCLM.contDiff.comp
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      exact (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.prodMk
        (Complex.contDiff_exp.comp ((h 0).add ((h 1).mul contDiff_const)))))
  refine ⟨hloc, injective_tubeCollar T.conj, fun q => ?_, isClosed_image_tubeCollar T.conj⟩
  obtain ⟨x, rfl⟩ := Lens.surjective_torusCover q
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      ((Subtype.val ∘ tubeCollar T.conj) ∘ φ) x := by
    rw [hcomp]
    exact (hs _).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (by rw [collarShell.fderiv, det_collarShell]; exact one_pos))
      (hsd.mdifferentiableAt (by simp))
      (collarShell.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hc := hloc.contMDiff
  have hval : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      ((Subtype.val : K.complement → _) ∘ tubeCollar T.conj) := contMDiff_subtype_val.comp hc
  have h2 := (Lens.preserves_torusCover x).of_comp_right h1 (hval.mdifferentiableAt (by simp))
    (Lens.contMDiff_torusCover.mdifferentiableAt (by simp))
  rcases isCollarOfEnd_tubeCollar_or_neg T.conj oS with h | h
  · exact h.2.2.1 _
  · have hv : (-oS).Preserves (-Manifold.sphereOrientation 3)
        (Subtype.val : K.complement → _) := fun y =>
      ((Manifold.sphereOrientation 3).restrictOpens_preserves K.complement y).neg_neg
    exact absurd ((hv _).comp (h.2.2.1 _) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
      (by simp)) (hc.mdifferentiableAt (by simp))) h2.not_neg

end Knot.Tube

end
