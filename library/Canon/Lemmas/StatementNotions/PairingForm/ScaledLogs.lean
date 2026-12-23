/-
A change of coordinates of the plane that does not keep the area form.
-/
import Canon.Lemmas.StatementNotions.PairingForm.FlatTorus
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A change of coordinates of the plane

The map `(x, y) ↦ (x, exp x * y)` is a diffeomorphism of the plane.  It multiplies the area form by
`exp x`, so it tells apart the points at which a two-form and tangent vectors are taken.

## Main results

* `StatementNotions.TorusQuotient.scale`: the diffeomorphism.
* `StatementNotions.TorusQuotient.areaForm_mfderiv_scale_symm`: the area form in the new coordinates.
* `StatementNotions.TorusQuotient.exists_scaledLine`: velocities in the new coordinates.
-/

noncomputable section

namespace StatementNotions.TorusQuotient

open FlatTorusQuotient Goldman Goldman.TorusLog
open scoped Manifold ContDiff

/-- The map `(x, y) ↦ (x, exp (s * x) * y)` of the plane. -/
def scaleMap (s : ℝ) (x : Plane) : Plane := WithLp.toLp 2 ![x 0, Real.exp (s * x 0) * x 1]

/-- The map is smooth. -/
theorem contDiff_scaleMap (s : ℝ) : ContDiff ℝ ∞ (scaleMap s) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h (i : Fin 2) : ContDiff ℝ ∞ fun x : Plane => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact h 0
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (h 0))).mul (h 1)

/-- The derivative of `scaleMap`. -/
theorem fderiv_scaleMap (s : ℝ) (x X : Plane) : fderiv ℝ (scaleMap s) x X =
    WithLp.toLp 2 ![X 0, Real.exp (s * x 0) * (X 1 + s * x 1 * X 0)] := by
  have hd : HasDerivAt (fun t : ℝ => x + t • X) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add x
  have hi (i : Fin 2) : HasDerivAt (fun t : ℝ => (x + t • X) i) (X i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h := ((contDiff_scaleMap s).differentiable (by simp) (x + (0 : ℝ) • X)).hasFDerivAt
    |>.comp_hasDerivAt 0 hd
  rw [zero_smul, add_zero] at h
  refine PiLp.ext fun i => ?_
  have hj := (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  fin_cases i
  · exact hj.unique (hi 0)
  · refine hj.unique ((((hi 0).const_mul s).exp.mul (hi 1)).congr_deriv ?_)
    simp
    ring

/-- The inverse of the map. -/
theorem scaleMap_scaleMap {s t : ℝ} (h : s + t = 0) (x : Plane) :
    scaleMap s (scaleMap t x) = x := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [scaleMap]
  · simp [scaleMap, ← mul_assoc, ← Real.exp_add, ← add_mul, h]

/-- The diffeomorphism `(x, y) ↦ (x, exp x * y)` of the plane. -/
def scale : Plane ≃ₘ⟮𝓡 2, 𝓡 2⟯ Plane where
  toFun := scaleMap 1
  invFun := scaleMap (-1)
  left_inv := scaleMap_scaleMap (by simp)
  right_inv := scaleMap_scaleMap (by simp)
  contMDiff_toFun := (contDiff_scaleMap 1).contMDiff
  contMDiff_invFun := (contDiff_scaleMap (-1)).contMDiff

/-- The area form in the new coordinates. -/
theorem areaForm_mfderiv_scale_symm (y X Y : Plane) :
    areaForm ![@id Plane (mfderiv (𝓡 2) (𝓡 2) scale.symm y X),
      @id Plane (mfderiv (𝓡 2) (𝓡 2) scale.symm y Y)] = Real.exp (-y 0) * areaForm ![X, Y] := by
  have h (X : Plane) : @id Plane (mfderiv (𝓡 2) (𝓡 2) scale.symm y X) =
      WithLp.toLp 2 ![X 0, Real.exp (-1 * y 0) * (X 1 + -1 * y 1 * X 0)] := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_scaleMap (-1) y X
  rw [h, h, areaForm_apply, areaForm_apply]
  simp
  ring

/-- A straight line of logarithms: its velocity in the new coordinates. -/
theorem exists_scaledLine (x X : Plane) : ∃ a : ℝ → flatPositive, a 0 = flatRep x ∧
    IsSmoothCurve 𝓘(ℝ, ℝ) (fun t => (a t).1) ∧
      @id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (flatLogs ∘ a) 0 (1 : ℝ)) = X ∧
      @id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((scale ∘ flatLogs) ∘ a) 0 (1 : ℝ)) =
        WithLp.toLp 2 ![X 0, Real.exp (x 0) * (X 1 + x 1 * X 0)] := by
  obtain ⟨a, ha, hs, hd⟩ := exists_line x X
  refine ⟨a, ha, hs, hd, ?_⟩
  have h0 : (flatLogs ∘ a) 0 = x := by
    show flatLogs (a 0) = x
    rw [ha]
    exact flatLogs_flatRep x
  have h := mfderiv_comp_apply (I' := 𝓡 2) (I'' := 𝓡 2) (0 : ℝ) (g := scale)
    (f := flatLogs ∘ a) (scale.contMDiff.mdifferentiable (by simp) _)
    ((contMDiffAt_flatLogs hs).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [h0, mfderiv_eq_fderiv (f := scale)] at h
  refine h.trans ((congrArg (fderiv ℝ (scaleMap 1) x) hd).trans ?_)
  rw [fderiv_scaleMap]
  simp

end StatementNotions.TorusQuotient

end
