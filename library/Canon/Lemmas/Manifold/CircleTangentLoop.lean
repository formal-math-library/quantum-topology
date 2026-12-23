/-
The loop of positive frames of the unit circle given by its unit tangent vectors.
-/
import Canon.Manifold.FrameBundle
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereTangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The tangent loop of the circle

The unit circle `S¹` of the plane, with Mathlib's manifold structure and its standard
orientation (counterclockwise), has at each point `x = (a, b)` the positive unit tangent
vector whose image in the plane is `(-b, a)`.  These vectors form a loop of positively
oriented frames of the circle, parametrised by the unit circle of the complex numbers.

## Main definitions and results

* `Manifold.circlePoint z`: the point `(Re z, Im z)` of the unit circle of the plane.
* `Manifold.circleVelocity z`: the velocity at this point of the circle run through
  counterclockwise at unit speed, with `Manifold.mvfderiv_coe_circleVelocity`.
* `Manifold.circleTangentLoop`: the loop of frames.
* `Manifold.circleTangentLoop_proj`: its base point.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

/-- The point `(Re z, Im z)` of the unit circle of the plane given by a complex number `z` of
absolute value one. -/
def circlePoint (z : Circle) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im], by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1
    nlinarith [h]⟩

/-- The point `(Re z, Im z)` of the unit circle of the plane depends continuously on `z`. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val

/-- The curve `t ↦ z * exp (i t)` on the unit circle, read in the plane, is
`cos t • (Re z, Im z) + sin t • (-Im z, Re z)`. -/
theorem coe_circlePoint_mul_exp (z : Circle) (t : ℝ) :
    (circlePoint (z * Circle.exp t) : EuclideanSpace ℝ (Fin 2)) =
      Real.cos t • !₂[(z : ℂ).re, (z : ℂ).im] + Real.sin t • !₂[-(z : ℂ).im, (z : ℂ).re] := by
  ext i
  fin_cases i
  · simp [circlePoint, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · simp [circlePoint, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

/-- The curve `t ↦ (Re (z * exp (i t)), Im (z * exp (i t)))` is a smooth curve on the unit
circle of the plane. -/
theorem contMDiff_circlePoint_mul_exp (z : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => circlePoint (z * Circle.exp t) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hγ : ContDiff ℝ ∞ fun t : ℝ =>
      Real.cos t • !₂[(z : ℂ).re, (z : ℂ).im] + Real.sin t • !₂[-(z : ℂ).im, (z : ℂ).re] :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hmem : ∀ t : ℝ,
      Real.cos t • !₂[(z : ℂ).re, (z : ℂ).im] + Real.sin t • !₂[-(z : ℂ).im, (z : ℂ).re] ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t => by
    rw [← coe_circlePoint_mul_exp]
    exact (circlePoint (z * Circle.exp t)).2
  have h := contMDiff_sphere_of_contDiff (m := 1) hγ hmem
  have heq : (fun t : ℝ => circlePoint (z * Circle.exp t)) = fun t : ℝ =>
      (⟨Real.cos t • !₂[(z : ℂ).re, (z : ℂ).im] + Real.sin t • !₂[-(z : ℂ).im, (z : ℂ).re],
        hmem t⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    funext fun t => Subtype.ext (coe_circlePoint_mul_exp z t)
  rw [heq]
  exact h

/-- The velocity of the unit circle at the point `(Re z, Im z)`: the derivative at `t = 0` of the
curve `t ↦ (Re (z * exp (i t)), Im (z * exp (i t)))`, which runs through the circle
counterclockwise at unit speed. -/
def circleVelocity (z : Circle) : TangentSpace (𝓡 1) (circlePoint z) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => circlePoint (z * Circle.exp t)) 0 (1 : ℝ)

/-- The image in the plane of the velocity of the unit circle at `(Re z, Im z)` is
`(-Im z, Re z)`. -/
theorem mvfderiv_coe_circleVelocity (z : Circle) :
    mvfderiv (𝓡 1) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        EuclideanSpace ℝ (Fin 2)) (circlePoint z) (circleVelocity z) =
      !₂[-(z : ℂ).im, (z : ℂ).re] := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => circlePoint (z * Circle.exp t)) 0 :=
    ((contMDiff_circlePoint_mul_exp z).mdifferentiable (by simp)) 0
  have h1 := mfderiv_coe_sphere_comp (m := 1) hd
  have hcurve : (fun s : ℝ => (circlePoint (z * Circle.exp s) : EuclideanSpace ℝ (Fin 2))) =
      fun s : ℝ => Real.cos s • !₂[(z : ℂ).re, (z : ℂ).im] +
        Real.sin s • !₂[-(z : ℂ).im, (z : ℂ).re] :=
    funext (coe_circlePoint_mul_exp z)
  have hder : HasDerivAt (fun s : ℝ => Real.cos s • !₂[(z : ℂ).re, (z : ℂ).im] +
      Real.sin s • !₂[-(z : ℂ).im, (z : ℂ).re])
      ((-Real.sin 0) • !₂[(z : ℂ).re, (z : ℂ).im] +
        Real.cos 0 • !₂[-(z : ℂ).im, (z : ℂ).re]) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const _).add ((Real.hasDerivAt_sin 0).smul_const _)
  have h2 : fderiv ℝ (fun s : ℝ => (circlePoint (z * Circle.exp s) : EuclideanSpace ℝ (Fin 2)))
      0 (1 : ℝ) = !₂[-(z : ℂ).im, (z : ℂ).re] := by
    rw [hcurve, fderiv_apply_one_eq_deriv, hder.deriv]
    simp
  have h0 : circlePoint (z * Circle.exp 0) = circlePoint z := by simp
  have key : ∀ x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x = y →
      ∀ v : EuclideanSpace ℝ (Fin 1),
        mvfderiv (𝓡 1) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2)) x v =
        mvfderiv (𝓡 1) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2)) y v := by
    rintro x y rfl v
    rfl
  refine (key _ _ h0 _).symm.trans ?_
  have h3 := congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => T 1) h1
  exact h3.symm.trans h2

/-- The velocity of the unit circle at the point `(Re z, Im z)` is a positively oriented frame
of the circle with its standard orientation. -/
theorem isOrientedFrame_circleVelocity (z : Circle) :
    IsOrientedFrame (sphereOrientation 1)
      (circlePoint z, fun _ => (⟨circlePoint z, circleVelocity z⟩ :
        TangentBundle (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have h := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at h
  have hw : !₂[-(z : ℂ).im, (z : ℂ).re] ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp at h1 h2
    rw [h1, h2] at hz
    simp at hz
  obtain ⟨b, hb⟩ := exists_basis_tangentSpace_sphere 1 (circlePoint z)
    (fun _ => !₂[-(z : ℂ).im, (z : ℂ).re]) (linearIndependent_unique_iff.2 hw) (fun _ => by
      simp [circlePoint, PiLp.inner_apply, Fin.sum_univ_two]
      ring)
  have hbv : ∀ i, b i = circleVelocity z := by
    intro i
    apply injective_mvfderiv_subtypeVal_sphere (n := 1) (circlePoint z)
    have h := hb ((finCongr finrank_euclideanSpace_fin.symm).symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [h, mvfderiv_coe_circleVelocity]
  refine ⟨b, ?_, fun i => ?_⟩
  · rw [basis_orientation_eq_sphereOrientation_iff]
    simp only [hb]
    simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, circlePoint]
    nlinarith [hz]
  · rw [hbv]

/-- The tangent loop of the unit circle: the frame at the point `(Re z, Im z)` whose single
vector is the positive unit tangent vector, with image `(-Im z, Re z)` in the plane. -/
def circleTangentLoop : C(Circle, OrientedFrameBundle (sphereOrientation 1)) :=
  ⟨fun z => ⟨(circlePoint z, fun _ => ⟨circlePoint z, circleVelocity z⟩),
      isOrientedFrame_circleVelocity z⟩,
    Continuous.subtype_mk (continuous_circlePoint.prodMk (continuous_pi fun _ =>
      continuous_circleVelocity_of_contMDiff circlePoint (by
        have h := (contMDiff_circlePoint_mul_exp 1).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
        simpa using h))) _⟩

/-- The tangent loop of the unit circle at `z` is based at the point `(Re z, Im z)`. -/
theorem circleTangentLoop_proj (z : Circle) : (circleTangentLoop z).1.1 = circlePoint z :=
  rfl

end Manifold
