/-
Closed curves in the plane which are graphs of a function in logarithmic polar coordinates, and a
disc of the plane adapted to them.
-/
import Canon.Lemmas.Surface.LimaconLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Radial curves in the plane

For a smooth function `L` on the complex plane, `ClosedCurve.radialCurve L` sends a point `z` of
the unit circle to `exp (L z) z`. Two such curves meet exactly at the points `z` where the two
functions agree, and they cross there transversally exactly when the derivatives along the circle
differ. The map `ClosedCurve.radialDisc c R` is a parametrisation by the whole plane of the plane
slit along a half line: the first coordinate gives the direction, through the point
`ClosedCurve.sidePoint`, and the second the logarithm of the distance from the origin.

## Main results

* `ClosedCurve.radialCurve_eq_iff`: the common points of two radial curves.
* `ClosedCurve.transverse_radialCurve`: transversality at a common point.
* `ClosedCurve.injective_radialDisc`, `ClosedCurve.injective_mfderiv_radialDisc`: the disc is
  embedded.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace ClosedCurve

/-! ### Radial curves -/

/-- The closed curve `z ↦ exp (L z) z` in the plane, for a smooth real function `L` on `ℂ`. -/
def radialCurve (L : ℂ → ℝ) (hL : ContDiff ℝ ∞ L) : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z : Circle => planeEquiv (Real.exp (L z) • (z : ℂ)),
    (planeEquiv.contDiff.comp ((Real.contDiff_exp.comp hL).smul contDiff_id)).contMDiff.comp
      contMDiff_circle_coe⟩

variable {L L' : ℂ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ContDiff ℝ ∞ L')

/-- The value of a radial curve at a point of the circle. -/
theorem radialCurve_apply (z : Circle) :
    radialCurve L hL z = planeEquiv (Real.exp (L z) • (z : ℂ)) :=
  rfl

/-- Two radial curves agree at `z` and at `w` exactly when `z = w` and the two functions agree
there. -/
theorem radialCurve_eq_iff (z w : Circle) :
    radialCurve L hL z = radialCurve L' hL' w ↔ z = w ∧ L z = L' w := by
  constructor
  · intro h
    have h1 := planeEquiv.injective h
    have hn := congrArg norm h1
    simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, Real.abs_exp] at hn
    simp only [hn] at h1
    exact ⟨Circle.coe_injective (smul_right_injective ℂ (Real.exp_pos _).ne' h1),
      Real.exp_injective hn⟩
  · rintro ⟨rfl, h⟩
    rw [radialCurve_apply, radialCurve_apply, h]

/-- A radial curve is injective. -/
theorem injective_radialCurve : Function.Injective (radialCurve L hL) :=
  fun z w h => ((radialCurve_eq_iff hL hL z w).1 h).1

/-- The velocity of a radial curve. -/
theorem velocity_radialCurve (s : Circle) :
    (radialCurve L hL).velocity s =
      planeEquiv (Real.exp (L s) •
        (fderiv ℝ L s ((s : ℂ) * Complex.I) • (s : ℂ) + (s : ℂ) * Complex.I)) := by
  have hw : HasDerivAt (fun u : ℝ => (s : ℂ) * Complex.exp (u * Complex.I))
      ((s : ℂ) * Complex.I) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.const_mul (s : ℂ)
    simpa using this
  have hL0 : HasDerivAt (fun u : ℝ => L ((s : ℂ) * Complex.exp (u * Complex.I)))
      (fderiv ℝ L s ((s : ℂ) * Complex.I)) 0 :=
    ((hL.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hw
      (by simp)
  have hg : HasDerivAt (fun u : ℝ => Real.exp (L ((s : ℂ) * Complex.exp (u * Complex.I))) •
      ((s : ℂ) * Complex.exp (u * Complex.I)))
      (Real.exp (L s) •
        (fderiv ℝ L s ((s : ℂ) * Complex.I) • (s : ℂ) + (s : ℂ) * Complex.I)) 0 :=
    (hL0.exp.smul hw).congr_deriv (by simp; ring)
  have hf : HasDerivAt (fun u : ℝ => radialCurve L hL (s * Circle.exp u))
      (planeEquiv (Real.exp (L s) •
        (fderiv ℝ L s ((s : ℂ) * Complex.I) • (s : ℂ) + (s : ℂ) * Complex.I))) 0 :=
    planeEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  unfold ClosedCurve.velocity
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  simp

/-- The determinant of the velocities of two radial curves at one point of the circle. -/
theorem velocityDet_radialCurve (s : Circle) :
    (radialCurve L hL).velocityDet (radialCurve L' hL') s s =
      Real.exp (L s) * Real.exp (L' s) *
        (fderiv ℝ L s ((s : ℂ) * Complex.I) - fderiv ℝ L' s ((s : ℂ) * Complex.I)) := by
  unfold velocityDet
  simp only [velocity_radialCurve, planeEquiv_apply_zero, planeEquiv_apply_one,
    Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination Real.exp (L s) * Real.exp (L' s) *
    (fderiv ℝ L s ((s : ℂ) * Complex.I) - fderiv ℝ L' s ((s : ℂ) * Complex.I)) * re_sq_add_im_sq s

/-- The differential of a radial curve is injective everywhere. -/
theorem injective_mfderiv_radialCurve (s : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) (radialCurve L hL) s) := by
  refine injective_mfderiv_of_velocity_ne_zero _ fun h0 => ?_
  rw [velocity_radialCurve] at h0
  have h1 := planeEquiv.injective (h0.trans (map_zero planeEquiv).symm)
  rw [smul_eq_zero] at h1
  have h2 := h1.resolve_left (Real.exp_pos _).ne'
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at hre him
  have hs := re_sq_add_im_sq s
  have : (1 : ℝ) = 0 := by linear_combination (s : ℂ).re * him - (s : ℂ).im * hre - hs
  exact one_ne_zero this

/-- Two radial curves cross transversally at a point of the circle where the derivatives of the
two functions along the circle differ. -/
theorem transverse_radialCurve {s : Circle}
    (h : fderiv ℝ L s ((s : ℂ) * Complex.I) ≠ fderiv ℝ L' s ((s : ℂ) * Complex.I)) :
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) (radialCurve L hL) s).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) (radialCurve L' hL') s).toLinearMap = ⊤ := by
  rw [range_sup_range_eq_top_iff, velocityDet_radialCurve]
  exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne') (sub_ne_zero.2 h)

/-! ### The points of the circle by their half angle from `-1` -/

/-- The point `(q + i) / (q - i)` of the circle, as `exp (i (π - 2 arctan q))`. -/
def sidePoint (q : ℝ) : Circle :=
  Circle.exp (π - 2 * Real.arctan q)

/-- The map `sidePoint` is smooth. -/
theorem contMDiff_sidePoint : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ sidePoint :=
  contMDiff_circleExp.comp (contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan)).contMDiff

/-- The real part of `sidePoint q`. -/
theorem re_sidePoint (q : ℝ) : (sidePoint q : ℂ).re = (q ^ 2 - 1) / (q ^ 2 + 1) := by
  rw [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub,
    Real.cos_two_mul, Real.cos_sq_arctan]
  have : 0 < q ^ 2 + 1 := by positivity
  field_simp
  ring

/-- The imaginary part of `sidePoint q`. -/
theorem im_sidePoint (q : ℝ) : (sidePoint q : ℂ).im = 2 * q / (q ^ 2 + 1) := by
  rw [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
    Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 : 0 < 1 + q ^ 2 := by positivity
  have h2 : Real.sqrt (1 + q ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  field_simp
  rw [Real.sq_sqrt h1.le]
  ring

/-- Different parameters give different points of the circle. -/
theorem injective_sidePoint : Function.Injective sidePoint := by
  intro p q h
  have hx := congrArg (fun z : Circle => (z : ℂ).re) h
  have hy := congrArg (fun z : Circle => (z : ℂ).im) h
  simp only [re_sidePoint, im_sidePoint] at hx hy
  have hp : 0 < p ^ 2 + 1 := by positivity
  have hq : 0 < q ^ 2 + 1 := by positivity
  rw [div_eq_div_iff hp.ne' hq.ne'] at hx hy
  have h2 : p ^ 2 = q ^ 2 := by linear_combination hx / 2
  rw [h2] at hy
  exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hq.ne') (by linear_combination hy)

/-- A point of the circle other than `1` is `sidePoint q` for `q = Im z / (1 - Re z)`. -/
theorem sidePoint_im_div {z : Circle} (hz : (z : ℂ).re < 1) :
    sidePoint ((z : ℂ).im / (1 - (z : ℂ).re)) = z := by
  have hd : (0 : ℝ) < 1 - (z : ℂ).re := sub_pos.2 hz
  have hs := re_sq_add_im_sq z
  have hp : 0 < ((z : ℂ).im / (1 - (z : ℂ).re)) ^ 2 + 1 := by positivity
  apply Circle.ext
  apply Complex.ext
  · rw [re_sidePoint, div_eq_iff hp.ne']
    field_simp
    linear_combination (1 - (z : ℂ).re) * hs
  · rw [im_sidePoint, div_eq_iff hp.ne']
    field_simp
    linear_combination (-(z : ℂ).im) * hs

/-! ### The disc -/

/-- The plane as the slit plane: `u ↦ exp (c + R u₁) (sidePoint (R u₀))`. -/
def radialDisc (c R : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv (Real.exp (c + R * u 1) • (sidePoint (R * u 0) : ℂ))

variable (c R : ℝ)

/-- The disc map is smooth. -/
theorem contMDiff_radialDisc : ContMDiff (𝓡 2) (𝓡 2) ∞ (radialDisc c R) := by
  have h0 : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => u 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      fun u : EuclideanSpace ℝ (Fin 2) => (sidePoint (R * u 0) : ℂ) :=
    contMDiff_circle_coe.comp (contMDiff_sidePoint.comp (contDiff_const.mul h0).contMDiff)
  exact planeEquiv.contDiff.contMDiff.comp
    (((Real.contDiff_exp.comp (contDiff_const.add (contDiff_const.mul h1))).contMDiff).smul hs)

variable {c R}

/-- The disc map is injective when `R` is not zero. -/
theorem injective_radialDisc (hR : R ≠ 0) : Function.Injective (radialDisc c R) := by
  intro u v h
  have h1 := planeEquiv.injective h
  have hn := congrArg norm h1
  simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, Real.abs_exp] at hn
  simp only [hn] at h1
  have h2 := injective_sidePoint
    (Circle.coe_injective (smul_right_injective ℂ (Real.exp_pos _).ne' h1))
  have h3 : R * u 1 = R * v 1 := add_left_cancel (Real.exp_injective hn)
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hR h2
  · exact mul_left_cancel₀ hR h3

/-- The differential of the disc map is injective when `R` is not zero. -/
theorem injective_mfderiv_radialDisc (hR : R ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) (radialDisc c R) u) := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let Q := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  obtain ⟨k, hk, hP⟩ : ∃ k : ℝ, k ≠ 0 ∧ HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) => Real.arctan (R * v 0)) (k • (R • P)) u :=
    ⟨1 / (1 + (R * u 0) ^ 2), by positivity, (P.hasFDerivAt.const_mul R).arctan⟩
  have hre : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => c + R * v 1) (R • Q) u :=
    (Q.hasFDerivAt.const_mul R).const_add c
  have him := (hP.const_mul (2 : ℝ)).const_sub π
  have hF := ((Complex.ofRealCLM.hasFDerivAt.comp u hre).add
    ((Complex.ofRealCLM.hasFDerivAt.comp u him).mul_const Complex.I)).cexp
  have hfun : radialDisc c R = fun v => planeEquiv (Complex.exp
      (((c + R * v 1 : ℝ) : ℂ) + ((π - 2 * Real.arctan (R * v 0) : ℝ) : ℂ) * Complex.I)) := by
    funext v
    rw [radialDisc, sidePoint, Circle.coe_exp, Complex.exp_add, Complex.real_smul,
      Complex.ofReal_exp]
  have hD := (planeEquiv.hasFDerivAt.comp u hF).congr_of_eventuallyEq
    (f₁ := radialDisc c R) (Filter.EventuallyEq.of_eq (by rw [hfun]; rfl))
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), fderiv ℝ (radialDisc c R) u v = 0 → v = 0 := by
    intro v hv
    rw [hD.fderiv] at hv
    have h2 := planeEquiv.injective (hv.trans (map_zero planeEquiv).symm)
    have h3 := (smul_eq_zero.1 h2).resolve_left (Complex.exp_ne_zero _)
    have hre0 := congrArg Complex.re h3
    have him0 := congrArg Complex.im h3
    simp [P, Q, hR, hk] at hre0 him0
    ext i
    fin_cases i
    · exact him0
    · exact hre0
  rw [mfderiv_eq_fderiv]
  exact (injective_iff_map_eq_zero _).2 key

end ClosedCurve
