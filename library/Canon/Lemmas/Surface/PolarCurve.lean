/-
Closed curves in the plane given in polar form by a radius which depends on the real part.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.PlaneUnitCircle

/-!
# Polar curves in the plane

For a smooth function `P` of one real variable, `ClosedCurve.polarCurve P` is the closed curve
`z ↦ P (Re z) z` in the plane: the point of the unit circle with angle `θ` goes to the point with
angle `θ` at the signed distance `P (cos θ)` from the origin.

## Main results

* `ClosedCurve.velocity_polarCurve`: the velocity of a polar curve.
* `ClosedCurve.injective_mfderiv_of_velocity_ne_zero`: the differential of a closed curve is
  injective at the points where its velocity is not zero.
* `ClosedCurve.injective_polarCurve`: a polar curve with positive radius is injective.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace ClosedCurve

/-- The differential of a closed curve on a surface is injective at a point of the circle where
the velocity of the curve is not zero. -/
theorem injective_mfderiv_of_velocity_ne_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (α : ClosedCurve S) {s : Circle}
    (h : α.velocity s ≠ 0) : Function.Injective (mfderiv (𝓡 1) (𝓡 2) α s) := by
  refine Manifold.injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1))
    (W := EuclideanSpace ℝ (Fin 2)) (by simp) fun h0 => h ?_
  have h1 := range_mfderiv_eq_span_velocity α s
  have h2 : α.velocity s ∈ Submodule.span ℝ {α.velocity s} :=
    Submodule.mem_span_singleton_self _
  rw [← h1] at h2
  obtain ⟨v, hv⟩ := h2
  rw [← hv]
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v) h0

/-- The closed curve `z ↦ P (Re z) z` in the plane, for a smooth function `P`. -/
def polarCurve (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun z : Circle => planeEquiv (P (z : ℂ).re • (z : ℂ)),
    (planeEquiv.contDiff.comp
      ((hP.comp Complex.reCLM.contDiff).smul contDiff_id)).contMDiff.comp contMDiff_circle_coe⟩

/-- The polar curve of `P` sends a point `z` of the circle to `P (Re z) z` in the plane. -/
theorem polarCurve_apply (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) (z : Circle) :
    polarCurve P hP z = planeEquiv (P (z : ℂ).re • (z : ℂ)) :=
  rfl

/-- The velocity of the polar curve `z ↦ P (Re z) z` at `s`. -/
theorem velocity_polarCurve (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) (s : Circle) :
    (polarCurve P hP).velocity s =
      planeEquiv ((-(deriv P (s : ℂ).re * (s : ℂ).im)) • (s : ℂ) +
        P (s : ℂ).re • ((s : ℂ) * Complex.I)) := by
  have hw : HasDerivAt (fun u : ℝ => (s : ℂ) * Complex.exp (u * Complex.I))
      ((s : ℂ) * Complex.I) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.const_mul (s : ℂ)
    simpa using this
  have hre : HasDerivAt (fun u : ℝ => ((s : ℂ) * Complex.exp (u * Complex.I)).re)
      (-(s : ℂ).im) 0 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw
    have h2 : Complex.reCLM ((s : ℂ) * Complex.I) = -(s : ℂ).im := by simp
    rw [h2] at h
    exact h
  have hP' : HasDerivAt P (deriv P (s : ℂ).re) (s : ℂ).re :=
    (hP.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ => P ((s : ℂ) * Complex.exp (u * Complex.I)).re)
      (deriv P (s : ℂ).re * -(s : ℂ).im) 0 :=
    hP'.comp_of_eq (0 : ℝ) hre (by simp)
  have hg : HasDerivAt (fun u : ℝ => P ((s : ℂ) * Complex.exp (u * Complex.I)).re •
      ((s : ℂ) * Complex.exp (u * Complex.I)))
      ((-(deriv P (s : ℂ).re * (s : ℂ).im)) • (s : ℂ) + P (s : ℂ).re • ((s : ℂ) * Complex.I))
      0 :=
    (hcomp.smul hw).congr_deriv (by simp; ring)
  have hf : HasDerivAt (fun u : ℝ => polarCurve P hP (s * Circle.exp u))
      (planeEquiv ((-(deriv P (s : ℂ).re * (s : ℂ).im)) • (s : ℂ) +
        P (s : ℂ).re • ((s : ℂ) * Complex.I))) 0 :=
    planeEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg
  unfold ClosedCurve.velocity
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  simp

/-- Two points of the circle have the same image under a polar curve exactly when the radius
at the one times the one is the radius at the other times the other. -/
theorem polarCurve_eq_iff (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) (z w : Circle) :
    polarCurve P hP z = polarCurve P hP w ↔ P (z : ℂ).re • (z : ℂ) = P (w : ℂ).re • (w : ℂ) :=
  planeEquiv.injective.eq_iff

/-- The identification of the complex numbers with the plane preserves the norm. -/
theorem norm_planeEquiv (w : ℂ) : ‖planeEquiv w‖ = ‖w‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map w

/-- The distance from the origin to a point of a polar curve is the absolute value of the
radius. -/
theorem norm_polarCurve (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) (z : Circle) :
    ‖polarCurve P hP z‖ = |P (z : ℂ).re| := by
  rw [polarCurve_apply, norm_planeEquiv, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs]

/-- The velocity of a polar curve is not zero at a point where the radius is not zero, and at a
point off the real axis where the derivative of the radius is not zero. -/
theorem velocity_polarCurve_ne_zero (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) {s : Circle}
    (h : P (s : ℂ).re ≠ 0 ∨ (deriv P (s : ℂ).re ≠ 0 ∧ (s : ℂ).im ≠ 0)) :
    (polarCurve P hP).velocity s ≠ 0 := by
  rw [velocity_polarCurve]
  intro h0
  have h1 := planeEquiv.injective (h0.trans (map_zero planeEquiv).symm)
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im,
    Complex.mul_im, Complex.zero_im] at hre him
  have hs := re_sq_add_im_sq s
  have hP0 : P (s : ℂ).re = 0 := by
    linear_combination (s : ℂ).re * him - (s : ℂ).im * hre - P (s : ℂ).re * hs
  have hd0 : deriv P (s : ℂ).re * (s : ℂ).im = 0 := by
    linear_combination (-(s : ℂ).re) * hre - (s : ℂ).im * him -
      deriv P (s : ℂ).re * (s : ℂ).im * hs
  rcases h with h | ⟨h, h'⟩
  · exact h hP0
  · exact (mul_ne_zero h h') hd0

/-- A polar curve with positive radius is injective. -/
theorem injective_polarCurve (P : ℝ → ℝ) (hP : ContDiff ℝ ∞ P) (hpos : ∀ x, 0 < P x) :
    Function.Injective (polarCurve P hP) := by
  intro z w h
  rw [polarCurve_eq_iff] at h
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le] at hn
  rw [hn] at h
  exact Circle.coe_injective (smul_right_injective ℂ (hpos _).ne' h)

end ClosedCurve
