/-
Hyperboloid coordinates on the upper half-plane of Mathlib.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.RiemannianCover
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Hyperboloid coordinates on the upper half-plane

The point `x + i y` of the upper half-plane has the coordinates `(x / y, (x² + y² - 1) / (2 y))` in
the hyperboloid model.  They are a diffeomorphism onto the plane, which carries the metric
`(dx² + dy²) / y²` to the metric of the hyperboloid.

* `Teichmuller.planeCoord`: the coordinates, as a diffeomorphism.
* `Teichmuller.isModel_coordFun`: they make the upper half-plane a model of hyperbolic space.
* `Teichmuller.metric_coordFun`: they carry one metric to the other.
-/

open UpperHalfPlane
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Teichmuller

open Hyperbolic Hyperbolic.HyperboloidCoord

/-- The coordinates of the hyperboloid in terms of the real and the imaginary part. -/
def coordFun (w : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[w.re / w.im, (w.re ^ 2 + w.im ^ 2 - 1) / (2 * w.im)]

/-- They are the coordinates of the upper half-space model of dimension two. -/
theorem coord_upperHalfPlaneIsometryEquiv (z : ℍ) :
    HalfSpaceModel.coord (upperHalfPlaneIsometryEquiv z) = coordFun z := by
  have h : ‖(!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  ext i
  fin_cases i
  · rfl
  · change (‖(!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - 1) / (2 * z.im) = _
    rw [h]
    rfl

/-- The coordinates make the upper half-plane a model of hyperbolic space. -/
theorem isModel_coordFun : IsModel fun z : ℍ => coordFun z :=
  ⟨fun x y => by
    rw [← upperHalfPlaneIsometryEquiv.dist_eq x y, ← coord_upperHalfPlaneIsometryEquiv,
      ← coord_upperHalfPlaneIsometryEquiv]
    exact HalfSpaceModel.cosh_dist_coord _ _,
  fun v => by
    obtain ⟨x, rfl⟩ := HalfSpaceModel.coord_surjective (n := 1) v
    obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
    exact ⟨z, (coord_upperHalfPlaneIsometryEquiv z).symm⟩⟩

/-- The coordinates are smooth. -/
theorem contDiffAt_coordFun {w : ℂ} (hw : w.im ≠ 0) : ContDiffAt ℝ ∞ coordFun w := by
  have hre : ContDiffAt ℝ ∞ (fun w : ℂ => w.re) w := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun w : ℂ => w.im) w := Complex.imCLM.contDiff.contDiffAt
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact hre.div him hw
  · exact (((hre.pow 2).add (him.pow 2)).sub contDiffAt_const).div (contDiffAt_const.mul him)
      (mul_ne_zero two_ne_zero hw)

/-- The last coordinate of the point of the hyperboloid. -/
theorem time_coordFun (z : ℍ) :
    time (coordFun z) = (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := by
  have hz := z.im_pos
  rw [time, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [coordFun, coe_re, coe_im, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The last coordinate of a point of the hyperboloid is greater than the others. -/
theorem time_sub_ne_zero (v : EuclideanSpace ℝ (Fin 2)) : time v - v 1 ≠ 0 := by
  obtain ⟨z, rfl⟩ := isModel_coordFun.surjective v
  have hz := z.im_pos
  have h1 : coordFun z 1 = (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) := rfl
  rw [time_coordFun, h1, ← sub_div]
  exact div_ne_zero (by ring_nf; norm_num) (by positivity)

/-- The point of the upper half-plane with given coordinates. -/
theorem coe_symm_toHomeomorph (v : EuclideanSpace ℝ (Fin 2)) :
    ((isModel_coordFun.toHomeomorph.symm v : ℍ) : ℂ) =
      (time v - v 1)⁻¹ • ((v 0 : ℂ) + Complex.I) := by
  obtain ⟨z, rfl⟩ := isModel_coordFun.toHomeomorph.surjective v
  rw [Homeomorph.symm_apply_apply]
  have hz := z.im_pos
  have h : isModel_coordFun.toHomeomorph z = coordFun z := rfl
  have h0 : coordFun z 0 = z.re / z.im := rfl
  have h1 : coordFun z 1 = (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) := rfl
  have ht : time (coordFun z) - coordFun z 1 = z.im⁻¹ := by
    rw [time_coordFun, h1]
    field_simp
    ring
  rw [h, ht, h0, inv_inv]
  apply Complex.ext <;> simp
  field_simp

/-- The coordinates of the hyperboloid are a diffeomorphism from the upper half-plane to the
plane. -/
def planeCoord : ℍ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toEquiv := isModel_coordFun.toHomeomorph.toEquiv
  contMDiff_toFun z := (contDiffAt_coordFun z.im_pos.ne').contMDiffAt.comp z contMDiffAt_extChartAt
  contMDiff_invFun v := by
    refine contMDiffAt_iff_target.2
      ⟨isModel_coordFun.toHomeomorph.symm.continuous.continuousAt, ?_⟩
    have h0 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
    have h : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
        (time v - v 1)⁻¹ • ((v 0 : ℂ) + Complex.I)) v :=
      ((contDiff_time.contDiffAt.sub h1).inv (time_sub_ne_zero v)).smul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp v h0).add contDiffAt_const)
    exact h.contMDiffAt.congr_of_eventuallyEq (.of_forall coe_symm_toHomeomorph)

/-- The derivative of the coordinates. -/
theorem fderiv_coordFun (z : ℍ) (v : ℂ) :
    fderiv ℝ coordFun z v = !₂[(v.re * z.im - z.re * v.im) / z.im ^ 2,
      ((2 * z.re * v.re + 2 * z.im * v.im) * (2 * z.im) -
        (z.re ^ 2 + z.im ^ 2 - 1) * (2 * v.im)) / (2 * z.im) ^ 2] := by
  have hz := z.im_pos.ne'
  have hline : HasDerivAt (fun t : ℝ => (z : ℂ) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (z : ℂ)
  have hre : HasDerivAt (fun t : ℝ => ((z : ℂ) + t • v).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hline
  have him : HasDerivAt (fun t : ℝ => ((z : ℂ) + t • v).im) v.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hline
  have hc : HasDerivAt (fun t : ℝ => coordFun ((z : ℂ) + t • v)) (fderiv ℝ coordFun z v) 0 := by
    have h := ((contDiffAt_coordFun hz).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (z : ℂ) + t • v) 0 (by simpa using h) hline
  have hi : ∀ i, HasDerivAt (fun t : ℝ => coordFun ((z : ℂ) + t • v) i)
      (fderiv ℝ coordFun z v i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hc
  ext i
  fin_cases i
  · refine (hi 0).unique ((hre.div him (by simpa using hz)).congr_deriv ?_)
    simp
  · refine (hi 1).unique (((((hre.pow 2).add (him.pow 2)).sub_const 1).div (him.const_mul 2)
      (by simpa using hz)).congr_deriv ?_)
    simp

/-- **The coordinates carry the metric `(dx² + dy²) / y²` to the metric of the hyperboloid.** -/
theorem metric_coordFun (z : ℍ) (v w : ℂ) :
    metric (coordFun z) (fderiv ℝ coordFun z v) (fderiv ℝ coordFun z w) =
      ⟪v, w⟫ / z.im ^ 2 := by
  have hz := z.im_pos
  rw [fderiv_coordFun, fderiv_coordFun, metric_apply, ← time_sq, time_coordFun]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, coordFun, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, coe_re, coe_im, Complex.inner]
  have hp : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

end Teichmuller
