import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Orientation

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace AnnulusTwist.CircleSign

attribute [local instance] finrank_real_complex_fact'

/-- The model vector space `ℝ¹` of the circle.
See more: none (infrastructure: Mathlib's model of the circle).
Catalogue: infrastructure. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- The unit vector of `ℝ¹`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def e1 : E1 := EuclideanSpace.single 0 1

/-- Every vector of `ℝ¹` is its coordinate times the unit vector.
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
theorem eq_smul_e1 (v : E1) : v = v 0 • e1 := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, e1, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one]

/-- The differential at `x` of the inclusion of the circle in `ℂ`, read in the chart at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleJ (x : Circle) : E1 →L[ℝ] ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x

/-- The differential of the inclusion of the circle is injective.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleJ_injective (x : Circle) : Function.Injective (circleJ x) := by
  have h := injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) x
  exact h

/-- The range of the differential of the inclusion at `x` is orthogonal to `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleJ_inner (x : Circle) (v : E1) : inner ℝ (x : ℂ) (circleJ x v) = 0 := by
  have h := range_mvfderiv_subtypeVal (E := ℂ) (n := 1) x
  have hv : circleJ x v ∈ (ℝ ∙ (x : ℂ))ᗮ := by
    rw [← h]
    exact LinearMap.mem_range_self _ v
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv

/-- The sign number of the circle at `x`: `Im (x̄ · J e₁)`, the determinant `det (x, J e₁)` in
the basis `1, i` of `ℂ` (the position vector first), `J` the differential of the inclusion read
in the chart at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleSign (x : Circle) : ℝ := ((starRingEnd ℂ) (x : ℂ) * circleJ x e1).im

/-- The sign number of the circle does not vanish.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleSign_ne_zero (x : Circle) : circleSign x ≠ 0 := by
  intro h
  have hre : ((starRingEnd ℂ) (x : ℂ) * circleJ x e1).re = 0 := by
    have := circleJ_inner x e1
    rwa [Complex.inner, mul_comm] at this
  have h0 : (starRingEnd ℂ) (x : ℂ) * circleJ x e1 = 0 := Complex.ext hre h
  have hx : (starRingEnd ℂ) (x : ℂ) ≠ 0 := by
    simp only [ne_eq, map_eq_zero, Circle.coe_ne_zero, not_false_eq_true]
  have hv : circleJ x e1 = 0 := (mul_eq_zero.1 h0).resolve_left hx
  have he : e1 ≠ 0 := by
    intro h'
    have := congrArg (fun v : E1 ↦ v 0) h'
    simp only [Fin.isValue, e1, PiLp.single_eq_same, PiLp.zero_apply, one_ne_zero] at this
  exact he (circleJ_injective x (by rw [hv, map_zero]))

/-- The inverse of the chart of the circle at `x`, composed with the inclusion in `ℂ`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleG (x : Circle) (w : E1) : ℂ := ((extChartAt (𝓡 1) x).symm w : Circle)

/-- `circleG x` is smooth on all of `ℝ¹`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleG_contDiff (x : Circle) : ContDiff ℝ ∞ (circleG x) := by
  let y : Metric.sphere (0 : ℂ) 1 := x
  let U : (ℝ ∙ ((-y : Metric.sphere (0 : ℂ) 1) : ℂ))ᗮ ≃ₗᵢ[ℝ] E1 :=
      (OrthonormalBasis.fromOrthogonalSpanSingleton 1 (ne_zero_of_mem_unit_sphere (-y))).repr
  exact ((contDiff_stereoInvFunAux.comp
    (ℝ ∙ ((-y : Metric.sphere (0 : ℂ) 1) : ℂ))ᗮ.subtypeL.contDiff).comp U.symm.contDiff)

/-- The inclusion of the circle is differentiable.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circle_mdiff_val (x : Circle) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x :=
  (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1) x).mdifferentiableAt one_ne_zero

/-- The differential at `y` of the chart of the circle at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleChartD (x y : Circle) : E1 →L[ℝ] E1 := mfderiv (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) x) y

/-- Chain rule for the inclusion of the circle through the chart at `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleJ_chain (x y : Circle) (hy : y ∈ (chartAt E1 x).source) :
    circleJ y = (fderiv ℝ (circleG x) (extChartAt (𝓡 1) x y)).comp (circleChartD x y) := by
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) x) y :=
    mdifferentiableAt_extChartAt hy
  have h2 : MDifferentiableAt 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) (circleG x) (extChartAt (𝓡 1) x y) :=
    ((circleG_contDiff x).differentiable (by norm_num)).differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp y h2 h1
  rw [mfderiv_eq_fderiv] at h3
  refine Eq.trans ?_ h3
  unfold circleJ
  apply Filter.EventuallyEq.mfderiv_eq
  have hs : (extChartAt (𝓡 1) x).source ∈ nhds y := by
    apply extChartAt_source_mem_nhds'
    rwa [extChartAt_source]
  filter_upwards [hs] with z hz
  simp only [Function.comp, circleG]
  rw [(extChartAt (𝓡 1) x).left_inv hz]

/-- `circleG x` undoes the chart at `x` on its domain.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleG_chart (x y : Circle) (hy : y ∈ (chartAt E1 x).source) :
    circleG x (extChartAt (𝓡 1) x y) = (y : ℂ) := by
  unfold circleG
  rw [(extChartAt (𝓡 1) x).left_inv (by rwa [extChartAt_source])]

/-- The sign number read in the chart at `x`, at the chart point `w`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleEta (x : Circle) (w : E1) : ℝ :=
  ((starRingEnd ℂ) (circleG x w) * fderiv ℝ (circleG x) w e1).im

/-- `circleEta x` is continuous.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem continuous_circleEta (x : Circle) : Continuous (circleEta x) := by
  unfold circleEta
  refine Complex.continuous_im.comp (Continuous.mul ?_ ?_)
  · exact Complex.continuous_conj.comp (circleG_contDiff x).continuous
  · exact ((circleG_contDiff x).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The sign number at `x` is `circleEta x` at the chart point of `x`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleSign_eq_eta (x : Circle) : circleSign x = circleEta x (extChartAt (𝓡 1) x x) := by
  have hJ : circleJ x = (fderiv ℝ (circleG x) (extChartAt (𝓡 1) x x)).comp (circleChartD x x) :=
    circleJ_chain x x (mem_chart_source E1 x)
  have hD : circleChartD x x = ContinuousLinearMap.id ℝ E1 := by
    unfold circleChartD
    exact mfderiv_extChartAt_self
  rw [circleSign, circleEta, hJ, hD, circleG_chart x x (mem_chart_source E1 x)]
  rfl

/-- The sign number at `y`, read in the chart at `x`: the coordinate of the differential of the
chart times `circleEta x` at the chart point of `y`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem circleSign_chain (x y : Circle) (hy : y ∈ (chartAt E1 x).source) :
    circleSign y = circleChartD x y e1 0 * circleEta x (extChartAt (𝓡 1) x y) := by
  rw [circleSign, circleJ_chain x y hy, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [eq_smul_e1 (circleChartD x y e1), map_smul]
  rw [circleEta, circleG_chart x y hy, Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]

/-- The derivative of `t ↦ e^{it}` in `ℂ`.
See more: none (infrastructure, calculus).
Catalogue: infrastructure. -/
theorem hasDerivAt_expI (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I))
    (Complex.exp (t * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  exact h1.cexp

/-- The velocity of `Circle.exp` at `t`, read in the chart of the circle at `Circle.exp t`, is
carried by the differential of the inclusion to `i e^{it}`.
See more: none (infrastructure, calculus).
Catalogue: infrastructure. -/
theorem circleJ_mfderiv_exp (t : ℝ) :
    circleJ (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) =
      Complex.exp (t * Complex.I) * Complex.I := by
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1) t).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp t (circle_mdiff_val (Circle.exp t)) hexp
  have hf : (fun z : Circle ↦ (z : ℂ)) ∘ Circle.exp = fun t : ℝ ↦ Complex.exp (t * Complex.I) := by
    funext s
    rfl
  rw [hf, mfderiv_eq_fderiv, (hasDerivAt_expI t).hasFDerivAt.fderiv] at h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  refine h1.symm.trans ?_
  exact one_smul ℝ (Complex.exp (t * Complex.I) * Complex.I)

/-- The velocity of `Circle.exp` at `t`, read in the chart of the circle at `Circle.exp t`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
def circleVelocity (t : ℝ) : E1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)

/-- The velocity of `Circle.exp` at `t` in the chart at `Circle.exp t` has first coordinate of
the sign of the sign number: their product is `1`.
See more: none (infrastructure).
Catalogue: infrastructure. -/
theorem velocity_mul_circleSign (t : ℝ) :
    circleVelocity t 0 * circleSign (Circle.exp t) = 1 := by
  set w : E1 := circleVelocity t with hw
  have h := circleJ_mfderiv_exp t
  change circleJ (Circle.exp t) w = _ at h
  rw [eq_smul_e1 w, map_smul] at h
  rw [circleSign, ← Complex.im_ofReal_mul, mul_left_comm, ← Complex.real_smul, h]
  have hx : ((Circle.exp t : Circle) : ℂ) = Complex.exp (t * Complex.I) := rfl
  rw [hx, ← mul_assoc, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  simp only [Fin.isValue, one_pow, Complex.ofReal_one, one_mul, Complex.I_im]

/-- The curve `s ↦ e^{is}`, read in the chart of the circle at `e^{it}`, has at `t` the derivative
`circleVelocity t`.
See more: none (infrastructure, calculus).
Catalogue: infrastructure. -/
theorem hasFDerivAt_extChartAt_exp (t : ℝ) :
    HasFDerivAt (fun s : ℝ ↦ extChartAt (𝓡 1) (Circle.exp t) (Circle.exp s))
      (ContinuousLinearMap.toSpanSingleton ℝ (circleVelocity t)) t := by
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1) t).mdifferentiableAt one_ne_zero
  have hext : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E1) (extChartAt (𝓡 1) (Circle.exp t))
      (Circle.exp t) := mdifferentiableAt_extChartAt (mem_chart_source E1 (Circle.exp t))
  have hc := hext.hasMFDerivAt.comp t hexp.hasMFDerivAt
  have hf := hasMFDerivAt_iff_hasFDerivAt.1 hc
  refine hf.congr_fderiv ?_
  apply ContinuousLinearMap.ext_ring
  have hid := mfderiv_extChartAt_self (I := 𝓡 1) (x := Circle.exp t)
  exact (DFunLike.congr_fun hid _).trans (one_smul ℝ (circleVelocity t)).symm

end AnnulusTwist.CircleSign
