import Canon.Lemmas.Manifold.ScalePlaneForm
import Canon.Lemmas.StatementNotions.ChernForm.LineComplexStructure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Fubini–Study form on the projective line

The Fubini–Study form is `(1/4π) d (dφ ∘ i)` for `φ = -log (1 + |z|²)` in either chart.  It is
positive, and its area is one.  By the maximum principle no other multiple of it belongs to
functions on the charts that differ by `log |z|²`.

## Main definitions

* `StatementNotions.fubiniStudy`: the Fubini–Study form of area one.

## Main results

* `StatementNotions.extDeriv_planePotential`: the potential of the form.
* `StatementNotions.eq_four_pi_mul`: the normalisation.
-/

open MeasureTheory Set Filter
open Manifold.ScalePlane (areaTwoForm areaTwoForm_apply)
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace StatementNotions

/-- The function `-log (1 + |z|²)` on the plane. -/
def planePotential (z : ℂ) : ℝ := -Real.log (1 + ‖z‖ ^ 2)

theorem hasFDerivAt_planePotential (z : ℂ) :
    HasFDerivAt planePotential ((-2 * (1 + ‖z‖ ^ 2)⁻¹) • innerSL ℝ z) z := by
  have h0 : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).log h0).neg
  refine h.congr_fderiv ?_
  ext
  simp
  ring

theorem fderiv_planePotential :
    fderiv ℝ planePotential = fun z => (-2 * (1 + ‖z‖ ^ 2)⁻¹) • innerSL ℝ z :=
  funext fun z => (hasFDerivAt_planePotential z).fderiv

theorem contDiff_planePotential : ContDiff ℝ ∞ planePotential :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity).neg

theorem fderiv_fderiv_planePotential (z u v : ℂ) :
    fderiv ℝ (fderiv ℝ planePotential) z u v =
      -2 * (1 + ‖z‖ ^ 2)⁻¹ * ⟪u, v⟫ + 4 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 * ⟪z, u⟫ * ⟪z, v⟫ := by
  have h0 : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun z : ℂ => -2 * (1 + ‖z‖ ^ 2)⁻¹)
      ((4 * (1 + ‖z‖ ^ 2)⁻¹ ^ 2) • innerSL ℝ z) z := by
    have h := ((hasDerivAt_inv h0).comp_hasFDerivAt z
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1)).const_mul (-2)
    refine h.congr_fderiv ?_
    ext
    simp
    ring
  have h2 := h1.fun_smul (innerSL ℝ (E := ℂ)).hasFDerivAt
  rw [fderiv_planePotential, h2.fderiv]
  rfl

attribute [local instance] linePointsChartedSpace isManifold_linePoints

/-- The Fubini–Study form of total area one on the complex points of the projective line. -/
def fubiniStudy (x : LinePoints) : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ :=
  (Real.pi * (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2)⁻¹ • areaTwoForm

/-- The value of the Fubini–Study form on a vector and its multiple by `i`. -/
theorem fubiniStudy_one_I (x : LinePoints) :
    fubiniStudy x ![(1 : ℂ), Complex.I] = (Real.pi * (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2)⁻¹ := by
  refine (congrArg ((Real.pi * (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2)⁻¹ * ·)
    (areaTwoForm_apply 1 Complex.I)).trans ?_
  simp

theorem differentiableAt_endomorphismInChart_lineI (x : LinePoints) :
    DifferentiableAt ℝ (endomorphismInChart lineI x) (extChartAt 𝓘(ℝ, ℂ) x x) := by
  rw [funext (endomorphismInChart_lineI x)]
  exact differentiableAt_const _

/-- The form `d (dφ ∘ i)` in terms of the second derivatives of `φ`. -/
theorem extDeriv_lineI_apply {φ : LinePoints → ℝ} {x : LinePoints}
    (hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ x) (u v : ℂ) :
    Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI φ) x ![u, v] =
      fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)) (extChartAt 𝓘(ℝ, ℂ) x x) u
          (Complex.I * v) -
        fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)) (extChartAt 𝓘(ℝ, ℂ) x x) v
          (Complex.I * u) := by
  refine (extDeriv_twistedDifferential_apply hφ (differentiableAt_endomorphismInChart_lineI x)
    u v).trans ?_
  have h : fderiv ℝ (endomorphismInChart lineI x) (extChartAt 𝓘(ℝ, ℂ) x x) = 0 := by
    rw [funext (endomorphismInChart_lineI x)]
    exact fderiv_const_apply _
  rw [h]
  simp only [_root_.zero_apply, map_zero, add_zero]
  rfl

/-- The Fubini–Study form is `(1/4π) d (dφ ∘ i)` for `φ = -log (1 + |z|²)`. -/
theorem extDeriv_planePotential {i : Fin 2} {x : LinePoints}
    (hi : chartAt ℂ x = linePointsChart i) :
    Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI (planePotential ∘ lineCoord i)) x =
      (4 * Real.pi) • fubiniStudy x := by
  have hx : x ∈ SchemePoints.pointsIn (X := AlgebraicGeometry.projectiveLine ℂ) (lineChart i) := by
    have := mem_chart_source ℂ x
    rwa [hi] at this
  have hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (planePotential ∘ lineCoord i) x :=
    (contDiff_planePotential.contDiffAt.contMDiffAt.comp x
      (contMDiffAt_lineCoord i hx)).of_le ENat.LEInfty.out
  have e : (planePotential ∘ lineCoord i) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm = planePotential := by
    funext z
    have h : (extChartAt 𝓘(ℝ, ℂ) x).symm z = (linePointsChart i).symm z := by simp [hi]
    refine congrArg planePotential ((congrArg (lineCoord i) h).trans ?_)
    exact (linePointsChart i).right_inv (mem_univ z)
  refine ContinuousAlternatingMap.ext_fin_two fun (u : ℂ) (v : ℂ) => ?_
  refine (extDeriv_lineI_apply hφ u v).trans ?_
  rw [e, fderiv_fderiv_planePotential, fderiv_fderiv_planePotential]
  have hz : extChartAt 𝓘(ℝ, ℂ) x x = chartAt ℂ x x := by simp
  have hv : ((4 * Real.pi) • fubiniStudy x) ![u, v] = 4 * Real.pi *
      ((Real.pi * (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2)⁻¹ * (u.re * v.im - v.re * u.im)) :=
    congrArg (fun c => 4 * Real.pi * ((Real.pi * (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2)⁻¹ * c))
      (areaTwoForm_apply u v)
  rw [hz, hv]
  generalize chartAt ℂ x x = z
  have hN : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpi := Real.pi_ne_zero
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  field_simp
  rw [hn]
  ring

/-- The Fubini–Study form is positive. -/
theorem fubiniStudy_pos (x : LinePoints) : 0 < fubiniStudy x ![(1 : ℂ), (lineI x (1 : ℂ) : ℂ)] := by
  have h : (lineI x (1 : ℂ) : ℂ) = Complex.I := mul_one Complex.I
  rw [h, fubiniStudy_one_I]
  positivity

/-- The integral of the density of the Fubini–Study form. -/
theorem integral_inv_pi_mul_sq : ∫ z : ℂ, (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ = 1 := by
  have h1 : ∫ r in Ioi (0 : ℝ), r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ = (2 * Real.pi)⁻¹ := by
    have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -((2 * Real.pi)⁻¹ * (1 + r ^ 2)⁻¹))
        (r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹) r := fun r => by
      have h := ((((hasDerivAt_pow 2 r).const_add 1).inv (by positivity)).const_mul
        (2 * Real.pi)⁻¹).neg
      refine h.congr_deriv ?_
      have : 1 + r ^ 2 ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    have ht : Tendsto (fun r : ℝ => -((2 * Real.pi)⁻¹ * (1 + r ^ 2)⁻¹)) atTop (𝓝 0) := by
      have : Tendsto (fun r : ℝ => (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
      simpa using (this.const_mul (2 * Real.pi)⁻¹).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg (hd 0).continuousAt.continuousWithinAt
      (fun r _ => hd r) (fun r hr => by have : 0 < r := hr; positivity) ht]
    simp
  have h2 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (Real.pi * (1 + ‖Complex.polarCoord.symm p‖ ^ 2) ^ 2)⁻¹ =
        p.1 * (Real.pi * (1 + p.1 ^ 2) ^ 2)⁻¹ * 1 := fun p _ => by
    rw [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
  have := Real.pi_pos
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h2, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹) fun _ : ℝ => (1 : ℝ), h1,
    setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul, mul_one,
    sub_neg_eq_add, ← two_mul, inv_mul_cancel₀ (by positivity)]

/-- A function on the projective line for which `d (du ∘ i)` is a multiple of the Fubini–Study form
has this form zero. -/
theorem eq_zero_of_extDeriv_eq_smul {u : LinePoints → ℝ} {c : ℝ}
    (hu : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 u x)
    (h : ∀ x, Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI u) x = c • fubiniStudy x) :
    c = 0 := by
  have : CompactSpace LinePoints :=
    SchemePoints.compactSpace_analyticPoints (X := AlgebraicGeometry.projectiveLine ℂ)
  have : Nonempty LinePoints := ⟨(linePointsChart 0).symm 0⟩
  have hmax : ∀ {w : LinePoints → ℝ} {b : ℝ}, (∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 w x) →
      (∀ x, Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI w) x = b • fubiniStudy x) →
      0 ≤ b := fun {w b} hw hb => by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (continuous_iff_continuousAt.2 fun x => (hw x).continuousAt).continuousOn
    have h1 := extDeriv_twistedDifferential_nonneg (hw x)
      (differentiableAt_endomorphismInChart_lineI x)
      (fun v => show Complex.I * (Complex.I * (show ℂ from v)) = -(show ℂ from v) by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul])
      (Eventually.of_forall fun y => hx (mem_univ y)) (1 : ℂ)
    rw [hb] at h1
    exact nonneg_of_mul_nonneg_left h1 (fubiniStudy_pos x)
  refine le_antisymm ?_ (hmax hu h)
  have hc : ContDiff ℝ 2 fun r : ℝ => -1 * r := contDiff_const.mul contDiff_id
  have h2 := hmax (w := fun y => -1 * u y) (b := -c)
    (fun x => hc.contDiffAt.contMDiffAt.comp x (hu x)) fun x => by
      rw [extDeriv_twistedDifferential_const_mul lineI (-1) (hu x), h, smul_smul, neg_one_mul]
  linarith

theorem planePotential_inv {z : ℂ} (hz : z ≠ 0) :
    planePotential z⁻¹ = planePotential z + Real.log (‖z‖ ^ 2) := by
  have h0 : 0 < ‖z‖ ^ 2 := by positivity
  have h1 : 1 + ‖z⁻¹‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 := by
    rw [norm_inv]
    field_simp
    ring
  rw [planePotential, planePotential, h1, Real.log_div (by positivity) h0.ne']
  ring

open SchemePoints AlgebraicGeometry in
/-- **The normalisation of the Chern form.**  Let functions `φ i` on the two charts of the
projective line differ by `k log |z|²`, as for the lengths of the `k`-th powers of the two
coordinates in a Hermitian metric.  If `d (dφ i ∘ J)` is `c` times the Fubini–Study form of area
one, then `c = 4π k`. -/
theorem eq_four_pi_mul {φ : Fin 2 → LinePoints → ℝ} {k c : ℝ}
    (hφ : ∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (φ i) x)
    (hk : ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0),
      x ∈ pointsIn (X := projectiveLine ℂ) (lineChart 1) →
        φ 1 x = φ 0 x + k * Real.log (‖lineCoord 0 x‖ ^ 2))
    (h : ∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
      Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI (φ i)) x = c • fubiniStudy x) :
    c = 4 * Real.pi * k := by
  classical
  let ψ : Fin 2 → LinePoints → ℝ := fun i => planePotential ∘ lineCoord i
  let u : LinePoints → ℝ := fun x =>
    if x ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0) then φ 0 x + -k * ψ 0 x
    else φ 1 x + -k * ψ 1 x
  have hu : ∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
      u x = φ i x + -k * ψ i x := by
    refine Fin.forall_fin_two.2 ⟨fun x hx => if_pos hx, fun x hx => ?_⟩
    by_cases h0 : x ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0)
    · have h1 := (mem_lineChart_succ_iff 0 h0).1 hx
      have h2 : ψ 1 x = ψ 0 x + Real.log (‖lineCoord 0 x‖ ^ 2) :=
        (congrArg planePotential (lineCoord_succ 0 h0 hx)).trans (planePotential_inv h1)
      refine (if_pos h0).trans ?_
      rw [hk x h0 hx, h2]
      ring
    · exact if_neg h0
  have hev : ∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
      u =ᶠ[𝓝 x] φ i + fun y => -k * ψ i y := fun i x hx =>
    Filter.eventually_of_mem ((isOpen_pointsIn _).mem_nhds hx) (hu i)
  have hψ : ∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (ψ i) x := fun i x hx =>
    (contDiff_planePotential.contDiffAt.contMDiffAt.comp x
      (contMDiffAt_lineCoord i hx)).of_le ENat.LEInfty.out
  have hc : ContDiff ℝ 2 fun r : ℝ => -k * r := contDiff_const.mul contDiff_id
  have hkψ : ∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (fun y => -k * ψ i y) x := fun i x hx =>
    hc.contDiffAt.contMDiffAt.comp x (hψ i x hx)
  have key := eq_zero_of_extDeriv_eq_smul (u := u) (c := c - 4 * Real.pi * k) (fun x => by
    obtain ⟨i, -, hx⟩ := exists_chartAt_eq x
    exact ((hφ i x hx).add (hkψ i x hx)).congr_of_eventuallyEq (hev i x hx)) fun x => by
      obtain ⟨i, hi, hx⟩ := exists_chartAt_eq x
      rw [extDeriv_twistedDifferential_congr lineI (hev i x hx),
        extDeriv_twistedDifferential_add lineI (hφ i x hx) (hkψ i x hx)
          (differentiableAt_endomorphismInChart_lineI x),
        extDeriv_twistedDifferential_const_mul lineI (-k) (hψ i x hx), extDeriv_planePotential hi]
      refine ContinuousAlternatingMap.ext fun v => ?_
      have h1 : Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI (φ i)) x v =
          c * fubiniStudy x v := congrArg (fun η => η v) (h i x hx)
      show Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI (φ i)) x v +
        -k * (4 * Real.pi * fubiniStudy x v) = (c - 4 * Real.pi * k) * fubiniStudy x v
      rw [h1]
      ring
  exact sub_eq_zero.1 key

end StatementNotions
