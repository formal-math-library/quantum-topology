/-
The complete hyperbolic cylinder on the punctured plane and the distances along its core.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Lemmas.Riemannian.RoundPlane
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The hyperbolic cylinder

On the punctured plane let `r = ‖p‖` and `ρ = log r`.  The metric `dρ² + cosh² ρ dθ²` is that of
the quotient of the hyperbolic plane by a translation of length `2π` along a geodesic; the circle
`r = 1` is the image of that geodesic.  With `q = r²` it is
`(p · v)² / q² + (1 + q)² (p × v)² / (4 q³)`.

* `Riemannian.cylinder`: the punctured plane.
* `Riemannian.cylinderMetric`: this metric, as a smooth Riemannian metric.
* `Riemannian.core`: the core circle, run at unit speed.
* `Riemannian.cylinderForm_polar`: in the coordinates `(ρ, θ)` the metric is
  `dρ² + cosh² ρ dθ²`.
* `Riemannian.riemannianEDist_core`: points of the core whose parameters differ by at most `2π/3`
  are at distance the difference of their parameters.
-/

open scoped Manifold ENNReal Topology ContDiff Real
open Bundle Set MeasureTheory

namespace Riemannian

/-- The punctured plane. -/
abbrev cylinder : TopologicalSpace.Opens E2 := ⟨{p | p ≠ 0}, isOpen_ne⟩

/-- The square of the distance to the origin. -/
noncomputable def sqRadius (p : E2) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- Off the origin the square of the distance to the origin is positive. -/
theorem sqRadius_pos {p : E2} (hp : p ≠ 0) : 0 < sqRadius p := by
  rcases eq_or_ne (p 0) 0 with h0 | h0
  · have h1 : p 1 ≠ 0 := fun h1 ↦ hp (by ext i; fin_cases i <;> simp [h0, h1])
    unfold sqRadius
    positivity
  · unfold sqRadius
    positivity

/-- The functional `v ↦ p · v`. -/
noncomputable def radialPart (p : E2) : E2 →L[ℝ] ℝ :=
  p 0 • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) +
    p 1 • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)

/-- The functional `v ↦ p × v`. -/
noncomputable def angularPart (p : E2) : E2 →L[ℝ] ℝ :=
  p 0 • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) -
    p 1 • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)

/-- The form `(p · v) (p · w) / q² + (1 + q)² (p × v) (p × w) / (4 q³)` at the point `p`. -/
noncomputable def cylinderForm (p : E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (sqRadius p ^ 2)⁻¹ • (radialPart p).smulRight (radialPart p) +
    ((1 + sqRadius p) ^ 2 / (4 * sqRadius p ^ 3)) • (angularPart p).smulRight (angularPart p)

/-- The value of `cylinderForm` on two vectors. -/
theorem cylinderForm_apply (p v w : E2) :
    cylinderForm p v w = (sqRadius p ^ 2)⁻¹ * ((p 0 * v 0 + p 1 * v 1) * (p 0 * w 0 + p 1 * w 1)) +
      (1 + sqRadius p) ^ 2 / (4 * sqRadius p ^ 3) *
        ((p 0 * v 1 - p 1 * v 0) * (p 0 * w 1 - p 1 * w 0)) := by
  simp [cylinderForm, radialPart, angularPart]
  ring

/-- In the coordinates `(ρ, θ) ↦ e^ρ (cos θ, sin θ)` the form is `dρ² + cosh² ρ dθ²`. -/
theorem cylinderForm_polar (ρ θ a b : ℝ) :
    cylinderForm !₂[Real.exp ρ * Real.cos θ, Real.exp ρ * Real.sin θ]
        (a • !₂[Real.exp ρ * Real.cos θ, Real.exp ρ * Real.sin θ] +
          b • !₂[-(Real.exp ρ * Real.sin θ), Real.exp ρ * Real.cos θ])
        (a • !₂[Real.exp ρ * Real.cos θ, Real.exp ρ * Real.sin θ] +
          b • !₂[-(Real.exp ρ * Real.sin θ), Real.exp ρ * Real.cos θ]) =
      a ^ 2 + Real.cosh ρ ^ 2 * b ^ 2 := by
  have hq : sqRadius !₂[Real.exp ρ * Real.cos θ, Real.exp ρ * Real.sin θ] = Real.exp ρ ^ 2 := by
    simp [sqRadius]
    linear_combination Real.exp ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [cylinderForm_apply, hq, Real.cosh_eq, Real.exp_neg]
  have he : Real.exp ρ ≠ 0 := (Real.exp_pos ρ).ne'
  have h1 := Real.cos_sq_add_sin_sq θ
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  linear_combination (16 * a ^ 2 * Real.exp ρ ^ 2 + 4 * (Real.exp ρ ^ 2 + 1) ^ 2 * b ^ 2) *
    (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * h1

/-- Off the origin the form is positive. -/
theorem cylinderForm_pos {p v : E2} (hp : p ≠ 0) (hv : v ≠ 0) : 0 < cylinderForm p v v := by
  have hq := sqRadius_pos hp
  have hv' := sqRadius_pos hv
  rw [cylinderForm_apply]
  have hid : (p 0 * v 0 + p 1 * v 1) ^ 2 + (p 0 * v 1 - p 1 * v 0) ^ 2 =
      sqRadius p * sqRadius v := by simp only [sqRadius]; ring
  rcases eq_or_ne (p 0 * v 0 + p 1 * v 1) 0 with h0 | h0
  · have h1 : 0 < (p 0 * v 1 - p 1 * v 0) ^ 2 := by
      rw [h0] at hid
      nlinarith [mul_pos hq hv']
    rw [h0, mul_zero, mul_zero, zero_add, ← sq]
    positivity
  · have h1 : 0 < (p 0 * v 0 + p 1 * v 1) ^ 2 := by positivity
    simp only [← sq]
    have := sq_nonneg (p 0 * v 1 - p 1 * v 0)
    positivity

/-- The form is a smooth function of the point off the origin. -/
theorem contDiffOn_cylinderForm : ContDiffOn ℝ ∞ cylinderForm {p | p ≠ 0} := by
  have h0 : ContDiff ℝ ∞ fun p : E2 => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : E2 => p 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hq : ContDiff ℝ ∞ sqRadius := (h0.pow 2).add (h1.pow 2)
  have hr : ContDiff ℝ ∞ radialPart :=
    (h0.smul contDiff_const).add (h1.smul contDiff_const)
  have ha : ContDiff ℝ ∞ angularPart :=
    (h0.smul contDiff_const).sub (h1.smul contDiff_const)
  refine (((hq.pow 2).contDiffOn.inv fun p hp => ?_).smul (hr.smulRight hr).contDiffOn).add
    (((((contDiff_const.add hq).pow 2).contDiffOn.div
      (contDiff_const.mul (hq.pow 3)).contDiffOn fun p hp => ?_)).smul
        (ha.smulRight ha).contDiffOn)
  · have := sqRadius_pos hp
    positivity
  · have := sqRadius_pos hp
    positivity

/-- The derivative of the inclusion of the punctured plane is the identity. -/
theorem hasMFDerivAt_val (x : cylinder) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Subtype.val : cylinder → E2) x
      (ContinuousLinearMap.id ℝ E2) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq cylinder (x := x) (H := E2)
  simp only [mfld_simps, chartAt_self_eq] at h ⊢
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (h.symm.filter_mono nhdsWithin_le_nhds) (h.self_of_nhds.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The complete hyperbolic cylinder: the metric `dρ² + cosh² ρ dθ²` of the punctured plane, as a
smooth Riemannian metric. -/
noncomputable def cylinderMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2 (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) where
  inner x := cylinderForm x.1
  symm x v w := by
    have h : ∀ a b : E2, cylinderForm x.1 a b = cylinderForm x.1 b a := fun a b => by
      rw [cylinderForm_apply, cylinderForm_apply]
      ring
    exact h v w
  pos x v hv := cylinderForm_pos x.2 hv
  isVonNBounded x := by
    have hq := sqRadius_pos x.2
    let c : ℝ := min ((sqRadius x.1 ^ 2)⁻¹) ((1 + sqRadius x.1) ^ 2 / (4 * sqRadius x.1 ^ 3))
    have hc : 0 < c := lt_min (by positivity) (by positivity)
    have h : Bornology.IsVonNBounded ℝ {a : E2 | cylinderForm x.1 a a < 1} := by
      refine (NormedSpace.isVonNBounded_ball ℝ E2 (√(c * sqRadius x.1))⁻¹).subset fun a ha => ?_
      rw [Set.mem_ofPred_eq, cylinderForm_apply, ← sq, ← sq] at ha
      have hn : ‖a‖ ^ 2 = sqRadius a := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sqRadius]
      have hid : (x.1 0 * a 0 + x.1 1 * a 1) ^ 2 + (x.1 0 * a 1 - x.1 1 * a 0) ^ 2 =
          sqRadius x.1 * sqRadius a := by simp only [sqRadius]; ring
      have h2 : c * sqRadius x.1 * ‖a‖ ^ 2 < 1 := by
        rw [hn, mul_assoc, ← hid, mul_add]
        refine lt_of_le_of_lt (add_le_add ?_ ?_) ha
        · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have hcq : 0 < √(c * sqRadius x.1) := by positivity
      rw [Metric.mem_ball, dist_zero_right, ← one_div, lt_div_iff₀ hcq]
      refine (sq_lt_one_iff₀ (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    exact h
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! (contDiffOn_cylinderForm.contDiffAt (isOpen_ne.mem_nhds x.2)).contMDiffAt.comp x
      (contMDiff_subtype_val (U := cylinder) (I := 𝓘(ℝ, E2)) x)
    ext v w
    rename_i y
    have hy : achart E2 x = achart E2 y := Subtype.ext rfl
    have hs : y ∈ (chartAt E2 x).source := by
      rw [show chartAt E2 x = chartAt E2 y from congrArg Subtype.val hy]
      exact mem_chart_source E2 y
    have h1 : (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2) : cylinder → Type _) x).symmL ℝ y =
        ContinuousLinearMap.id ℝ E2 := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hs]
      rw [hy]
      exact ContinuousLinearMap.ext fun u => (tangentBundleCore 𝓘(ℝ, E2) cylinder).coordChange_self
        _ _ (mem_chart_source E2 y) u
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, h1,
      Bundle.Trivialization.linearMapAt_apply]
    rw [if_pos ⟨hs, mem_univ _⟩]
    rfl

/-! ### The core circle -/

/-- The core of the cylinder: the unit circle, run at unit speed. -/
noncomputable def core (s : ℝ) : cylinder :=
  ⟨!₂[Real.cos s, Real.sin s], fun h ↦ by
    have h0 := congrArg (fun z : E2 ↦ z 0 ^ 2 + z 1 ^ 2) h
    simp at h0⟩

/-- The core runs at unit speed for the metric of the cylinder. -/
theorem cylinderForm_core (s : ℝ) :
    cylinderForm (core s).1 !₂[-Real.sin s, Real.cos s] !₂[-Real.sin s, Real.cos s] = 1 := by
  have hq : sqRadius (core s).1 = 1 := by simp [sqRadius, core]
  rw [cylinderForm_apply, hq]
  simp only [core, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (Real.cos s ^ 2 + Real.sin s ^ 2 + 1) * Real.cos_sq_add_sin_sq s

/-- The core is continuously differentiable. -/
theorem contMDiff_core : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 core := by
  suffices ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ (Subtype.val ∘ core) from
    ((ContMDiff.subtypeVal_comp_iff cylinder core).1 this).of_le (by norm_num)
  refine ContDiff.contMDiff ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

/-- The velocity of the core. -/
theorem mfderiv_core (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) core t 1 = (!₂[-Real.sin t, Real.cos t] : E2) := by
  have h := (hasMFDerivAt_val (core t)).comp t
    ((contMDiff_core t).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd : HasDerivAt (fun s ↦ (core s).1) (!₂[-Real.sin t, Real.cos t] : E2) t := by
    have h2 : HasDerivAt (fun s ↦ Real.cos s • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
        Real.sin s • (EuclideanSpace.single 1 (1 : ℝ) : E2))
        ((-Real.sin t) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
          Real.cos t • (EuclideanSpace.single 1 (1 : ℝ) : E2)) t :=
      ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
    convert! h2 using 1
    · funext s
      ext i
      fin_cases i <;> simp [core]
    · ext i
      fin_cases i <;> simp
  have h2 := DFunLike.congr_fun
    (h.mfderiv.symm.trans (mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv)) (1 : ℝ)
  refine h2.trans ?_
  exact one_smul ℝ _

/-- The sine of the angle between a point and the point of parameter `t` of the core. -/
noncomputable def angleHeight (t : ℝ) (p : E2) : ℝ :=
  (p 1 * Real.cos t - p 0 * Real.sin t) / √(sqRadius p)

/-- The derivative of `angleHeight t` is bounded by `√(1 - h²)` times the norm of the metric. -/
theorem exists_hasFDerivAt_angleHeight (t : ℝ) {p : E2} (hp : p ≠ 0) :
    ∃ D : E2 →L[ℝ] ℝ, HasFDerivAt (angleHeight t) D p ∧
      ∀ v, D v ^ 2 ≤ (1 - angleHeight t p ^ 2) * cylinderForm p v v := by
  have hq := sqRadius_pos hp
  have h0 : HasFDerivAt (fun q : E2 => q 0) (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : E2 => q 1) (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have hN : HasFDerivAt sqRadius _ p := (h0.pow 2).add (h1.pow 2)
  have hi := (hasDerivAt_inv (Real.sqrt_pos.2 hq).ne').comp_hasFDerivAt p (hN.sqrt hq.ne')
  have h := ((h1.mul_const (Real.cos t)).sub (h0.mul_const (Real.sin t))).mul hi
  refine ⟨_, h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _), fun v ↦ ?_⟩
  have e0 : (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) v = v 0 := rfl
  have e1 : (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) v = v 1 := rfl
  simp only [add_apply, sub_apply, smul_apply, e0, e1, smul_eq_mul, Pi.sub_apply,
    Function.comp_apply, nsmul_eq_mul, cylinderForm_apply, angleHeight]
  obtain ⟨r, hr, hqr⟩ : ∃ r : ℝ, 0 < r ∧ sqRadius p = r ^ 2 :=
    ⟨_, Real.sqrt_pos.2 hq, (Real.sq_sqrt hq.le).symm⟩
  rw [hqr, Real.sqrt_sq hr.le]
  have hqr' : p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := hqr
  set A := p 0 * v 1 - p 1 * v 0 with hA
  set B := p 0 * Real.cos t + p 1 * Real.sin t with hB
  have eB : B ^ 2 = r ^ 2 - (p 1 * Real.cos t - p 0 * Real.sin t) ^ 2 := by
    rw [← hqr', hB]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq t
  have hle : B ^ 2 * A ^ 2 / r ^ 6 ≤ B ^ 2 / r ^ 2 *
      ((p 0 * v 0 + p 1 * v 1) ^ 2 / r ^ 4 + (1 + r ^ 2) ^ 2 / (4 * r ^ 6) * A ^ 2) := by
    have e : B ^ 2 * A ^ 2 / r ^ 6 = B ^ 2 / r ^ 2 * (A ^ 2 / r ^ 4) := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : A ^ 2 / r ^ 4 ≤ (1 + r ^ 2) ^ 2 / (4 * r ^ 6) * A ^ 2 := by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg A)
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (r ^ 2 - 1), pow_nonneg hr.le 4]
    have : 0 ≤ (p 0 * v 0 + p 1 * v 1) ^ 2 / r ^ 4 := by positivity
    linarith
  refine (le_of_eq ?_).trans (hle.trans_eq ?_)
  · rw [hA, hB]
    field_simp
    norm_num
    rw [← hqr']
    ring
  · rw [eB]
    field_simp

/-- The clamped arcsine of `angleHeight t` is continuously differentiable on the cylinder. -/
theorem contMDiff_clampArcsin_angleHeight (t : ℝ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 fun x : cylinder ↦ clampArcsin (angleHeight t x.1) := by
  intro x
  have hq := sqRadius_pos x.2
  have h0 : ContDiff ℝ 1 fun p : E2 => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 fun p : E2 => p 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ 1 sqRadius := (h0.pow 2).add (h1.pow 2)
  have hh : ContDiffAt ℝ 1 (angleHeight t) x.1 :=
    ((h1.mul contDiff_const).sub (h0.mul contDiff_const)).contDiffAt.div
      (hN.contDiffAt.sqrt hq.ne') (Real.sqrt_pos.2 hq).ne'
  exact (contDiff_clampArcsin.contDiffAt.comp x.1 hh).contMDiffAt.comp x
    (contMDiff_subtype_val (U := cylinder) (I := 𝓘(ℝ, E2)) x)

/-- For each `t` the clamped arcsine of `angleHeight t` does not increase distances. -/
theorem ofReal_abs_sub_clampArcsin_le (t : ℝ) (a b : cylinder) :
    ENNReal.ofReal |clampArcsin (angleHeight t a.1) - clampArcsin (angleHeight t b.1)| ≤
      (letI : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨cylinderMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E2) a b) := by
  rw [riemannianEDist_eq_sqrt cylinderMetric]
  let _ : ∀ x : cylinder, ENorm (TangentSpace 𝓘(ℝ, E2) x) :=
    fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (cylinderMetric.inner x v v))⟩
  refine ofReal_abs_sub_le_riemannianEDist_of_mfderiv (M := cylinder)
    (contMDiff_clampArcsin_angleHeight t) (fun x v ↦ ?_) a b
  obtain ⟨D, hD, hb⟩ := exists_hasFDerivAt_angleHeight t x.2
  have hcomp := (((hasDerivAt_clampArcsin _).comp_hasFDerivAt x.1 hD).hasMFDerivAt).comp x
    (hasMFDerivAt_val x)
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y : cylinder ↦ clampArcsin (angleHeight t y.1)) x v =
      clampDeriv (angleHeight t x.1) * D v := by
    refine (DFunLike.congr_fun hcomp.mfderiv v).trans ?_
    rfl
  refine ENNReal.ofReal_le_ofReal ?_
  rw [e]
  apply Real.abs_le_sqrt
  have h2 := clampDeriv_sq_mul_le (angleHeight t x.1)
  have h3 : ∀ a : E2, 0 ≤ cylinderForm x.1 a a := fun a ↦ by
    rw [cylinderForm_apply, ← sq, ← sq]
    have := sqRadius_pos x.2
    positivity
  change _ ≤ cylinderForm x.1 v v
  calc (clampDeriv (angleHeight t x.1) * D v) ^ 2
      = clampDeriv (angleHeight t x.1) ^ 2 * D v ^ 2 := mul_pow _ _ _
    _ ≤ clampDeriv (angleHeight t x.1) ^ 2 *
          ((1 - angleHeight t x.1 ^ 2) * cylinderForm x.1 v v) :=
        mul_le_mul_of_nonneg_left (hb v) (sq_nonneg _)
    _ = clampDeriv (angleHeight t x.1) ^ 2 * (1 - angleHeight t x.1 ^ 2) *
          cylinderForm x.1 v v := by ring
    _ ≤ 1 * cylinderForm x.1 v v := mul_le_mul_of_nonneg_right h2 (h3 v)
    _ = cylinderForm x.1 v v := one_mul _

/-- At a point of the core the height is the sine of the difference of the parameters. -/
theorem angleHeight_core (t u : ℝ) : angleHeight t (core u).1 = Real.sin (u - t) := by
  have hq : sqRadius (core u).1 = 1 := by simp [sqRadius, core]
  rw [angleHeight, hq, Real.sqrt_one, div_one, Real.sin_sub]
  simp only [core, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Two points of the core whose parameters differ by at most `2π/3` are at distance the
difference of their parameters. -/
theorem riemannianEDist_core {s s' : ℝ} (h : |s - s'| ≤ 2 * π / 3) :
    (letI : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨cylinderMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E2) (core s) (core s')) = ENNReal.ofReal |s - s'| := by
  wlog hle : s ≤ s' generalizing s s'
  · let _ : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
      ⟨cylinderMetric.toRiemannianMetric⟩
    rw [Manifold.riemannianEDist_comm, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  refine le_antisymm ?_ ?_
  · rw [riemannianEDist_eq_sqrt cylinderMetric]
    refine (riemannianEDist_le_lintegral (M := cylinder) cylinderMetric.inner
      contMDiff_core.contMDiffOn hle).trans ?_
    have h1 : ∀ u ∈ Icc s s', ENNReal.ofReal (Real.sqrt (cylinderMetric.inner (core u)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) core u 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) core u 1))) = 1 := by
      intro u _
      rw [mfderiv_core]
      have : cylinderMetric.inner (core u) !₂[-Real.sin u, Real.cos u]
          !₂[-Real.sin u, Real.cos u] = 1 := cylinderForm_core u
      rw [this]
      simp
    refine (le_of_eq (setLIntegral_congr_fun measurableSet_Icc h1)).trans ?_
    simp [abs_of_nonpos (sub_nonpos.2 hle)]
  · have hc := ofReal_abs_sub_clampArcsin_le ((s + s') / 2) (core s) (core s')
    rwa [angleHeight_core, angleHeight_core, clampArcsin_sin, clampArcsin_sin,
      show s - (s + s') / 2 - (s' - (s + s') / 2) = s - s' by ring] at hc
    · rw [show s' - (s + s') / 2 = -((s - s') / 2) by ring, abs_neg, abs_div, abs_two]
      linarith
    · rw [show s - (s + s') / 2 = (s - s') / 2 by ring, abs_div, abs_two]
      linarith

/-- The arcs of the core between two points and the whole core: a point at distance less than
`π/2` from `core θ` is `core (θ + d)` with `|d|` that distance. -/
theorem eq_core_of_riemannianEDist_lt {θ θ' u : ℝ} (hu : |u| < π / 2)
    (h : (letI : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨cylinderMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E2) (core θ) (core θ')) = ENNReal.ofReal |u|) :
    core θ' = core (θ + u) ∨ core θ' = core (θ - u) := by
  have hp := Real.pi_pos
  obtain ⟨n, d, hd, rfl⟩ : ∃ (n : ℤ) (d : ℝ), d ∈ Ioc (-π) π ∧ θ' = θ + d + n * (2 * π) := by
    refine ⟨toIocDiv Real.two_pi_pos (-π) (θ' - θ), toIocMod Real.two_pi_pos (-π) (θ' - θ), ?_, ?_⟩
    · have := toIocMod_mem_Ioc Real.two_pi_pos (-π) (θ' - θ)
      rwa [show -π + 2 * π = π by ring] at this
    · have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (θ' - θ)
      rw [zsmul_eq_mul] at this
      linarith
  have hper : core (θ + d + n * (2 * π)) = core (θ + d) := by
    apply Subtype.ext
    simp [core]
  rw [hper] at h ⊢
  have hle : |d| ≤ 2 * π / 3 := by
    by_contra hcon
    have hcos : Real.cos d < -1 / 2 := by
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π / 3) (y := |d|) (by positivity)
        (abs_le.2 ⟨hd.1.le, hd.2⟩) (not_le.1 hcon)
      rw [Real.cos_abs] at h1
      refine h1.trans_eq ?_
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hmono : StrictMono clampArcsin := strictMono_of_deriv_pos fun x ↦ by
      rw [(hasDerivAt_clampArcsin x).deriv, clampDeriv]
      have := min_le_right (x ^ 2) (3 / 4 : ℝ)
      exact inv_pos.2 (Real.sqrt_pos.2 (by linarith))
    have h1 := ofReal_abs_sub_clampArcsin_le (θ + π / 2) (core (θ + d)) (core θ)
    let _ : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
      ⟨cylinderMetric.toRiemannianMetric⟩
    rw [angleHeight_core, angleHeight_core, Manifold.riemannianEDist_comm, h,
      show θ + d - (θ + π / 2) = d - π / 2 by ring, show θ - (θ + π / 2) = -(π / 2) by ring,
      Real.sin_sub_pi_div_two, Real.sin_neg, Real.sin_pi_div_two,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg u)] at h1
    have h2 : π / 6 ≤ clampArcsin (-Real.cos d) := by
      have e := clampArcsin_sin (θ := π / 6) (by rw [abs_of_pos (by positivity)]; linarith)
      rw [Real.sin_pi_div_six] at e
      rw [← e]
      exact hmono.monotone (by linarith)
    have h3 : clampArcsin (-1) ≤ -(π / 3) := by
      have e := clampArcsin_sin (θ := -(π / 3)) (by rw [abs_neg, abs_of_pos (by positivity)])
      rw [Real.sin_neg, Real.sin_pi_div_three] at e
      rw [← e]
      refine hmono.monotone ?_
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have := le_abs_self (clampArcsin (-Real.cos d) - clampArcsin (-1))
    linarith
  rw [riemannianEDist_core (by rwa [show θ - (θ + d) = -d by ring, abs_neg]),
    show θ - (θ + d) = -d by ring, abs_neg,
    ENNReal.ofReal_eq_ofReal_iff (abs_nonneg d) (abs_nonneg u), abs_eq_abs] at h
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- No curve runs injectively over an open interval and onto the core preserving distances near
each parameter: the core is a closed geodesic. -/
theorem not_injOn_of_image_eq_range_core {γ : ℝ → cylinder} {J : Set ℝ} (hJo : IsOpen J)
    (hJn : J.Nonempty) (hγ : γ '' J = range core)
    (hd : letI : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨cylinderMetric.toRiemannianMetric⟩
      ∀ t ∈ J, ∃ ε : ℝ, 0 < ε ∧ ∀ s s' : ℝ, |s - t| < ε → |s' - t| < ε →
        Manifold.riemannianEDist 𝓘(ℝ, E2) (γ s) (γ s') = ENNReal.ofReal |s - s'|) :
    ¬ InjOn γ J := by
  let _ : RiemannianBundle (fun x : cylinder => TangentSpace 𝓘(ℝ, E2) x) :=
    ⟨cylinderMetric.toRiemannianMetric⟩
  intro hinj
  have hloc : ∀ θ : ℝ, ∃ t δ : ℝ, 0 < δ ∧ Icc (t - δ) (t + δ) ⊆ J ∧
      core '' Ioo (θ - δ) (θ + δ) ⊆ γ '' Icc (t - δ) (t + δ) := by
    intro θ
    obtain ⟨t, ht, hte⟩ : core θ ∈ γ '' J := hγ ▸ mem_range_self θ
    obtain ⟨ε, hε, h⟩ := hd t ht
    obtain ⟨η, hη, hηJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJo.mem_nhds ht)
    rw [Real.closedBall_eq_Icc] at hηJ
    set δ := min η (min (ε / 2) (π / 4)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hsub : Icc (t - δ) (t + δ) ⊆ J :=
      (Icc_subset_Icc (by linarith [min_le_left η (min (ε / 2) (π / 4))])
        (by linarith [min_le_left η (min (ε / 2) (π / 4))])).trans hηJ
    refine ⟨t, δ, hδ0, hsub, ?_⟩
    rintro - ⟨a, ha, rfl⟩
    have key : ∀ u : ℝ, |u| < δ →
        γ (t + u) = core (θ + u) ∨ γ (t + u) = core (θ - u) := by
      intro u hu
      have huε : |u| < ε := hu.trans_le ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by linarith)))
      have hup : |u| < π / 2 := hu.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (by linarith [Real.pi_pos])))
      have hm : t + u ∈ J := hsub ⟨by linarith [abs_lt.1 hu], by linarith [abs_lt.1 hu]⟩
      obtain ⟨θ', hθ'⟩ : γ (t + u) ∈ range core := hγ ▸ mem_image_of_mem γ hm
      have h1 := h t (t + u) (by simpa using hε) (by rwa [add_sub_cancel_left])
      rw [sub_add_cancel_left, abs_neg, hte, ← hθ'] at h1
      rw [← hθ']
      exact eq_core_of_riemannianEDist_lt hup h1
    obtain ⟨u, rfl⟩ : ∃ u, a = θ + u := ⟨a - θ, by ring⟩
    have hu : |u| < δ := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hin : ∀ v : ℝ, |v| < δ → t + v ∈ Icc (t - δ) (t + δ) := fun v hv ↦
      ⟨by linarith [abs_lt.1 hv], by linarith [abs_lt.1 hv]⟩
    have hu' : |-u| < δ := by rwa [abs_neg]
    rcases key u hu with h1 | h1
    · exact ⟨_, hin u hu, h1⟩
    rcases key (-u) hu' with h2 | h2
    · rw [← sub_eq_add_neg θ u] at h2
      have h3 := hinj (hsub (hin u hu)) (hsub (hin (-u) hu')) (h1.trans h2.symm)
      have h4 : u = 0 := by linarith
      exact ⟨_, hin u hu, by rw [h1, h4, sub_zero, add_zero]⟩
    · rw [sub_neg_eq_add] at h2
      exact ⟨_, hin (-u) hu', h2⟩
  choose t δ hδ hsub himg using hloc
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun θ ↦ Ioo (θ - δ θ) (θ + δ θ))
    (fun _ ↦ isOpen_Ioo) (s := Icc 0 (2 * π))
    fun θ _ ↦ mem_iUnion.2 ⟨θ, by linarith [hδ θ], by linarith [hδ θ]⟩
  let K : Set ℝ := ⋃ θ ∈ F, Icc (t θ - δ θ) (t θ + δ θ)
  have hK : IsCompact K := F.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc
  have hKJ : K = J := by
    refine subset_antisymm (iUnion₂_subset fun θ _ ↦ hsub θ) fun x hx ↦ ?_
    obtain ⟨a, ha⟩ : γ x ∈ range core := hγ ▸ mem_image_of_mem γ hx
    have hmem : toIcoMod Real.two_pi_pos 0 a ∈ Icc 0 (2 * π) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 a
      exact ⟨this.1, by linarith [this.2]⟩
    obtain ⟨θ, hθF, hθ⟩ := mem_iUnion₂.1 (hF hmem)
    have e : core (toIcoMod Real.two_pi_pos 0 a) = γ x := by
      rw [← ha]
      apply Subtype.ext
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      generalize toIcoDiv Real.two_pi_pos 0 a = n
      simp [core]
    obtain ⟨y, hy, hye⟩ := himg θ ⟨_, hθ, e⟩
    exact mem_iUnion₂.2 ⟨θ, hθF, hinj (hsub θ hy) hx hye ▸ hy⟩
  rw [hKJ] at hK
  rcases isClopen_iff.1 ⟨hK.isClosed, hJo⟩ with hJ | hJ
  · exact hJn.ne_empty hJ
  · exact noncompact_univ ℝ (hJ ▸ hK)

end Riemannian
