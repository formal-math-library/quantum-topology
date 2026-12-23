/-
The plane with the metric of the round sphere, and the distances along its equator.
-/
import Canon.Lemmas.Riemannian.GeodesicDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A geodesic that does not realise the distance: the equator of the round sphere

* `Riemannian.roundMetric`: the metric `4 (dx² + dy²) / (1 + x² + y²)²` on the plane, the round
  sphere without a point in stereographic coordinates, as a smooth Riemannian metric.
* `Riemannian.equator`: the curve `s ↦ (sin s / (1 + cos s), 0)`, `-π < s < π`, which traces the
  axis `y = 0` (`Riemannian.image_equator`) at unit speed.
* `Riemannian.riemannianEDist_roundMetric_equator`: two points of the equator whose parameters
  differ by at most `2π/3` are at distance the difference of their parameters.
* `Riemannian.riemannianEDist_roundMetric_le_pi`: the points `(r, 0)` and `(-r, 0)` are at
  distance at most `π`.
* `Riemannian.exists_riemannianEDist_roundMetric_ne`: no curve traces the axis `y = 0` preserving
  the distances between all its parameters.
-/

open scoped Manifold ENNReal Topology ContDiff Real
open Bundle Set MeasureTheory

namespace Riemannian

/-- The plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The function `1 + x² + y²` on the plane. -/
noncomputable def roundDenom (p : E2) : ℝ := 1 + p 0 ^ 2 + p 1 ^ 2

/-- The function `1 + x² + y²` is positive. -/
theorem roundDenom_pos (p : E2) : 0 < roundDenom p := by
  unfold roundDenom
  positivity

/-- The form `4 (dx² + dy²) / (1 + x² + y²)²` at the point `p` of the plane. -/
noncomputable def roundForm (p : E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (2 / roundDenom p) ^ 2 • innerSL ℝ

/-- The value of the form `roundForm p` on two vectors `v` and `w` is `(2 / (1 + x² + y²))² (v₀ w₀ +
v₁ w₁)`. -/
theorem roundForm_apply (p v w : E2) :
    roundForm p v w = (2 / roundDenom p) ^ 2 * (v 0 * w 0 + v 1 * w 1) := by
  rw [roundForm, smul_apply, smul_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, smul_eq_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The value of the form `roundForm p` on a vector `v` and itself is `(2 / (1 + x² + y²))² ‖v‖²`.
-/
theorem roundForm_self (p v : E2) : roundForm p v v = (2 / roundDenom p) ^ 2 * ‖v‖ ^ 2 := by
  rw [roundForm, smul_apply, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]

/-- The form `roundForm p` is a smooth function of the point `p` of the plane. -/
theorem contDiff_roundForm : ContDiff ℝ ∞ roundForm := by
  have h0 : ContDiff ℝ ∞ fun p : E2 => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : E2 => p 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ ∞ roundDenom := (contDiff_const.add (h0.pow 2)).add (h1.pow 2)
  exact contDiff_smul_const ((contDiff_const.div hN fun p => (roundDenom_pos p).ne').pow 2) _

set_option backward.isDefEq.respectTransparency false in
/-- The round sphere without a point: the metric `4 (dx² + dy²) / (1 + x² + y²)²` on the plane,
the metric of the unit sphere in stereographic coordinates, as a smooth Riemannian metric. -/
noncomputable def roundMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2 (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) where
  inner := roundForm
  symm p v w := by
    have h : ∀ a b : E2, roundForm p a b = roundForm p b a := fun a b => by
      rw [roundForm_apply, roundForm_apply]
      ring
    exact h v w
  pos p v hv := by
    have h : ∀ a : E2, a ≠ 0 → 0 < roundForm p a a := fun a ha => by
      rw [roundForm_self]
      have := roundDenom_pos p
      have := norm_pos_iff.2 ha
      positivity
    exact h v hv
  isVonNBounded p := by
    have h : Bornology.IsVonNBounded ℝ {a : E2 | roundForm p a a < 1} := by
      refine (NormedSpace.isVonNBounded_ball ℝ E2 (roundDenom p / 2)).subset fun a ha => ?_
      rw [Set.mem_ofPred_eq, roundForm_self] at ha
      rw [Metric.mem_ball, dist_zero_right]
      have hN := roundDenom_pos p
      have h2 : (2 / roundDenom p * ‖a‖) ^ 2 < 1 ^ 2 := by rw [mul_pow]; simpa using ha
      have h3 := abs_lt_of_sq_lt_sq h2 zero_le_one
      rw [abs_of_nonneg (by positivity)] at h3
      rw [lt_div_iff₀ two_pos]
      rw [div_mul_eq_mul_div, div_lt_one hN] at h3
      linarith
    exact h
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contDiff_roundForm.contDiffAt.contMDiffAt (x := x)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-! ### The equator -/

/-- The curve `s ↦ (sin s / (1 + cos s), 0)` of the plane, for `-π < s < π`: in stereographic
coordinates, the great circle of the unit sphere through the two poles, without the pole of
projection, parametrised by arc length from the other pole. -/
noncomputable def equator (s : ℝ) : E2 := !₂[Real.sin s / (1 + Real.cos s), 0]

/-- The point `equator s` is the multiple `sin s / (1 + cos s)` of the first unit vector of the
plane. -/
theorem equator_eq_smul :
    equator = fun s : ℝ ↦
      (Real.sin s / (1 + Real.cos s)) • (EuclideanSpace.single 0 (1 : ℝ) : E2) := by
  funext s
  ext i
  fin_cases i <;> simp [equator]

/-- The curve `equator` is odd: `equator (-s) = -equator s`. -/
theorem equator_neg (s : ℝ) : equator (-s) = -equator s := by
  ext i
  fin_cases i <;> simp [equator, neg_div]

/-- `1 + cos s` is positive for `-π < s < π`. -/
theorem one_add_cos_pos {s : ℝ} (h₁ : -π < s) (h₂ : s < π) : 0 < 1 + Real.cos s := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) le_rfl (abs_lt.2 ⟨h₁, h₂⟩)
  rw [Real.cos_pi, Real.cos_abs] at h
  linarith

/-- The velocity of the equator. -/
theorem hasDerivAt_equator {s : ℝ} (hs : 1 + Real.cos s ≠ 0) :
    HasDerivAt equator !₂[1 / (1 + Real.cos s), 0] s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s / (1 + Real.cos s)) (1 / (1 + Real.cos s)) s := by
    have h := (Real.hasDerivAt_sin s).div ((Real.hasDerivAt_cos s).const_add 1) hs
    have e : (Real.cos s * (1 + Real.cos s) - Real.sin s * -Real.sin s) / (1 + Real.cos s) ^ 2 =
        1 / (1 + Real.cos s) := by
      field_simp
      linear_combination Real.sin_sq_add_cos_sq s
    rw [e] at h
    exact h
  have e' : (!₂[1 / (1 + Real.cos s), 0] : E2) =
      (1 / (1 + Real.cos s)) • (EuclideanSpace.single 0 (1 : ℝ) : E2) := by
    ext i
    fin_cases i <;> simp
  rw [equator_eq_smul, e']
  exact h1.smul_const _

/-- At the point `equator s`, where `1 + cos s ≠ 0`, the function `1 + x² + y²` has the value `2 /
(1 + cos s)`. -/
theorem roundDenom_equator {s : ℝ} (hs : 1 + Real.cos s ≠ 0) :
    roundDenom (equator s) = 2 / (1 + Real.cos s) := by
  simp only [roundDenom, equator, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq s

/-- The equator has unit speed for the round metric. -/
theorem roundForm_equator {s : ℝ} (hs : 1 + Real.cos s ≠ 0) :
    roundForm (equator s) !₂[1 / (1 + Real.cos s), 0] !₂[1 / (1 + Real.cos s), 0] = 1 := by
  rw [roundForm_apply, roundDenom_equator hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- For the round metric, the distance of two points of the equator is at most the difference of
their parameters. -/
theorem riemannianEDist_roundMetric_equator_le {a b : ℝ} (ha : -π < a) (hab : a ≤ b)
    (hb : b < π) :
    (letI : RiemannianBundle (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨roundMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E2) (equator a) (equator b)) ≤ ENNReal.ofReal (b - a) := by
  rw [riemannianEDist_eq_sqrt roundMetric]
  have hne : ∀ t ∈ Icc a b, 1 + Real.cos t ≠ 0 := fun t ht ↦
    (one_add_cos_pos (ha.trans_le ht.1) (ht.2.trans_lt hb)).ne'
  have hc : ContDiffOn ℝ 1 equator (Icc a b) := by
    rw [equator_eq_smul]
    exact (Real.contDiff_sin.contDiffOn.div (contDiff_const.add Real.contDiff_cos).contDiffOn
      hne).smul contDiffOn_const
  have hm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 equator (Icc a b) := hc.contMDiffOn
  refine (riemannianEDist_le_lintegral (M := E2) roundMetric.inner hm hab).trans ?_
  have h1 : ∀ t ∈ Icc a b, ENNReal.ofReal (Real.sqrt (roundMetric.inner (equator t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) equator t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) equator t 1))) = 1 := by
    intro t ht
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) equator t 1 = !₂[1 / (1 + Real.cos t), 0] := by
      rw [mfderiv_eq_fderiv, (hasDerivAt_equator (hne t ht)).hasFDerivAt.fderiv]
      exact one_smul ℝ _
    rw [hd]
    have : roundMetric.inner (equator t) !₂[1 / (1 + Real.cos t), 0]
        !₂[1 / (1 + Real.cos t), 0] = 1 := roundForm_equator (hne t ht)
    rw [this]
    simp
  refine (le_of_eq (setLIntegral_congr_fun measurableSet_Icc h1)).trans ?_
  simp

/-- For the round metric, the points `(r, 0)` and `(-r, 0)` of the plane are at distance at most
`π`: the half-circle about the origin between them is not longer. -/
theorem riemannianEDist_roundMetric_le_pi (r : ℝ) :
    (letI : RiemannianBundle (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨roundMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E2) (!₂[r, 0] : E2) !₂[-r, 0]) ≤ ENNReal.ofReal π := by
  rw [riemannianEDist_eq_sqrt roundMetric]
  let c : ℝ → E2 := fun θ ↦ (r * Real.cos θ) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
    (r * Real.sin θ) • (EuclideanSpace.single 1 (1 : ℝ) : E2)
  have hc' : ∀ θ : ℝ, HasDerivAt c ((r * -Real.sin θ) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
      (r * Real.cos θ) • (EuclideanSpace.single 1 (1 : ℝ) : E2)) θ := fun θ ↦
    (((Real.hasDerivAt_cos θ).const_mul r).smul_const _).add
      (((Real.hasDerivAt_sin θ).const_mul r).smul_const _)
  have hc : ContDiff ℝ 1 c :=
    ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
      ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
  have hm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) 1 c (Icc 0 π) := hc.contMDiff.contMDiffOn
  have e0 : c 0 = !₂[r, 0] := by
    ext i
    fin_cases i <;> simp [c]
  have e1 : c π = !₂[-r, 0] := by
    ext i
    fin_cases i <;> simp [c]
  rw [← e0, ← e1]
  refine (riemannianEDist_le_lintegral (M := E2) roundMetric.inner hm Real.pi_pos.le).trans ?_
  have h1 : ∀ t : ℝ, ENNReal.ofReal (Real.sqrt (roundMetric.inner (c t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c t 1))) ≤ 1 := by
    intro t
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) c t 1 =
        (r * -Real.sin t) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
          (r * Real.cos t) • (EuclideanSpace.single 1 (1 : ℝ) : E2) := by
      rw [mfderiv_eq_fderiv, (hc' t).hasFDerivAt.fderiv]
      exact one_smul ℝ _
    rw [hd]
    have : roundMetric.inner (c t) ((r * -Real.sin t) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
        (r * Real.cos t) • (EuclideanSpace.single 1 (1 : ℝ) : E2))
        ((r * -Real.sin t) • (EuclideanSpace.single 0 (1 : ℝ) : E2) +
        (r * Real.cos t) • (EuclideanSpace.single 1 (1 : ℝ) : E2)) ≤ 1 := by
      change roundForm _ _ _ ≤ 1
      rw [roundForm_apply]
      have hN : roundDenom (c t) = 1 + r ^ 2 := by
        simp only [roundDenom, c]
        simp
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
      rw [hN]
      simp
      have h2 : (0 : ℝ) < 1 + r ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (r ^ 2 - 1)]
    rw [ENNReal.ofReal_le_one]
    exact Real.sqrt_le_one.2 this
  refine (lintegral_mono fun t ↦ h1 t).trans ?_
  simp

/-! ### A clamped arcsine -/

/-- The function `1 / √(1 - min (u², 3/4))`: the derivative of the arcsine where `u² ≤ 3/4`, and
the constant `2` elsewhere. -/
noncomputable def clampDeriv (u : ℝ) : ℝ := (√(1 - min (u ^ 2) (3 / 4)))⁻¹

/-- The function `clampDeriv` is continuous. -/
theorem continuous_clampDeriv : Continuous clampDeriv := by
  have hpos : ∀ u : ℝ, √(1 - min (u ^ 2) (3 / 4)) ≠ 0 := fun u ↦
    (Real.sqrt_pos.2 (by have := min_le_right (u ^ 2) (3 / 4 : ℝ); linarith)).ne'
  exact (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_pow 2).min continuous_const))).inv₀ hpos

/-- The product `clampDeriv u ^ 2 * (1 - u ^ 2)` is at most `1`. -/
theorem clampDeriv_sq_mul_le (u : ℝ) : clampDeriv u ^ 2 * (1 - u ^ 2) ≤ 1 := by
  have h1 : (0 : ℝ) < 1 - min (u ^ 2) (3 / 4) := by
    have := min_le_right (u ^ 2) (3 / 4 : ℝ)
    linarith
  rw [clampDeriv, inv_pow, Real.sq_sqrt h1.le, inv_mul_le_iff₀ h1, mul_one]
  have := min_le_left (u ^ 2) (3 / 4 : ℝ)
  linarith

/-- The primitive of `clampDeriv` that vanishes at `0`: the arcsine where `u² ≤ 3/4`, continued
with the constant slope `2`. -/
noncomputable def clampArcsin (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, clampDeriv v

/-- The function `clampArcsin` has the derivative `clampDeriv u` at the point `u`. -/
theorem hasDerivAt_clampArcsin (u : ℝ) : HasDerivAt clampArcsin (clampDeriv u) u :=
  (continuous_clampDeriv.integral_hasStrictDerivAt 0 u).hasDerivAt

/-- The function `clampArcsin` is continuously differentiable. -/
theorem contDiff_clampArcsin : ContDiff ℝ 1 clampArcsin := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_clampArcsin u).differentiableAt, ?_⟩
  rw [show deriv clampArcsin = clampDeriv from funext fun u ↦ (hasDerivAt_clampArcsin u).deriv]
  exact continuous_clampDeriv

/-- The function `clampArcsin` agrees with the arcsine at the points `u` with `u² ≤ 3/4`. -/
theorem clampArcsin_eq_arcsin {u : ℝ} (hu : u ^ 2 ≤ 3 / 4) : clampArcsin u = Real.arcsin u := by
  have hd : ∀ v ∈ uIcc 0 u, HasDerivAt Real.arcsin (clampDeriv v) v := by
    intro v hv
    have hv2 : v ^ 2 ≤ 3 / 4 := by
      rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    have e : clampDeriv v = 1 / √(1 - v ^ 2) := by rw [clampDeriv, min_eq_left hv2, one_div]
    rw [e]
    exact Real.hasDerivAt_arcsin (by nlinarith) (by nlinarith)
  rw [clampArcsin, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_clampDeriv.intervalIntegrable 0 u), Real.arcsin_zero, sub_zero]

/-- The clamped arcsine inverts the sine on `[-π/3, π/3]`. -/
theorem clampArcsin_sin {θ : ℝ} (hθ : |θ| ≤ π / 3) : clampArcsin (Real.sin θ) = θ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have hp := Real.pi_pos
  have hs : Real.sin θ ^ 2 ≤ 3 / 4 := by
    have hc : 1 / 2 ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) hθ
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [clampArcsin_eq_arcsin hs, Real.arcsin_sin (by linarith) (by linarith)]

/-! ### Heights on the sphere -/

/-- The function `(2 x cos t + (x² + y² - 1) sin t) / (1 + x² + y²)` on the plane: in
stereographic coordinates, the height of a point of the unit sphere above the plane through the
centre that is orthogonal to the equator at its point of parameter `t`. -/
noncomputable def roundHeight (t : ℝ) (p : E2) : ℝ :=
  (2 * Real.cos t * p 0 + (p 0 ^ 2 + p 1 ^ 2 - 1) * Real.sin t) / roundDenom p

/-- Along the equator the height is the sine of the difference of the parameters. -/
theorem roundHeight_equator (t : ℝ) {s : ℝ} (hs : 1 + Real.cos s ≠ 0) :
    roundHeight t (equator s) = Real.sin (s - t) := by
  rw [roundHeight, roundDenom_equator hs, Real.sin_sub]
  simp only [equator, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination (Real.sin t) * Real.sin_sq_add_cos_sq s

/-- The function `roundHeight t` is continuously differentiable on the plane. -/
theorem contDiff_roundHeight (t : ℝ) : ContDiff ℝ 1 (roundHeight t) := by
  have h0 : ContDiff ℝ 1 fun p : E2 => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 fun p : E2 => p 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ 1 roundDenom := (contDiff_const.add (h0.pow 2)).add (h1.pow 2)
  exact ((contDiff_const.mul h0).add ((((h0.pow 2).add (h1.pow 2)).sub contDiff_const).mul
    contDiff_const)).div hN fun p ↦ (roundDenom_pos p).ne'

/-- The derivative of the height. -/
theorem fderiv_roundHeight_apply (t : ℝ) (p v : E2) :
    fderiv ℝ (roundHeight t) p v =
      ((2 * Real.cos t * (1 + p 1 ^ 2 - p 0 ^ 2) + 4 * Real.sin t * p 0) * v 0 +
        (4 * Real.sin t * p 1 - 4 * Real.cos t * p 0 * p 1) * v 1) / roundDenom p ^ 2 := by
  have h0 : HasFDerivAt (fun q : E2 => q 0) (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : E2 => q 1) (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have hn := (h0.const_mul (2 * Real.cos t)).add
    ((((h0.pow 2).add (h1.pow 2)).sub_const 1).mul_const (Real.sin t))
  have hN : HasFDerivAt roundDenom _ p := ((h0.pow 2).const_add 1).add (h1.pow 2)
  have hNi := (hasDerivAt_inv (roundDenom_pos p).ne').comp_hasFDerivAt p hN
  have h := hn.mul hNi
  have h' := h.congr_of_eventuallyEq (f₁ := roundHeight t)
    (Filter.Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  rw [h'.fderiv]
  have hNp := (roundDenom_pos p).ne'
  have e0 : (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) v = v 0 := rfl
  have e1 : (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) v = v 1 := rfl
  simp only [add_apply, smul_apply, e0, e1, smul_eq_mul, Pi.add_apply, Function.comp_apply,
    nsmul_eq_mul]
  field_simp
  simp only [roundDenom]
  ring

/-- The derivative of the height `u` is bounded by `√(1 - u²)` times the norm of the round
metric, by the Cauchy–Schwarz inequality. -/
theorem sq_fderiv_roundHeight_le (t : ℝ) (p v : E2) :
    fderiv ℝ (roundHeight t) p v ^ 2 ≤ (1 - roundHeight t p ^ 2) * roundForm p v v := by
  rw [fderiv_roundHeight_apply, roundForm_apply, roundHeight]
  have hN := roundDenom_pos p
  set A : ℝ := 2 * Real.cos t * (1 + p 1 ^ 2 - p 0 ^ 2) + 4 * Real.sin t * p 0 with hA
  set B : ℝ := 4 * Real.sin t * p 1 - 4 * Real.cos t * p 0 * p 1 with hB
  set n : ℝ := 2 * Real.cos t * p 0 + (p 0 ^ 2 + p 1 ^ 2 - 1) * Real.sin t with hn
  have e : (1 - (n / roundDenom p) ^ 2) * ((2 / roundDenom p) ^ 2 * (v 0 * v 0 + v 1 * v 1)) =
      4 * (roundDenom p ^ 2 - n ^ 2) * (v 0 ^ 2 + v 1 ^ 2) / (roundDenom p ^ 2) ^ 2 := by
    field_simp
    ring
  have hid : A ^ 2 + B ^ 2 = 4 * (roundDenom p ^ 2 - n ^ 2) := by
    rw [hA, hB, hn, roundDenom]
    linear_combination (4 * (1 + p 0 ^ 2 + p 1 ^ 2) ^ 2) * Real.cos_sq_add_sin_sq t
  rw [e, div_pow, ← hid]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg (A * v 1 - B * v 0)]

/-- The clamped arcsine of the height is continuously differentiable. -/
theorem contDiff_clampArcsin_roundHeight (t : ℝ) :
    ContDiff ℝ 1 fun p : E2 ↦ clampArcsin (roundHeight t p) :=
  contDiff_clampArcsin.comp (contDiff_roundHeight t)

/-- The derivative of the clamped arcsine of the height is bounded by the norm of the round
metric. -/
theorem abs_fderiv_clampArcsin_roundHeight_le (t : ℝ) (p v : E2) :
    |fderiv ℝ (fun q : E2 ↦ clampArcsin (roundHeight t q)) p v| ≤ √(roundForm p v v) := by
  have hu : HasFDerivAt (roundHeight t) (fderiv ℝ (roundHeight t) p) p :=
    ((contDiff_roundHeight t).differentiable one_ne_zero p).hasFDerivAt
  have h := (hasDerivAt_clampArcsin (roundHeight t p)).comp_hasFDerivAt p hu
  have e : (fun q : E2 ↦ clampArcsin (roundHeight t q)) = clampArcsin ∘ roundHeight t := rfl
  rw [e, h.fderiv, smul_apply, smul_eq_mul]
  apply Real.abs_le_sqrt
  have h1 := sq_fderiv_roundHeight_le t p v
  have h2 := clampDeriv_sq_mul_le (roundHeight t p)
  have h3 : 0 ≤ roundForm p v v := by
    rw [roundForm_self]
    positivity
  have h4 : 0 ≤ clampDeriv (roundHeight t p) ^ 2 := sq_nonneg _
  calc (clampDeriv (roundHeight t p) * fderiv ℝ (roundHeight t) p v) ^ 2
      = clampDeriv (roundHeight t p) ^ 2 * fderiv ℝ (roundHeight t) p v ^ 2 := mul_pow _ _ _
    _ ≤ clampDeriv (roundHeight t p) ^ 2 * ((1 - roundHeight t p ^ 2) * roundForm p v v) :=
        mul_le_mul_of_nonneg_left h1 h4
    _ = clampDeriv (roundHeight t p) ^ 2 * (1 - roundHeight t p ^ 2) * roundForm p v v := by ring
    _ ≤ 1 * roundForm p v v := mul_le_mul_of_nonneg_right h2 h3
    _ = roundForm p v v := one_mul _

/-! ### Distances along the equator -/

/-- For the round metric, two points of the equator whose parameters differ by at most `2π/3` are
at distance the difference of their parameters: the clamped arcsine of the height above the plane
orthogonal to the equator at their midpoint increases at unit rate between them. -/
theorem riemannianEDist_roundMetric_equator {s s' : ℝ} (hs : s ∈ Ioo (-π) π)
    (hs' : s' ∈ Ioo (-π) π) (h : |s - s'| ≤ 2 * π / 3) :
    (letI : RiemannianBundle (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) :=
        ⟨roundMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E2) (equator s) (equator s')) = ENNReal.ofReal |s - s'| := by
  let _ : RiemannianBundle (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) :=
    ⟨roundMetric.toRiemannianMetric⟩
  refine le_antisymm ?_ ?_
  · rcases le_total s s' with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      exact riemannianEDist_roundMetric_equator_le hs.1 hle hs'.2
    · rw [abs_of_nonneg (sub_nonneg.2 hle), Manifold.riemannianEDist_comm]
      exact riemannianEDist_roundMetric_equator_le hs'.1 hle hs.2
  · rw [riemannianEDist_eq_sqrt roundMetric]
    have hc := ofReal_abs_sub_le_riemannianEDist roundForm
      (contDiff_clampArcsin_roundHeight ((s + s') / 2))
      (abs_fderiv_clampArcsin_roundHeight_le ((s + s') / 2)) (equator s) (equator s')
    have h1 : |s - (s + s') / 2| ≤ π / 3 := by
      rw [show s - (s + s') / 2 = (s - s') / 2 by ring, abs_div, abs_two]
      linarith
    have h2 : |s' - (s + s') / 2| ≤ π / 3 := by
      rw [show s' - (s + s') / 2 = -((s - s') / 2) by ring, abs_neg, abs_div, abs_two]
      linarith
    rw [roundHeight_equator _ (one_add_cos_pos hs.1 hs.2).ne',
      roundHeight_equator _ (one_add_cos_pos hs'.1 hs'.2).ne', clampArcsin_sin h1,
      clampArcsin_sin h2, show s - (s + s') / 2 - (s' - (s + s') / 2) = s - s' by ring] at hc
    exact hc

/-- The equator, for the parameters between `-π` and `π`, is the axis `y = 0` of the plane. -/
theorem image_equator : equator '' Ioo (-π) π = {p : E2 | p 1 = 0} := by
  ext p
  constructor
  · rintro ⟨s, -, rfl⟩
    rfl
  · intro hp
    have hp1 : p 1 = 0 := hp
    refine ⟨2 * Real.arctan (p 0), ⟨?_, ?_⟩, ?_⟩
    · have := Real.neg_pi_div_two_lt_arctan (p 0)
      linarith
    · have := Real.arctan_lt_pi_div_two (p 0)
      linarith
    · have hc : Real.cos (Real.arctan (p 0)) ≠ 0 := (Real.cos_arctan_pos (p 0)).ne'
      have ht : Real.sin (Real.arctan (p 0)) / Real.cos (Real.arctan (p 0)) = p 0 := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have e : Real.sin (2 * Real.arctan (p 0)) / (1 + Real.cos (2 * Real.arctan (p 0))) =
          p 0 := by
        rw [Real.sin_two_mul, Real.cos_two_mul]
        refine Eq.trans ?_ ht
        field_simp
        ring
      ext i
      fin_cases i
      · exact e
      · exact hp1.symm

/-- For the round metric, no curve traces the axis `y = 0` of the plane in such a way that the
distance of any two of its points is the difference of their parameters: the points of the
equator with parameters `-2π/3` and `2π/3` are at distance at most `π`, and each is at distance
`2π/3` from the point with parameter `0`. -/
theorem exists_riemannianEDist_roundMetric_ne {γ : ℝ → E2} {J : Set ℝ}
    (hγ : γ '' J = {p : E2 | p 1 = 0}) :
    letI : RiemannianBundle (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) :=
      ⟨roundMetric.toRiemannianMetric⟩
    ∃ s ∈ J, ∃ s' ∈ J,
      Manifold.riemannianEDist 𝓘(ℝ, E2) (γ s) (γ s') ≠ ENNReal.ofReal |s - s'| := by
  let _ : RiemannianBundle (fun x : E2 => TangentSpace 𝓘(ℝ, E2) x) :=
    ⟨roundMetric.toRiemannianMetric⟩
  by_contra hcon
  push Not at hcon
  have hp := Real.pi_pos
  have hmem : ∀ s : ℝ, ∃ q ∈ J, γ q = equator s := fun s ↦ by
    have : equator s ∈ γ '' J := by
      rw [hγ]
      rfl
    exact this
  obtain ⟨a, ha, hae⟩ := hmem (-(2 * π / 3))
  obtain ⟨b, hb, hbe⟩ := hmem 0
  obtain ⟨c, hc, hce⟩ := hmem (2 * π / 3)
  have m1 : -(2 * π / 3) ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  have m2 : (0 : ℝ) ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  have m3 : 2 * π / 3 ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  have hab : |a - b| = 2 * π / 3 := by
    have h1 := hcon a ha b hb
    rw [hae, hbe, riemannianEDist_roundMetric_equator m1 m2 (by
      rw [sub_zero, abs_neg, abs_of_pos (by positivity)]), sub_zero, abs_neg,
      abs_of_pos (by positivity)] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (abs_nonneg _)).1 h1).symm
  have hbc : |b - c| = 2 * π / 3 := by
    have h1 := hcon b hb c hc
    rw [hbe, hce, riemannianEDist_roundMetric_equator m2 m3 (by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]), zero_sub, abs_neg,
      abs_of_pos (by positivity)] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (abs_nonneg _)).1 h1).symm
  have hac : |a - c| ≤ π := by
    have h1 := hcon a ha c hc
    have h2 := riemannianEDist_roundMetric_le_pi
      (Real.sin (2 * π / 3) / (1 + Real.cos (2 * π / 3)))
    have e1 : γ c = !₂[Real.sin (2 * π / 3) / (1 + Real.cos (2 * π / 3)), 0] := hce
    have e2 : γ a = !₂[-(Real.sin (2 * π / 3) / (1 + Real.cos (2 * π / 3))), 0] := by
      rw [hae, equator_neg]
      ext i
      fin_cases i <;> simp [equator]
    rw [← e1, ← e2, Manifold.riemannianEDist_comm, h1] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hp.le).1 h2
  have hac' : a = c := by
    rcases abs_cases (a - b) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases (b - c) with ⟨h2, -⟩ | ⟨h2, -⟩
    · have := (abs_le.1 hac).2
      linarith
    · linarith
    · linarith
    · have := (abs_le.1 hac).1
      linarith
  have hne : equator (-(2 * π / 3)) = equator (2 * π / 3) := by rw [← hae, ← hce, hac']
  have h0 := congrArg (fun z : E2 ↦ z 0) hne
  simp only [equator, Real.sin_neg, Real.cos_neg, neg_div] at h0
  have h1 : 0 < Real.sin (2 * π / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h2 : 0 < 1 + Real.cos (2 * π / 3) := one_add_cos_pos m3.1 m3.2
  have h3 : 0 < Real.sin (2 * π / 3) / (1 + Real.cos (2 * π / 3)) := div_pos h1 h2
  change -(Real.sin (2 * π / 3) / (1 + Real.cos (2 * π / 3))) =
    Real.sin (2 * π / 3) / (1 + Real.cos (2 * π / 3)) at h0
  linarith

end Riemannian
