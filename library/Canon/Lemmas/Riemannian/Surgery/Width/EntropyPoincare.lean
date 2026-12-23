/-
The Poincaré inequality of the round sphere against densities of finite entropy.
-/
import Canon.Lemmas.Analysis.EntropyPoincare
import Canon.Lemmas.Riemannian.Surgery.Width.SphereChart
import Mathlib.RingTheory.Complex
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Oscillation of functions on the round sphere against densities of finite entropy

The sphere is the plane with the density `4 / (1 + |z|²)²`; a function on it is a pair of functions
`f`, `g` with `g z = f z⁻¹`.  The two discs of radius `2` of the two charts cover the sphere and
meet in an annulus, so the inequality of the disc gives the one of the sphere.

## Main results

* `Width.exists_oscillation_le`: there are a constant `C` and, for each `f`, a value `a` with
  `∫ ρ ψ |f - a| ≤ C (D P (P + Q + 1))^(1/2)`, `D` the Dirichlet integral of `f`, `P` a bound for
  the mass and `Q` one for the entropy of `ψ ≥ 0`.
* `Width.exists_oscillation_of_tendsto`: such bounds pass to limits almost everywhere.
* `Width.integral_roundDensity`: the area of the sphere is `4 π`.
-/

open MeasureTheory Set Metric Filter
open scoped Real ENNReal Topology

noncomputable section

namespace Riemannian.Width

/-- The disc of radius `2` of either chart. -/
private abbrev disc : Set ℂ := ball 0 2

/-- The complement of the disc of radius `1 / 2`. -/
private abbrev outer : Set ℂ := (closedBall 0 (1 / 2))ᶜ

private theorem le_density {z : ℂ} (hz : z ∈ disc) : 4 / 25 ≤ roundDensity z := by
  rw [mem_ball_zero_iff] at hz
  rw [roundDensity, Complex.normSq_eq_norm_sq]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  nlinarith [norm_nonneg z, mul_self_le_mul_self (norm_nonneg z) hz.le]

private theorem density_le (z : ℂ) : roundDensity z ≤ 4 :=
  div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (Complex.normSq_nonneg z)))

private theorem abs_det_inv (z : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ).det| =
      (‖z‖ ^ 2)⁻¹ ^ 2 := by
  rw [ContinuousLinearMap.det, show
    (((ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
      ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (-(z ^ 2)⁻¹) from LinearMap.ext fun v => mul_comm v _,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]
  simp [Complex.normSq_eq_norm_sq]

private theorem mem_outer {z : ℂ} : z ∈ outer ↔ 1 / 2 < ‖z‖ := by
  simp [not_le]

private theorem image_inv_diff : (fun z : ℂ => z⁻¹) '' (disc \ {0}) = outer := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    rw [mem_ball_zero_iff] at hw
    rw [mem_outer, norm_inv, one_div]
    exact inv_strictAnti₀ (norm_pos_iff.2 hw0) hw
  · intro hz
    rw [mem_outer] at hz
    have h0 : z ≠ 0 := fun h => by norm_num [h] at hz
    refine ⟨z⁻¹, ⟨?_, by simpa using h0⟩, inv_inv z⟩
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ two_pos (by simpa using hz)

private theorem diff_ae_eq : (disc \ {0} : Set ℂ) =ᵐ[volume] disc :=
  sdiff_null_ae_eq_self (measure_singleton 0)

private theorem measurableSet_outer : MeasurableSet outer :=
  measurableSet_closedBall.compl

private theorem volume_real_disc : volume.real disc = 4 * π := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal zero_le_two, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- An integral over the outer disc, read in the chart at infinity. -/
private theorem setLIntegral_outer (h : ℂ → ℝ) :
    ∫⁻ z in outer, ENNReal.ofReal (roundDensity z * h z) =
      ∫⁻ z in disc, ENNReal.ofReal (roundDensity z * h z⁻¹) := by
  rw [← image_inv_diff, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_ball.diff (measurableSet_singleton 0))
    (fun z hz => (hasFDerivAt_inv_real hz.2).hasFDerivWithinAt) inv_injective.injOn,
    ← setLIntegral_congr diff_ae_eq]
  refine setLIntegral_congr_fun (measurableSet_ball.diff (measurableSet_singleton 0))
    fun z hz => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc, abs_det_inv_mul_roundDensity hz.2]

/-- Conformal invariance of the Dirichlet integral. -/
private theorem lintegral_fderiv_sq_le {f g : ℂ → ℝ} (hf : Differentiable ℝ f)
    (hfg : ∀ z, z ≠ 0 → g z = f z⁻¹) :
    ∫⁻ z in disc, ‖fderiv ℝ g z‖ₑ ^ 2 ≤ ∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ 2 := by
  have hm : MeasurableSet (disc \ {0}) := measurableSet_ball.diff (measurableSet_singleton 0)
  rw [setLIntegral_congr diff_ae_eq.symm]
  refine le_trans ?_ ((lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun z hz => (hasFDerivAt_inv_real hz.2).hasFDerivWithinAt) inv_injective.injOn
    fun z => ‖fderiv ℝ f z‖ₑ ^ 2).symm.le.trans (setLIntegral_le_lintegral _ _))
  refine setLIntegral_mono' hm fun z hz => ?_
  rw [abs_det_inv, ENNReal.ofReal_pow (by positivity), ← ofReal_norm, ← ofReal_norm,
    ← mul_pow, ← ENNReal.ofReal_mul (by positivity), mul_comm (‖z‖ ^ 2)⁻¹]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (norm_fderiv_comp_inv_le hf hfg hz.2)) 2

/-- **The inequality of the disc** about the mean. -/
private theorem disc_oscillation_le {f ψ : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hψ : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) {D P Q : ℝ} (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (hD : ∫⁻ z in disc, ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal D)
    (hP : ∫⁻ z in disc, ENNReal.ofReal (ψ z) ≤ ENNReal.ofReal P)
    (hQ : ∫⁻ z in disc, ENNReal.ofReal (ψ z * Real.log (1 + ψ z)) ≤ ENNReal.ofReal Q) :
    ∫⁻ x in disc, ENNReal.ofReal (ψ x * |f x - ⨍ y in disc, f y|) ≤
      ENNReal.ofReal (√(2176 * D * P * (Q + 1))) := by
  have hint : ∀ {h : ℂ → ℝ}, Continuous h → IntegrableOn h disc := fun hc =>
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall
  set V := volume.real disc with hV'
  have hV : V = 4 * π := volume_real_disc
  have hVpos : 0 < V := by rw [hV]; positivity
  have hmean : ∀ x, V * |f x - ⨍ y in disc, f y| ≤ ∫ y in disc, |f y - f x| := fun x => by
    refine le_of_eq_of_le ?_ abs_integral_le_integral_abs
    rw [integral_sub (hint hf.continuous) (hint continuous_const),
      setIntegral_const, setAverage_eq, smul_eq_mul, smul_eq_mul, ← hV', abs_sub_comm,
      ← abs_of_pos hVpos, ← abs_mul, abs_of_pos hVpos]
    congr 1
    field_simp
  have hI : ENNReal.ofReal V * ∫⁻ x in disc, ENNReal.ofReal (ψ x * |f x - ⨍ y in disc, f y|) ≤
      ∫⁻ x in disc, ENNReal.ofReal (ψ x) * ∫⁻ y in disc, ENNReal.ofReal |f y - f x| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => |f y - f x|)
      (hint (hf.continuous.sub continuous_const).abs)
      (.of_forall fun y => abs_nonneg _), ← ENNReal.ofReal_mul (hψ0 x),
      ← ENNReal.ofReal_mul hVpos.le, mul_left_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmean x) (hψ0 x))
  have h := EntropyPoincare.sq_lintegral_mul_oscillation_le (c := 0) (R := 2) two_pos
    hf.contDiffOn hψ hψ0
  have h' := (pow_le_pow_left' hI 2).trans (h.trans (mul_le_mul' (mul_le_mul' le_rfl hD)
    (mul_le_mul' hP (add_le_add hQ le_rfl))))
  have hpos : 0 < ENNReal.ofReal V ^ 2 := by positivity
  rw [mul_pow, ← ENNReal.ofReal_add hQ0 (by positivity), ← ENNReal.ofReal_mul hP0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h'
  have hsq : (∫⁻ x in disc, ENNReal.ofReal (ψ x * |f x - ⨍ y in disc, f y|)) ^ 2 ≤
      ENNReal.ofReal (√(2176 * D * P * (Q + 1))) ^ 2 := by
    refine (ENNReal.mul_le_mul_iff_right hpos.ne'
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1 (h'.trans ?_)
    rw [← ENNReal.ofReal_pow hVpos.le, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), ← ENNReal.ofReal_mul (by positivity), hV]
    refine ENNReal.ofReal_le_ofReal ?_
    have h68 : 512 * π * D * (P * (Q + 68 * π)) ≤ 512 * π * D * (P * (68 * π * (Q + 1))) := by
      gcongr
      nlinarith [Real.two_le_pi]
    linarith
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-- **The oscillation of a function of the sphere against a density of finite entropy.** -/
theorem exists_oscillation_le : ∃ C : ℝ, 0 < C ∧ ∀ {f g : ℂ → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
    (∀ z, z ≠ 0 → g z = f z⁻¹) → ∀ {D : ℝ}, 0 ≤ D →
    ∫⁻ z, ‖fderiv ℝ f z‖ₑ ^ 2 ≤ ENNReal.ofReal D → ∃ a : ℝ, ∀ {ψ : ℂ → ℝ}, Measurable ψ →
      (∀ z, 0 ≤ ψ z) → ∀ {P Q : ℝ}, 0 ≤ P → 0 ≤ Q →
      ∫⁻ z, ENNReal.ofReal (roundDensity z * ψ z) ≤ ENNReal.ofReal P →
      ∫⁻ z, ENNReal.ofReal (roundDensity z * (ψ z * Real.log (1 + ψ z))) ≤ ENNReal.ofReal Q →
      ∫⁻ z, ENNReal.ofReal (roundDensity z * (ψ z * |f z - a|)) ≤
        ENNReal.ofReal (C * √(D * P * (P + Q + 1))) := by
  set A := ∫ z : ℂ, roundDensity z
  set W := ∫ z : ℂ in disc ∩ outer, roundDensity z with hW'
  have hρ0 : ∀ z, 0 ≤ roundDensity z := fun z => (roundDensity_pos z).le
  have hA0 : 0 ≤ A := integral_nonneg hρ0
  have hW : 0 < W := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hρ0)
      integrable_roundDensity.integrableOn).2 ?_
    rw [show Function.support roundDensity = univ from eq_univ_of_forall fun z =>
      (roundDensity_pos z).ne', univ_inter]
    exact (isOpen_ball.inter isClosed_closedBall.isOpen_compl).measure_pos volume
      ⟨1, mem_ball_zero_iff.2 (by simp), mem_outer.2 (by norm_num)⟩
  set c := 4 * √(2176 * 7 * 7) with hc
  set c₁ := 2 * c * √(A * (2 * A + 1)) / W with hc₁
  refine ⟨2 * c + c₁, by positivity, fun {f g} hf hg hfg {D} hD0 hD =>
    ⟨⨍ y in disc, f y, fun {ψ} hψ hψ0 {P Q} hP0 hQ0 hP hQ => ?_⟩⟩
  set a := ⨍ y in disc, f y
  set b := ⨍ y in disc, g y
  have hDf := (setLIntegral_le_lintegral disc _).trans hD
  have hDg := (lintegral_fderiv_sq_le (hf.differentiable one_ne_zero) hfg).trans hD
  -- one disc
  have hdisc : ∀ {h k : ℂ → ℝ}, ContDiff ℝ 1 h → Measurable k → (∀ z, 0 ≤ k z) →
      ∫⁻ z in disc, ‖fderiv ℝ h z‖ₑ ^ 2 ≤ ENNReal.ofReal D → ∀ {P Q : ℝ}, 0 ≤ P → 0 ≤ Q →
      ∫⁻ z in disc, ENNReal.ofReal (roundDensity z * k z) ≤ ENNReal.ofReal P →
      ∫⁻ z in disc, ENNReal.ofReal (roundDensity z * (k z * Real.log (1 + k z))) ≤
        ENNReal.ofReal Q →
      ∫⁻ z in disc, ENNReal.ofReal (roundDensity z * (k z * |h z - ⨍ y in disc, h y|)) ≤
        ENNReal.ofReal (c * √(D * P * (P + Q + 1))) := by
    intro h k hh hk k0 hDh P Q hP0 hQ0 hkP hkQ
    have hseven : ∀ {u : ℂ → ℝ} {B : ℝ}, (∀ z, 0 ≤ u z) →
        ∫⁻ z in disc, ENNReal.ofReal (roundDensity z * u z) ≤ ENNReal.ofReal B →
        ∫⁻ z in disc, ENNReal.ofReal (u z) ≤ ENNReal.ofReal (7 * B) := fun {u B} u0 hu => by
      refine (setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
        ((lintegral_const_mul' (ENNReal.ofReal 7) _ ENNReal.ofReal_ne_top).trans_le
          ((mul_le_mul' le_rfl hu).trans_eq (ENNReal.ofReal_mul (by norm_num)).symm))
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [le_density hz, u0 z])
    calc ∫⁻ z in disc, ENNReal.ofReal (roundDensity z * (k z * |h z - ⨍ y in disc, h y|))
        ≤ ∫⁻ z in disc, ENNReal.ofReal 4 * ENNReal.ofReal (k z * |h z - ⨍ y in disc, h y|) :=
          lintegral_mono fun z => by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (density_le z) (mul_nonneg (k0 z) (abs_nonneg _)))
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (√(2176 * D * (7 * P) * (7 * Q + 1))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (disc_oscillation_le hh hk k0 hD0 (by positivity) (by positivity)
            hDh (hseven k0 hkP) (hseven (fun z => mul_nonneg (k0 z)
              (Real.log_nonneg (by linarith [k0 z]))) hkQ))
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num), hc, mul_assoc 4, ← Real.sqrt_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (by norm_num))
          have : (0 : ℝ) ≤ 2176 * D * (7 * P) := by positivity
          nlinarith
  have hout : ∀ {k : ℂ → ℝ} (t : ℝ), ∫⁻ z in outer, ENNReal.ofReal
      (roundDensity z * (k z * |f z - t|)) = ∫⁻ z in disc, ENNReal.ofReal
      (roundDensity z * (k z⁻¹ * |g z - t|)) := fun {k} t => by
    rw [setLIntegral_outer (fun z => k z * |f z - t|)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with z hz
    rw [hfg z hz]
  -- the two means differ little
  have hAl : ∀ S : Set ℂ, ∫⁻ z in S, ENNReal.ofReal (roundDensity z * (1 : ℝ)) ≤
      ENNReal.ofReal A := fun S => by
    simp only [mul_one]
    exact (setLIntegral_le_lintegral S _).trans_eq
      (ofReal_integral_eq_lintegral_ofReal integrable_roundDensity (.of_forall hρ0)).symm
  have hAl' : ∀ S : Set ℂ, ∫⁻ z in S, ENNReal.ofReal
      (roundDensity z * ((1 : ℝ) * Real.log (1 + 1))) ≤ ENNReal.ofReal A := fun S =>
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 by norm_num)]) (hρ0 z))).trans
      (hAl S)
  have hab : W * |a - b| ≤ 2 * (c * √(D * A * (A + A + 1))) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [hW', ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal
      (integrable_roundDensity.integrableOn.mul_const _)
      (.of_forall fun z => mul_nonneg (hρ0 z) (abs_nonneg _)),
      two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ∫⁻ z in disc ∩ outer, ENNReal.ofReal (roundDensity z * |a - b|)
        ≤ ∫⁻ z in disc ∩ outer, (ENNReal.ofReal (roundDensity z * (1 * |f z - a|)) +
            ENNReal.ofReal (roundDensity z * (1 * |f z - b|))) := lintegral_mono fun z => by
          rw [← ENNReal.ofReal_add (by positivity [hρ0 z]) (by positivity [hρ0 z]), ← mul_add,
            one_mul, one_mul, abs_sub_comm (f z) a]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (abs_sub_le a (f z) b) (hρ0 z))
      _ ≤ _ := by
          have hm : Measurable fun z => ENNReal.ofReal (roundDensity z * (1 * |f z - a|)) :=
            (continuous_roundDensity.mul (continuous_const.mul
              (hf.continuous.sub continuous_const).abs)).measurable.ennreal_ofReal
          rw [lintegral_add_left hm]
          refine add_le_add ((lintegral_mono_set inter_subset_left).trans ?_)
            ((lintegral_mono_set inter_subset_right).trans ?_)
          · exact hdisc hf measurable_const (fun _ => zero_le_one) hDf hA0 hA0 (hAl _) (hAl' _)
          · rw [hout (k := fun _ => (1 : ℝ))]
            exact hdisc hg measurable_const (fun _ => zero_le_one) hDg hA0 hA0 (hAl _) (hAl' _)
  have hψi : Measurable fun z => ψ z⁻¹ := hψ.comp measurable_inv
  have hab' : |a - b| * P ≤ c₁ * √(D * P * (P + Q + 1)) := by
    have h1 : √D * P ≤ √(D * P * (P + Q + 1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hD0, mul_assoc, sq]
      gcongr
      linarith
    have h2 : √(D * A * (A + A + 1)) = √(A * (2 * A + 1)) * √D := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hc₁, div_mul_eq_mul_div, le_div_iff₀ hW]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * c * √(A * (2 * A + 1)))
    have h4 := mul_le_mul_of_nonneg_right (hab.trans_eq (by rw [h2])) hP0
    linarith
  calc ∫⁻ z, ENNReal.ofReal (roundDensity z * (ψ z * |f z - a|))
      ≤ (∫⁻ z in disc, ENNReal.ofReal (roundDensity z * (ψ z * |f z - a|))) +
          ∫⁻ z in outer, ENNReal.ofReal (roundDensity z * (ψ z * |f z - a|)) := by
        rw [← setLIntegral_univ]
        refine (lintegral_mono_set fun z _ => ?_).trans (lintegral_union_le _ _ _)
        by_cases hz : ‖z‖ < 2
        · exact .inl (mem_ball_zero_iff.2 hz)
        · exact .inr (mem_outer.2 (by linarith [not_lt.1 hz]))
    _ ≤ (∫⁻ z in disc, ENNReal.ofReal (roundDensity z * (ψ z * |f z - a|))) +
          ((∫⁻ z in outer, ENNReal.ofReal (roundDensity z * (ψ z * |f z - b|))) +
            ∫⁻ z in outer, ENNReal.ofReal (|a - b|) * ENNReal.ofReal (roundDensity z * ψ z)) := by
        have hm : Measurable fun z => ENNReal.ofReal (roundDensity z * (ψ z * |f z - b|)) :=
          (continuous_roundDensity.measurable.mul (hψ.mul
            (hf.continuous.sub continuous_const).abs.measurable)).ennreal_ofReal
        refine add_le_add le_rfl (le_of_le_of_eq (lintegral_mono fun z => ?_)
          (lintegral_add_left hm _))
        rw [← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity [hρ0 z, hψ0 z]) (by positivity [hρ0 z, hψ0 z]),
          mul_comm |a - b|, ← mul_assoc, ← mul_assoc, ← mul_add, abs_sub_comm a b]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (abs_sub_le (f z) b a) (mul_nonneg (hρ0 z) (hψ0 z)))
    _ ≤ ENNReal.ofReal (c * √(D * P * (P + Q + 1))) +
          (ENNReal.ofReal (c * √(D * P * (P + Q + 1))) + ENNReal.ofReal (|a - b| * P)) := by
        refine add_le_add ?_ (add_le_add ?_ ?_)
        · exact hdisc hf hψ hψ0 hDf hP0 hQ0 ((setLIntegral_le_lintegral _ _).trans hP)
            ((setLIntegral_le_lintegral _ _).trans hQ)
        · rw [hout]
          refine hdisc hg hψi (fun z => hψ0 _) hDg hP0 hQ0 ?_ ?_
          · rw [← setLIntegral_outer ψ]
            exact (setLIntegral_le_lintegral _ _).trans hP
          · rw [← setLIntegral_outer fun z => ψ z * Real.log (1 + ψ z)]
            exact (setLIntegral_le_lintegral _ _).trans hQ
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (abs_nonneg _)]
          exact mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans hP)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Bounds on the oscillation pass to limits almost everywhere.** -/
theorem exists_oscillation_of_tendsto {F : ℕ → ℂ → ℝ} {g ψ : ℂ → ℝ} (hF : ∀ n, Measurable (F n))
    (hψ : Measurable ψ) (hlim : ∀ᵐ z, Tendsto (fun n => F n z) atTop (𝓝 (g z))) {B₀ B : ℝ}
    (h : ∀ n, ∃ a : ℝ, ∫⁻ z, ENNReal.ofReal (roundDensity z * |F n z - a|) ≤ ENNReal.ofReal B₀ ∧
      ∫⁻ z, ENNReal.ofReal (roundDensity z * (ψ z * |F n z - a|)) ≤ ENNReal.ofReal B) :
    ∃ a : ℝ, ∫⁻ z, ENNReal.ofReal (roundDensity z * |g z - a|) ≤ ENNReal.ofReal B₀ ∧
      ∫⁻ z, ENNReal.ofReal (roundDensity z * (ψ z * |g z - a|)) ≤ ENNReal.ofReal B := by
  choose a h₀ h₁ using h
  by_cases hb : ∃ R, ∃ᶠ n in atTop, a n ∈ closedBall (0 : ℝ) R
  · obtain ⟨R, hR⟩ := hb
    obtain ⟨l, -, φ, hφ, hφl⟩ :=
      tendsto_subseq_of_frequently_bounded isBounded_closedBall hR
    have key : ∀ {k : ℂ → ℝ}, Measurable k → ∀ {B : ℝ},
        (∀ n, ∫⁻ z, ENNReal.ofReal (roundDensity z * (k z * |F n z - a n|)) ≤ ENNReal.ofReal B) →
        ∫⁻ z, ENNReal.ofReal (roundDensity z * (k z * |g z - l|)) ≤ ENNReal.ofReal B := by
      intro k hk B hB
      calc ∫⁻ z, ENNReal.ofReal (roundDensity z * (k z * |g z - l|))
          = ∫⁻ z, liminf (fun n => ENNReal.ofReal
              (roundDensity z * (k z * |F (φ n) z - a (φ n)|))) atTop := by
            refine lintegral_congr_ae (hlim.mono fun z hz => ?_)
            exact (((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul
              continuous_abs))).tendsto _).comp
                ((hz.comp hφ.tendsto_atTop).sub hφl)).liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal
              (roundDensity z * (k z * |F (φ n) z - a (φ n)|))) atTop :=
            lintegral_liminf_le fun n => (continuous_roundDensity.measurable.mul
              (hk.mul (continuous_abs.measurable.comp ((hF _).sub_const _)))).ennreal_ofReal
        _ ≤ _ := liminf_le_of_frequently_le' (.of_forall fun n => hB (φ n))
    refine ⟨l, ?_, key hψ h₁⟩
    have := key (k := fun _ => (1 : ℝ)) measurable_const (B := B₀) (by simpa using h₀)
    simpa using this
  · exfalso
    simp only [not_exists, not_frequently] at hb
    have hatop : Tendsto (fun n => |a n|) atTop atTop := tendsto_atTop.2 fun R =>
      (hb R).mono fun n hn => le_of_lt (by simpa [Real.dist_eq] using hn)
    have : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal B₀ :=
      calc (⊤ : ℝ≥0∞) = ∫⁻ _ : ℂ, ⊤ := by simp
        _ = ∫⁻ z, liminf (fun n => ENNReal.ofReal (roundDensity z * |F n z - a n|)) atTop := by
            refine lintegral_congr_ae (hlim.mono fun z hz => Eq.symm (Tendsto.liminf_eq ?_))
            refine ENNReal.tendsto_ofReal_atTop.comp
              (Tendsto.const_mul_atTop (roundDensity_pos z) ?_)
            refine tendsto_atTop_mono (fun n => ?_)
              (tendsto_atTop_add_right_of_le' _ (-(|g z| + 1)) hatop
                ((hz.abs.eventually (eventually_le_nhds (lt_add_one _))).mono fun n hn =>
                  neg_le_neg hn))
            linarith [abs_sub_abs_le_abs_sub (a n) (F n z), abs_sub_comm (a n) (F n z)]
        _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (roundDensity z * |F n z - a n|)) atTop :=
            lintegral_liminf_le fun n => (continuous_roundDensity.measurable.mul
              (continuous_abs.measurable.comp ((hF _).sub_const _))).ennreal_ofReal
        _ ≤ _ := liminf_le_of_frequently_le' (.of_forall h₀)
    exact absurd this (not_le.2 ENNReal.ofReal_lt_top)

/-- **The area of the round sphere.** -/
theorem integral_roundDensity : ∫ z, roundDensity z = 4 * π := by
  rw [← Conformal.integral_laplacian_roundPotential.2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  rw [Conformal.laplacian_roundPotential, roundDensity]

end Riemannian.Width
