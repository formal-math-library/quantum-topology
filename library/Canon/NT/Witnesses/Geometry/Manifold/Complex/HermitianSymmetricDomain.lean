import Canon.Geometry.Manifold.Complex.HermitianSymmetricDomain
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open Set MeasureTheory Metric Filter Topology intervalIntegral Real
open scoped ComplexConjugate

namespace NT.Witnesses.Geometry.Manifold.Complex.HermitianSymmetricDomain

/-- The Bergman kernel of the unit disc, `K(z, ζ) = π⁻¹ (1 - z ζ̄)⁻²`. -/
noncomputable def diskKernel (z ζ : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ((1 - z * conj ζ) ^ 2)⁻¹

theorem le_norm_one_sub_mul_conj {z ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    1 - ‖z‖ ≤ ‖1 - z * conj ζ‖ := by
  have h : ‖z * conj ζ‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hζ
  have := norm_sub_norm_le (1 : ℂ) (z * conj ζ)
  rw [norm_one] at this
  linarith

theorem one_sub_mul_conj_ne_zero {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    1 - z * conj ζ ≠ 0 := fun h ↦ by
  have := le_norm_one_sub_mul_conj (z := z) hζ
  rw [h, norm_zero] at this
  linarith

theorem norm_diskKernel_le {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    ‖diskKernel z ζ‖ ≤ π⁻¹ * ((1 - ‖z‖) ^ 2)⁻¹ := by
  have h := le_norm_one_sub_mul_conj (z := z) hζ
  have h0 : 0 < 1 - ‖z‖ := by linarith
  rw [diskKernel, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_real,
    norm_of_nonneg pi_pos.le]
  gcongr

theorem diskKernel_comm_conj (z ζ : ℂ) : diskKernel z ζ = conj (diskKernel ζ z) := by
  simp only [diskKernel, map_mul, map_inv₀, map_pow, map_sub, map_one, Complex.conj_conj,
    Complex.conj_ofReal]
  ring

theorem norm_diskKernel_le' {z ζ : ℂ} (hz : ‖z‖ ≤ 1) (hζ : ‖ζ‖ < 1) :
    ‖diskKernel z ζ‖ ≤ π⁻¹ * ((1 - ‖ζ‖) ^ 2)⁻¹ := by
  rw [diskKernel_comm_conj, Complex.norm_conj]
  exact norm_diskKernel_le hζ hz

theorem differentiableOn_diskKernel_left {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ diskKernel z ζ) (ball 0 1) := by
  refine ((((differentiableOn_id.mul_const _).const_sub 1).pow 2).inv fun z hz ↦ ?_).const_mul _
  exact pow_ne_zero 2 (one_sub_mul_conj_ne_zero (mem_ball_zero_iff.1 hz) hζ.le)

theorem continuousOn_diskKernel_right {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousOn (fun ζ ↦ diskKernel z ζ) (closedBall 0 1) := by
  refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun ζ hζ ↦ ?_)
  exact pow_ne_zero 2 (one_sub_mul_conj_ne_zero hz (mem_closedBall_zero_iff.1 hζ))

/-- Each circle `|ζ| = ρ < 1` contributes `2 (w f)'(z ρ²)` to the reproducing integral. -/
theorem integral_circle_diskKernel {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : ‖z‖ < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0)..2 * π, diskKernel z (circleMap 0 ρ θ) * f (circleMap 0 ρ θ) =
      2 * (f (z * (ρ : ℂ) ^ 2) + z * (ρ : ℂ) ^ 2 * deriv f (z * (ρ : ℂ) ^ 2)) := by
  rcases hρ0.eq_or_lt with rfl | hρ
  · simp [circleMap_zero_radius, diskKernel]
    field_simp
  set a := z * (ρ : ℂ) ^ 2 with ha_def
  have ha : a ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, ha_def, norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg hρ0]
    have : ‖z‖ * ρ < 1 := by nlinarith [norm_nonneg z]
    nlinarith
  have hU : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hg : DifferentiableOn ℂ (fun w ↦ w * f w) (ball 0 1) := differentiableOn_id.mul hf
  have hC := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    isOpen_ball hU hg ha
  have hfa : DifferentiableAt ℂ f a :=
    hf.differentiableAt (isOpen_ball.mem_nhds (hU (ball_subset_closedBall ha)))
  have hd : deriv (fun w ↦ w * f w) a = f a + a * deriv f a := by
    have h : HasDerivAt (fun w ↦ w * f w) (1 * f a + a * deriv f a) a :=
      (hasDerivAt_id' a).mul hfa.hasDerivAt
    rw [h.deriv, one_mul]
  rw [hd] at hC
  have hint : ∫ θ in (0)..2 * π, diskKernel z (circleMap 0 ρ θ) * f (circleMap 0 ρ θ) =
      ((π : ℂ) * Complex.I)⁻¹ * ∮ w in C(0, ρ), ((w - a) ^ 2)⁻¹ • (w * f w) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [deriv_circleMap, smul_eq_mul]
    set w := circleMap 0 ρ θ
    have hw : ‖w‖ = ρ := by simp [w, abs_of_pos hρ]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ hρ)
    have hwa : w - a ≠ 0 := sub_ne_zero.2 fun h ↦ by
      rw [mem_ball_zero_iff, ← h, hw] at ha
      exact lt_irrefl _ ha
    have hcw : conj w = (ρ : ℂ) ^ 2 / w := by
      rw [eq_div_iff hw0, Complex.conj_mul', hw]
    have h1 : 1 - z * conj w = (w - a) / w := by
      rw [hcw, ha_def]
      field_simp
    rw [diskKernel, h1]
    field_simp
  have hpi : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [pi_ne_zero, Complex.I_ne_zero]
  have hC' : ∮ w in C(0, ρ), ((w - a) ^ 2)⁻¹ • (w * f w) =
      2 * π * Complex.I * (f a + a * deriv f a) := by
    rw [← hC, smul_eq_mul, mul_inv_cancel_left₀ hpi]
  rw [hint, hC']
  field_simp

/-- Polar coordinates on a disc: `∫_{|ζ|<r} G = ∫₀^r ρ ∫₀^{2π} G(ρ e^{iθ}) dθ dρ`. -/
theorem setIntegral_ball_eq {G : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hG : ContinuousOn G (closedBall 0 r)) :
    ∫ ζ in ball 0 r, G ζ = ∫ ρ in (0)..r, (ρ : ℂ) * ∫ θ in (0)..2 * π, G (circleMap 0 ρ θ) := by
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    intro p
    simp [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← MeasureTheory.integral_indicator measurableSet_ball,
    ← Complex.integral_comp_polarCoord_symm]
  simp_rw [hsymm]
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • (ball 0 r).indicator G (circleMap 0 p.1 p.2) =
        (Iio r ×ˢ univ).indicator (fun p : ℝ × ℝ ↦ p.1 • G (circleMap 0 p.1 p.2)) p := by
    rintro ⟨a, b⟩ hp
    rw [polarCoord_target] at hp
    have ha : 0 < a := hp.1
    by_cases h : a < r
    · rw [indicator_of_mem (by simp [abs_of_pos ha, h]), indicator_of_mem (by simp [h])]
    · rw [indicator_of_notMem (by simp [abs_of_pos ha, h]), indicator_of_notMem (by simp [h]),
        smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
  have hset : polarCoord.target ∩ (Iio r ×ˢ univ) = Ioo 0 r ×ˢ Ioo (-π) π := by
    ext ⟨a, b⟩
    simp only [polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_Iio,
      mem_univ, and_true]
    tauto
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • G (circleMap 0 p.1 p.2))
      (Icc 0 r ×ˢ Icc (-π) π) := by
    refine continuous_fst.continuousOn.smul (hG.comp (by unfold circleMap; fun_prop) ?_)
    rintro ⟨a, b⟩ ⟨ha, -⟩
    simp [abs_of_nonneg ha.1, ha.2]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • G (circleMap 0 p.1 p.2))
      (Ioo 0 r ×ˢ Ioo (-π) π) (volume.prod volume) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [hset, Measure.volume_eq_prod, setIntegral_prod _ hint, intervalIntegral.integral_of_le hr,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
  simp only
  rw [MeasureTheory.integral_smul, Complex.real_smul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  have := ((periodic_circleMap 0 ρ).comp G).intervalIntegral_add_eq (-π) 0
  simp only [Function.comp_def] at this
  rw [show -π + 2 * π = π by ring, zero_add] at this
  rw [this]

/-- Over `|ζ| < r < 1` the reproducing integral is `r² f(z r²)`. -/
theorem setIntegral_ball_diskKernel_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ζ in ball 0 r, diskKernel z ζ * f ζ = (r : ℂ) ^ 2 * f (z * (r : ℂ) ^ 2) := by
  have hG : ContinuousOn (fun ζ ↦ diskKernel z ζ * f ζ) (closedBall 0 r) :=
    ((continuousOn_diskKernel_right hz).mono (closedBall_subset_closedBall hr1.le)).mul
      (hf.continuousOn.mono (closedBall_subset_ball hr1))
  have hmaps : MapsTo (fun ρ : ℝ ↦ z * (ρ : ℂ) ^ 2) (uIcc 0 r) (ball 0 1) := by
    intro ρ hρ
    rw [uIcc_of_le hr0] at hρ
    have h1 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_real, norm_of_nonneg hρ.1]
    nlinarith [norm_nonneg z, sq_nonneg ρ]
  have hF : ∀ ρ ∈ uIcc 0 r, HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) ^ 2 * f (z * (ρ : ℂ) ^ 2))
      ((ρ : ℂ) * (2 * (f (z * (ρ : ℂ) ^ 2) + z * (ρ : ℂ) ^ 2 * deriv f (z * (ρ : ℂ) ^ 2))))
      ρ := by
    intro ρ hρ
    have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds (hmaps hρ))).hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * f (z * w ^ 2))
        ((ρ : ℂ) * (2 * (f (z * (ρ : ℂ) ^ 2) + z * (ρ : ℂ) ^ 2 * deriv f (z * (ρ : ℂ) ^ 2))))
        (ρ : ℂ) := by
      have := (hasDerivAt_pow 2 (ρ : ℂ)).mul
        (hfd.comp (ρ : ℂ) ((hasDerivAt_pow 2 (ρ : ℂ)).const_mul z))
      exact this.congr_deriv (by simp only [Function.comp_apply]; push_cast; ring)
    exact h1.comp_ofReal
  have hcd : ContinuousOn (deriv f) (ball 0 1) :=
    (hf.analyticOnNhd isOpen_ball).deriv.continuousOn
  have hint : IntervalIntegrable (fun ρ : ℝ ↦
      (ρ : ℂ) * (2 * (f (z * (ρ : ℂ) ^ 2) + z * (ρ : ℂ) ^ 2 * deriv f (z * (ρ : ℂ) ^ 2))))
      volume 0 r := by
    have hc : ContinuousOn (fun ρ : ℝ ↦ z * (ρ : ℂ) ^ 2) (uIcc 0 r) := by fun_prop
    refine ContinuousOn.intervalIntegrable ?_
    refine (Complex.continuous_ofReal.continuousOn).mul (continuousOn_const.mul
      ((hf.continuousOn.comp hc hmaps).add (hc.mul (hcd.comp hc hmaps))))
  rw [setIntegral_ball_eq hr0 hG]
  rw [intervalIntegral.integral_congr (g := fun ρ : ℝ ↦
      (ρ : ℂ) * (2 * (f (z * (ρ : ℂ) ^ 2) + z * (ρ : ℂ) ^ 2 * deriv f (z * (ρ : ℂ) ^ 2))))
      fun ρ hρ ↦ ?_]
  · rw [integral_eq_sub_of_hasDerivAt hF hint]
    simp
  · rw [uIcc_of_le hr0] at hρ
    simp only
    rw [integral_circle_diskKernel hf hz hρ.1 (hρ.2.trans_lt hr1)]

/-- The reproducing property of `diskKernel` on the square-integrable holomorphic functions on
the unit disc, obtained from `setIntegral_ball_diskKernel_mul` by letting `r → 1`. -/
theorem diskKernel_reproducing {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf2 : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = ∫ ζ in ball 0 1, diskKernel z ζ * f ζ := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2) with hr_def
  have hr0 : ∀ n, 0 ≤ r n := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simp only [hr_def]
    linarith
  have hr1 : ∀ n, r n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hr_def]
    linarith
  have hmono : Monotone fun n ↦ ball (0 : ℂ) (r n) := fun m n h ↦ ball_subset_ball (by
    simp only [hr_def]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
      gcongr
    linarith)
  have hU : ⋃ n, ball (0 : ℂ) (r n) = ball 0 1 := by
    refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr1 n).le) fun ζ hζ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hζ))
    refine mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 ?_⟩
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      linarith
    simp only [hr_def]
    linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (fun ζ ↦ diskKernel z ζ * f ζ) (ball 0 1) := by
    refine (hf2.integrable one_le_two).bdd_mul (c := π⁻¹ * ((1 - ‖z‖) ^ 2)⁻¹) ?_ ?_
    · exact ((continuousOn_diskKernel_right hz').mono ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball
    · exact ae_restrict_of_forall_mem measurableSet_ball fun ζ hζ ↦
        norm_diskKernel_le hz' (mem_ball_zero_iff.1 hζ).le
  have h1 := tendsto_setIntegral_of_monotone (fun n ↦ measurableSet_ball) hmono
    (by rwa [hU] : IntegrableOn (fun ζ ↦ diskKernel z ζ * f ζ) (⋃ n, ball (0 : ℂ) (r n)))
  rw [hU] at h1
  have hfun : (fun n ↦ ∫ ζ in ball 0 (r n), diskKernel z ζ * f ζ) =
      fun n ↦ (r n : ℂ) ^ 2 * f (z * (r n : ℂ) ^ 2) :=
    funext fun n ↦ setIntegral_ball_diskKernel_mul hf hz' (hr0 n) (hr1 n)
  have hr : Tendsto (fun n ↦ (r n : ℂ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h2 : Tendsto r atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      rwa [sub_zero] at this
    have := (Complex.continuous_ofReal.tendsto 1).comp h2
    rwa [Complex.ofReal_one] at this
  have hfz : ContinuousAt f z := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  have h2 : Tendsto (fun n ↦ (r n : ℂ) ^ 2 * f (z * (r n : ℂ) ^ 2)) atTop (𝓝 (f z)) := by
    have := (hr.pow 2).mul (hfz.tendsto.comp (by simpa using tendsto_const_nhds.mul (hr.pow 2)))
    simpa using this
  rw [hfun] at h1
  exact tendsto_nhds_unique h2 h1

/-- The Bergman kernel of the unit disc `𝔻 ⊆ ℂ` for Lebesgue measure:
`K(z, ζ) = 1 / (π (1 - z ζ̄)²)`, the standard example of the Bergman kernel of a bounded
symmetric domain (the image of `ℍ₁` under the Cayley transform). -/
theorem isBergmanKernel_diskKernel :
    IsBergmanKernel (volume : Measure ℂ) (ball 0 1) diskKernel where
  differentiableOn_left ζ hζ := differentiableOn_diskKernel_left (mem_ball_zero_iff.1 hζ)
  memLp_left ζ hζ := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine MemLp.of_bound ((differentiableOn_diskKernel_left (mem_ball_zero_iff.1 hζ)
      ).continuousOn.aestronglyMeasurable measurableSet_ball) _
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
        norm_diskKernel_le' (mem_ball_zero_iff.1 hz).le (mem_ball_zero_iff.1 hζ))
  eq_conj z _ ζ _ := diskKernel_comm_conj z ζ
  reproducing _ hf hf2 _ hz := diskKernel_reproducing hf hf2 hz

end NT.Witnesses.Geometry.Manifold.Complex.HermitianSymmetricDomain
