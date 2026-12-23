/-
The clock at a trajectory of index one.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockShift
import Canon.Lemmas.SeibergWitten.VortexSurface.FixesTime
import Canon.Lemmas.SeibergWitten.VortexSurface.KernelEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine

/-!
# The clock fixes the time

Let there be a trajectory of index one near an approximate solution `(A, φ)` of the Seiberg-Witten
equations, and a function `b` that measures the time of fields near `φ`.  The velocity of the
trajectory is small in mean square, since the functional does not drop by much.  So the velocity is
not orthogonal to `b φ`, and this field fixes the time of solutions near `(A, φ)`.

## Main results

* `SeibergWitten.VortexSurface.integrable_gradient_sq`: the velocity in mean square.
* `SeibergWitten.VortexSurface.IsClock.le_abs_integral_inner`: its product with `b φ`.
* `SeibergWitten.VortexSurface.exists_fixesTime`: the field `b φ` fixes the time.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum}

/-- The length of a variation. -/
private theorem norm_extendedSection_sq {Y : Type*} (w : MonopoleFloer.Field Y) (y : Y) :
    ‖extendedSection (0, w) y‖ ^ 2 ≤ ‖w.2 y‖ ^ 2 + ∑ i, w.1 y i ^ 2 := by
  have h1 : extendedSection (0, w) y = WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w.1 y), w.2 y) :=
    congrArg (fun a => WithLp.toLp 2 (a, _)) (sub_zero _)
  have h2 : ‖imQ (w.1 y)‖ ^ 2 = ∑ i, w.1 y i ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    simp [imQ]
  rw [h1, WithLp.prod_norm_sq_eq_of_L2, add_comm, ← h2]
  have h3 : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ((norm_smul (1 / 2 : ℝ)
    (imQ (w.1 y))).trans_le (mul_le_of_le_one_left (norm_nonneg _) h3)) 2)

/-- **The velocity of a flow line** is square integrable, and its square mean is bounded by the drop
of the functional. -/
theorem integrable_gradient_sq {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    let G (t : ℝ) : D.Slice → SpinorPair :=
      extendedSection (0, gradient D.isLocalFrameOn D.field D.perturbation (z t))
    Integrable (fun p : ℝ × D.Slice => ‖G p.1 p.2‖ ^ 2) (volume.prod (frameVolume D.frame)) ∧
      pathMean D.frame G ^ 2 ≤ 4 * (D.functional x - D.functional y) := by
  intro G
  have := isFiniteMeasure_frameVolume D.isLocalFrameOn
  have hs := isSmoothField_slice hz.smooth
  have hd := isSmoothFamily_timeDeriv hz.smooth 1
  have hG (t : ℝ) : G t = fun p => -extendedSection (0, timeDeriv 1 z t) p := by
    rw [hz.flow]
    exact (congrArg extendedSection (Prod.ext neg_zero.symm (neg_neg _).symm)).trans
      (map_neg extendedSection (0, -gradient D.isLocalFrameOn D.field D.perturbation (z t)))
  have hGc : Continuous fun p : ℝ × D.Slice => ‖G p.1 p.2‖ ^ 2 := by
    have h2 := (isSmoothFamily_extendedSection_iff (w := fun t => (0, timeDeriv 1 z t))).2
      ⟨contMDiff_const, hd⟩
    simp only [hG, norm_neg]
    exact h2.continuous.norm.pow 2
  set S : ℕ → Set (ℝ × D.Slice) := fun n => Set.Icc (-(n : ℝ)) n ×ˢ Set.univ with hS
  -- the energy on intervals
  have h1 (n : ℕ) : ∫ p in S n, ‖G p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume D.frame)) ≤
      4 * (D.functional (z (-n)) - D.functional (z n)) := by
    have h4 : -(n : ℝ) ≤ n := neg_le_self n.cast_nonneg
    have h5 := SliceDatum.integral_fieldNorm_sq_le h4 ⟨hz.smooth, fun s _ => hz.flow s⟩
    rw [intervalIntegral.integral_of_le h4, ← integral_Icc_eq_integral_Ioc] at h5
    refine le_trans ?_ h5
    rw [hS, setIntegral_prod _ (hGc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ))]
    refine integral_mono_of_nonneg (.of_forall fun t => integral_nonneg fun y => sq_nonneg _)
      (continuous_fieldNorm_sq D.isLocalFrameOn hd 0).integrableOn_Icc (.of_forall fun t => ?_)
    have h6 := isSmoothField_slice hd t
    beta_reduce
    rw [fieldNorm_zero_sq, setIntegral_univ]
    refine integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _)
      (integrable_frameVolume D.isLocalFrameOn ((h6.2.continuous.norm.pow 2).add
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h6.1.continuous).pow 2)))
        (.of_forall fun y => ?_)
    beta_reduce
    rw [hG, norm_neg]
    exact norm_extendedSection_sq _ _
  have h2 {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
      (h : TendsToField D.frame l z x) :
      Tendsto (fun t => D.functional (z t)) l (𝓝 (D.functional x)) :=
    D.tendsto_functional hs hx ((tendsToField_iff D.isLocalFrameOn hs hx).1 h)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h3 := (((h2 hx hz.tendsto_atBot).comp (tendsto_neg_atTop_atBot.comp hn)).sub
    ((h2 hy hz.tendsto_atTop).comp hn)).const_mul 4
  have hc : AECover (volume.prod (frameVolume D.frame)) atTop S := by
    refine ⟨.of_forall fun p => ?_, fun n => measurableSet_Icc.prod .univ⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |p.1|
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ⟨abs_le.1 (hn.trans (Nat.cast_le.2 hm)), trivial⟩
  have hi := hc.integrable_of_integral_norm_bounded
    (4 * (D.functional x - D.functional y) + 1)
    (fun n => hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)) (by
      filter_upwards [h3.eventually_le_const (lt_add_one _)] with n h4
      simp only [norm_pow, norm_norm]
      exact (h1 n).trans h4)
  refine ⟨hi, ?_⟩
  rw [pathMean_sq]
  exact le_of_tendsto_of_tendsto' (hc.integral_tendsto_of_countably_generated hi) h3 h1

section Velocity

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The size of the velocity is gauge invariant. -/
private theorem norm_extendedSection_turnField (hu0 : ∀ y, u y ≠ 0) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y) (y : Y) :
    ‖extendedSection (0, turnField he u g x) y‖ = ‖extendedSection (0, x) y‖ := by
  change ‖(WithLp.toLp 2 (_, spinorSMul (direction he u y) (g y) (x.2 y)) : SpinorPair)‖ =
    ‖(WithLp.toLp 2 (_, x.2 y) : SpinorPair)‖
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change √(‖_‖ ^ 2 + ‖spinorSMul _ _ _‖ ^ 2) = √(‖_‖ ^ 2 + ‖_‖ ^ 2)
  rw [norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y)]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The change of the length of the spinors along a trajectory. -/
private theorem hasDerivAt_norm_sq_of_gaugeField
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
    {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hzq : ∀ t, timeDeriv 1 z t = -gradient he u q (z t)) {g : ℝ → Y → ℂ}
    (hg : ∀ t, g t ∈ gaugeGroup Y) (hw : ∀ t, IsSmoothField (w t))
    (h : ∀ t, z t = gaugeField he u (g t) (w t)) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => ‖(w s).2 y‖ ^ 2) (-(2 * ⟪(w t).2 y, (gradient he u q (w t)).2 y⟫)) t := by
  have hn := contMDiff_direction he u hu hu0
  have h1 := direction_sq_add_sq_add_sq he u (hu0 y)
  have h2 (s : ℝ) : ‖(w s).2 y‖ = ‖(z s).2 y‖ := by
    rw [h]
    exact (norm_spinorSMul h1 ((hg s).2 y) _).symm
  simp only [h2]
  have h3 : HasDerivAt (fun s => (z s).2 y) (-(gradient he u q (z t)).2 y) t := by
    have h4 := congrFun (congrArg Prod.snd (hzq t)) y
    rw [timeDeriv_one] at h4
    exact (IsSmoothFunctionFamily.differentiableAt (u := fun s => (z s).2) hz.2 y
      t).hasDerivAt.congr_deriv h4
  refine h3.norm_sq.congr_deriv ?_
  rw [inner_neg_right, h, gradient_gaugeField hq hu0 hn (hg t) (hw t), ← mul_neg]
  exact congrArg (fun a => 2 * -a) (inner_spinorSMul h1 ((hg t).2 y) _ _)

/-- **The velocity of a nearby line** in the gauge of the construction. -/
private theorem IsNearbyLine.velocity
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
    {v m w : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (h : IsNearbyLine he u v m τ ρ χ w A φ V z) (hz : IsSmoothFamily z)
    (hzq : ∀ t, timeDeriv 1 z t = -gradient he u q (z t)) :
    let G (t : ℝ) : Y → SpinorPair := extendedSection (0, gradient he u q
      (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd))
    (Continuous fun p : ℝ × Y => G p.1 p.2) ∧ ∀ t y,
      ‖extendedSection (0, gradient he u q (z t)) y‖ = ‖G t y‖ ∧
        HasDerivAt (fun s => ‖φ s y + (V s y).snd‖ ^ 2)
          (-(2 * ⟪φ t y + (V t y).snd, (G t y).snd⟫)) t := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨θ, g, hg, hθ, -, hzg⟩ := h.exists_gauge
  set a : ℝ → MonopoleFloer.Field Y := fun t =>
    (fun y => imPart (A t y - 2 * star (V t y).fst), fun y => φ t y + (V t y).snd) with ha
  have has : IsSmoothFamily a := ⟨imVecCLM.contMDiff.comp
    (contMDiff_sub_two_mul_star_fst hA h.contMDiff), contMDiff_add_snd hφ h.contMDiff⟩
  have hγ (t : ℝ) : (fun y => exp (θ t y * I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hθ t) 1
  have hγg (t : ℝ) : (fun y => exp (θ t y * I) * g y) ∈ gaugeGroup Y :=
    mul_mem_gaugeGroup (hγ t) hg
  have hza (t : ℝ) : z t =
      MonopoleFloer.gaugeField he u (fun y => exp (θ t y * I) * g y) (a t) := by
    rw [hzg, gaugeField_gaugeField hu0 hg (hγ t)]
  refine ⟨?_, fun t y => ⟨?_, ?_⟩⟩
  · have h5 : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (0, gradient he u
        q (a t)) := isSmoothFamily_extendedSection_iff.2
      ⟨contMDiff_const, (isSmoothMap_gradient hn hq.smooth).isSmoothFamily has⟩
    exact h5.continuous
  · rw [hza, gradient_gaugeField hq hu0 hn (hγg t) (isSmoothField_slice has t)]
    exact norm_extendedSection_turnField hu0 (hγg t) _ y
  · exact hasDerivAt_norm_sq_of_gaugeField hu hu0 hq hz hzq hγg (isSmoothField_slice has) hza t y

omit [T2Space Y] in
/-- The inequality of Cauchy and Schwarz for a path with compact support. -/
private theorem IsCompactPath.integral_mul_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {f : ℝ → Y → E} {g : ℝ → Y → F} {K : ℝ} (hf : IsCompactPath f)
    (h0 : ∀ t y, K ≤ |t| → f t y = 0) (hg : Continuous fun p : ℝ × Y => g p.1 p.2)
    (hgi : Integrable (fun p : ℝ × Y => ‖g p.1 p.2‖ ^ 2) (volume.prod (frameVolume e))) :
    Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ * ‖g p.1 p.2‖) (volume.prod (frameVolume e)) ∧
      ∫ p : ℝ × Y, ‖f p.1 p.2‖ * ‖g p.1 p.2‖ ∂(volume.prod (frameVolume e)) ≤
        pathMean e f * pathMean e g := by
  have := isFiniteMeasure_frameVolume he
  exact ⟨(hf.1.norm.mul hg.norm).integrable_of_hasCompactSupport hf.2.norm.mul_right,
    (hf.integral_norm_mul_norm_le_of_eq_zero he h0 hg).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (setIntegral_le_integral hgi (.of_forall fun p => sq_nonneg _)))
        (pathMean_nonneg _))⟩

variable (he) in
include he in
/-- **The velocity is not orthogonal to the clock.** -/
theorem IsClock.le_abs_integral_inner {K ρ c : ℝ} {φ φ' : ℝ → Y → ℍ[ℝ]} {b : ℝ → Y → ℝ}
    {G : ℝ → Y → SpinorPair} (hb : IsClock e K ρ φ b) (hb0 : ∀ t y, K ≤ |t| → b t y = 0)
    (hK : 1 ≤ K) (hρ : 0 < ρ)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hc0 : 0 ≤ c) (hc : 16 * K ^ 3 * c ≤ ρ)
    (h : ∀ t y, ‖φ t y‖ ≤ K * ρ ∧ ‖φ' t y - φ t y‖ ≤ c)
    (hG : Continuous fun p : ℝ × Y => G p.1 p.2)
    (hGi : Integrable (fun p : ℝ × Y => ‖G p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)))
    (hGK : pathMean e G ≤ 2 * K * ρ)
    (hd : ∀ t y, HasDerivAt (fun s => ‖φ' s y‖ ^ 2) (-(2 * ⟪φ' t y, (G t y).snd⟫)) t) :
    ρ ^ 4 ≤ 8 * K * |∫ p : ℝ × Y, ⟪(WithLp.toLp 2 (0, b p.1 p.2 • φ p.1 p.2) : SpinorPair),
      G p.1 p.2⟫ ∂(volume.prod (frameVolume e))| := by
  have := isFiniteMeasure_frameVolume he
  have hK0 : 0 < K := one_pos.trans_le hK
  have hs : Continuous fun p : ℝ × Y => (G p.1 p.2).snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hG
  have hi {f : ℝ × Y → ℝ} (hf : Continuous f) :
      Integrable (fun p : ℝ × Y => b p.1 p.2 * f p) (volume.prod (frameVolume e)) :=
    (hb.isTestField.1.continuous.mul hf).integrable_of_hasCompactSupport
      hb.isTestField.2.1.mul_right
  have hc1 : c ≤ K * ρ := by
    have k1 := le_mul_of_one_le_left hc0 (one_le_pow₀ hK : 1 ≤ K ^ 3)
    have k2 := le_mul_of_one_le_left hρ.le hK
    linarith
  have hdb : IsTestField Set.univ fun t y => deriv (fun t => b t y) t := by
    simpa only [pathDeriv_unit_zero] using hb.isTestField.pathDeriv he (unit 0)
  -- the change of the length of `φ'`
  have h1 := hb.isTestField.integral_deriv_mul he (ψ := fun t y => ‖φ' t y‖ ^ 2)
    (isSmoothFunctionFamily_norm_sq hφ')
  have h2 (p : ℝ × Y) : b p.1 p.2 * deriv (fun s => ‖φ' s p.2‖ ^ 2) p.1 =
      -(2 * (b p.1 p.2 * ⟪φ' p.1 p.2, (G p.1 p.2).snd⟫)) := by
    rw [(hd p.1 p.2).deriv]
    ring
  simp only [h2] at h1
  rw [integral_neg, integral_const_mul, neg_inj] at h1
  have h3 := hdb.abs_integral_mul_sub_le he (ψ := fun p => ‖φ' p.1 p.2‖ ^ 2)
    (χ := fun p => ‖φ p.1 p.2‖ ^ 2) (hφ'.continuous.norm.pow 2) (hφ.continuous.norm.pow 2)
    (M := c * (3 * K * ρ)) fun p _ => by
      obtain ⟨k1, k2⟩ := h p.1 p.2
      have k3 := (abs_norm_sub_norm_le _ _).trans k2
      rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖φ' p.1 p.2‖ + _)]
      refine mul_le_mul k3 ?_ (by positivity) hc0
      linarith [(abs_le.1 k3).2]
  have h4 : |(∫ p : ℝ × Y, b p.1 p.2 * ⟪φ' p.1 p.2, (G p.1 p.2).snd⟫
      ∂(volume.prod (frameVolume e))) - ∫ p : ℝ × Y, b p.1 p.2 * ⟪φ p.1 p.2, (G p.1 p.2).snd⟫
        ∂(volume.prod (frameVolume e))| ≤ c * (K * ρ ^ 2 * (2 * K * ρ)) := by
    obtain ⟨k2, k1⟩ := hb.isTestField.isCompactPath.integral_mul_le he hb0 hG hGi
    rw [← integral_sub (hi (hφ'.continuous.inner hs)) (hi (hφ.continuous.inner hs))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul hb.pathMean_le hGK
      (pathMean_nonneg _) (by positivity))) hc0)
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (k2.const_mul c) (.of_forall fun p => ?_)
    rw [← mul_sub, ← inner_sub_left, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul (h p.1 p.2).2
      (WithLp.norm_snd_le _ (G p.1 p.2)) (norm_nonneg _) hc0)) (norm_nonneg _)
  have h5 (p : ℝ × Y) : ⟪(WithLp.toLp 2 (0, b p.1 p.2 • φ p.1 p.2) : SpinorPair), G p.1 p.2⟫ =
      b p.1 p.2 * ⟪φ p.1 p.2, (G p.1 p.2).snd⟫ := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0 : ℍ[ℝ]), _⟫ + ⟪b p.1 p.2 • φ p.1 p.2, _⟫ = _
    rw [inner_zero_left, real_inner_smul_left, zero_add]
    rfl
  simp only [h5]
  have h6 := hb.le_integral
  have h7 := hb.integral_abs_deriv_le
  have h8 := h3.trans (mul_le_mul_of_nonneg_right h7 (by positivity))
  rw [h1] at h8
  have h9 := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ.le 3)
  have h10 := mul_le_mul_of_nonneg_left (le_of_abs_le h8) hK0.le
  have h11 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h4) hK0.le
  have h12 := mul_le_mul_of_nonneg_left (neg_abs_le (∫ p : ℝ × Y,
    b p.1 p.2 * ⟪φ p.1 p.2, (G p.1 p.2).snd⟫ ∂(volume.prod (frameVolume e)))) hK0.le
  linarith [pow_pos hρ 4]

end Velocity

section Datum

variable (D : SliceDatum)

/-- **Nearby trajectories in temporal gauge.** -/
private theorem IsNearbyLine.exists_isFlowLine
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {v m w : ℝ → D.Slice → Fin 3 → ℝ} {τ ρ : ℝ}
    {χ : ℝ → D.Slice → ℝ} {A φ : ℝ → D.Slice → ℍ[ℝ]} {V : ℝ → D.Slice → SpinorPair}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (h : IsNearbyLine D.isLocalFrameOn D.field v m τ ρ χ w A φ V z)
    (hxy : ∀ c ∈ ({x, y} : Set (MonopoleFloer.Field D.Slice)),
      FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field q c ∧
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame c))
    (hz : IsFlowLine D.isLocalFrameOn D.field q x y z) :
    ∃ (θ : ℝ → D.Slice → ℝ) (x' y' : MonopoleFloer.Field D.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × D.Slice => θ p.1 p.2) ∧
      (∀ t p, deriv (fun s => θ s p) t = (A t p - 2 * star (V t p).fst).re / 2) ∧
      (∀ c ∈ ({x', y'} : Set (MonopoleFloer.Field D.Slice)),
        FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field q c ∧
          MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame c)) ∧
      IsFlowLine D.isLocalFrameOn D.field q x' y' (fun t => MonopoleFloer.gaugeField
        D.isLocalFrameOn D.field (fun p => exp (θ t p * I))
          (fun p => imPart (A t p - 2 * star (V t p).fst), fun p => φ t p + (V t p).snd)) ∧
      (D.perturb hq).flow x' y' = (D.perturb hq).flow x y := by
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field hu0
  obtain ⟨θ, g, hg, hθ, hθA, hzg⟩ := h.exists_gauge
  have hg' := inv_mem_gaugeGroup hg
  have hx := hxy x (by simp)
  have hy := hxy y (by simp)
  refine ⟨θ, MonopoleFloer.gaugeField D.isLocalFrameOn D.field (fun p => (g p)⁻¹) x,
    MonopoleFloer.gaugeField D.isLocalFrameOn D.field (fun p => (g p)⁻¹) y, hθ, hθA, ?_, ?_, ?_⟩
  · have h1 {c} (hc : FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field q c ∧
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame c)) :
        FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field q
            (MonopoleFloer.gaugeField D.isLocalFrameOn D.field (fun p => (g p)⁻¹) c) ∧
          MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame
            (MonopoleFloer.gaugeField D.isLocalFrameOn D.field (fun p => (g p)⁻¹) c)) := by
      refine ⟨hc.1.gaugeField hq hu0 hn hg', ?_⟩
      rw [blowUp_gaugeField hu0 hg']
      exact MonopoleFloer.IsNondegenerate.gauge D.contMDiff_field hu0 hq hc.2 hg'
    rintro c (rfl | rfl)
    exacts [h1 hx, h1 hy]
  · have h2 := hz.gaugeField D.contMDiff_field hu0 hq hx.1.smooth hy.1.smooth hg'
    simp only [hzg, gaugeField_inv_gaugeField hu0 hg] at h2
    exact h2
  · exact SliceDatum.flow_gaugeField_gaugeField (D := D.perturb hq) hg' hx.1.smooth hy.1.smooth

/-- **The clock fixes the time** near a trajectory of index one. -/
theorem exists_fixesTime : ∃ N : ℝ, 1 ≤ N ∧ ∀ K τ : ℝ, 1 ≤ K → 0 < τ → N * τ ≤ 1 →
    ∃ ρ₀ : ℝ, ∀ (ρ r : ℝ) (v b₀ : D.Slice → Fin 3 → ℝ) (m w : ℝ → D.Slice → Fin 3 → ℝ)
      (χ b : ℝ → D.Slice → ℝ) (A φ : ℝ → D.Slice → ℍ[ℝ]) (V : ℝ → D.Slice → SpinorPair)
      (x y : MonopoleFloer.Field D.Slice) (z : ℝ → MonopoleFloer.Field D.Slice)
      (hq : IsTame D.isLocalFrameOn D.field (perturbation v b₀ r)), ρ₀ ≤ ρ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → (∀ p, v p ⬝ᵥ v p = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × D.Slice => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × D.Slice => φ p.1 p.2) →
      (∀ l, ∃ B, ∀ t p, ‖pathDerivs D.frame A l t p‖ ≤ B ∧ ‖pathDerivs D.frame φ l t p‖ ≤ B) →
      (∀ t p, ‖φ t p‖ ≤ K * ρ) →
      IsUniformlyOnto D.isLocalFrameOn D.field (fun _ => v) m τ ρ χ A φ →
      IsNearbyLine D.isLocalFrameOn D.field (fun _ => v) m τ ρ χ w A φ V z →
      (∀ c ∈ ({x, y} : Set (MonopoleFloer.Field D.Slice)),
        FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field (perturbation v b₀ r) c ∧
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (perturbation v b₀ r)
          (blowUp D.frame c)) →
      IsFlowLine D.isLocalFrameOn D.field (perturbation v b₀ r) x y z →
      (D.perturb hq).flow x y = 1 →
      (D.perturb hq).functional x ≤ (D.perturb hq).functional y + K * ρ ^ 2 →
      IsClock D.frame K ρ φ b → (∀ t p, K ≤ |t| → b t p = 0) →
      (∀ U, IsTestField Set.univ U → pathMean D.frame U ≤
        K * pathMean D.frame (pathHessian D.isLocalFrameOn D.field (-1) A φ U)) →
      FixesTime D.isLocalFrameOn D.field (128 * K ^ 4) A φ
          (fun (_ : Fin 1) t p => WithLp.toLp 2 (0, b t p • φ t p)) ∧
        ρ * pathMean D.frame b ≤ 128 * K ^ 4 * pathMean D.frame fun t p => b t p • φ t p := by
  obtain ⟨N, hN1, hN⟩ := exists_pathMean_le_of_flow_eq_one D
  refine ⟨max N 4, hN1.trans (le_max_left _ _), fun K τ hK hτ hNτ => ?_⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  have hτ1 : N * τ ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le).trans hNτ
  have hτ4 : 4 * τ ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le).trans hNτ
  obtain ⟨ρ₁, h1⟩ := hN (1 / (16 * K ^ 4)) τ (by positivity) hτ hτ1
  obtain ⟨ρ₂, h2⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (16 * K ^ 3))
  refine ⟨max (max ρ₁ ρ₂) 1, fun ρ r v b₀ m w χ b A φ V x y z hq hρ hv hv1 hb₀ hA hφ hB hφK hn hz
    hxy hfl hflow hE hb hbK hU => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  have hu0 := D.field_ne_zero
  obtain ⟨hGc, hG⟩ := hz.velocity D.contMDiff_field hu0 hq hA hφ hfl.smooth hfl.flow
  set A' : ℝ → D.Slice → ℍ[ℝ] := fun t p => A t p - 2 * star (V t p).fst with hA'
  set φ' : ℝ → D.Slice → ℍ[ℝ] := fun t p => φ t p + (V t p).snd with hφ'
  set G : ℝ → D.Slice → SpinorPair := fun t => extendedSection
    (0, gradient D.isLocalFrameOn D.field (perturbation v b₀ r) (fun p => imPart (A' t p), φ' t))
    with hG'
  obtain ⟨hGi, hGm⟩ := integrable_gradient_sq (D := D.perturb hq) (hxy x (by simp)).1.smooth
    (hxy y (by simp)).1.smooth hfl
  have hGi' : Integrable (fun p : ℝ × D.Slice => ‖G p.1 p.2‖ ^ 2)
      (volume.prod (frameVolume D.frame)) := by
    simp only [← (hG _ _).1]
    exact hGi
  have hGm' : pathMean D.frame G ≤ 2 * K * ρ := by
    have k1 : pathMean D.frame G ^ 2 ≤ 4 * (K * ρ ^ 2) := by
      simp only [pathMean, ← (hG _ _).1]
      exact hGm.trans (by linarith)
    refine le_of_sq_le_sq (k1.trans ?_) (by positivity)
    nlinarith [sq_nonneg ρ]
  have hρτ : 16 * K ^ 3 * ρ ^ (1 / 2 + τ) ≤ ρ := by
    refine (mul_le_mul (h2 ρ hρ2) (Real.rpow_le_rpow_of_exponent_le hρ3
      (by linarith : 1 / 2 + τ ≤ 3 / 4)) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hρ0]
    norm_num
  have hVn (t : ℝ) (p : D.Slice) : ‖φ t p + (V t p).snd - φ t p‖ ≤ ρ ^ (1 / 2 + τ) := by
    rw [add_sub_cancel_left]
    exact (WithLp.norm_snd_le _ (V t p)).trans (hz.norm_le t p)
  have hbG := IsClock.le_abs_integral_inner D.isLocalFrameOn hb hbK hK hρ0 hφ
    (contMDiff_add_snd hφ hz.contMDiff) (by positivity) hρτ (fun t p => ⟨hφK t p, hVn t p⟩) hGc hGi'
    hGm' fun t p => (hG t p).2
  let T : ℍ[ℝ] →L[ℝ] SpinorPair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L ContinuousLinearMap.inr ℝ ℍ[ℝ] ℍ[ℝ]
  have hW : IsTestField Set.univ fun t p => (WithLp.toLp 2 (0, b t p • φ t p) : SpinorPair) :=
    hb.isTestField.bilin (ContinuousLinearMap.compL ℝ ℍ[ℝ] ℍ[ℝ] SpinorPair T ∘L .lsmul ℝ ℝ) hφ
  have hWb : pathMean D.frame (fun t p => (WithLp.toLp 2 (0, b t p • φ t p) : SpinorPair)) =
      pathMean D.frame fun t p => b t p • φ t p := by
    simp only [pathMean, WithLp.norm_toLp_snd]
  have hbn : pathMean D.frame (fun t p => b t p • φ t p) ≤ K * ρ * pathMean D.frame b := by
    refine pathMean_le_mul D.isLocalFrameOn (by positivity) hb.isTestField fun t p => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφK t p) (norm_nonneg _)
  obtain ⟨hCi, hC⟩ := hW.isCompactPath.integral_mul_le D.isLocalFrameOn (K := K)
    (fun t p ht => by rw [hbK t p ht, zero_smul]; rfl) hGc hGi'
  have hCS := (norm_integral_le_of_norm_le hCi (.of_forall fun p =>
    norm_inner_le_norm (𝕜 := ℝ) _ _)).trans (hC.trans (mul_le_mul_of_nonneg_left hGm'
      (pathMean_nonneg _)))
  rw [Real.norm_eq_abs, hWb] at hCS
  set J := |∫ p : ℝ × D.Slice, ⟪(WithLp.toLp 2 (0, b p.1 p.2 • φ p.1 p.2) : SpinorPair),
    G p.1 p.2⟫ ∂(volume.prod (frameVolume D.frame))|
  obtain ⟨M, hM⟩ : ∃ M, M = pathMean D.frame fun t p => b t p • φ t p := ⟨_, rfl⟩
  rw [← hM] at hWb hbn hCS ⊢
  have hM1 : ρ ^ 3 ≤ 16 * K ^ 2 * M := by
    refine le_of_mul_le_mul_left ?_ hρ0
    have k1 := mul_le_mul_of_nonneg_left hCS (by positivity : 0 ≤ 8 * K)
    linarith
  have hM0 : 0 < M := by
    by_contra! k1
    have k2 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 16 * K ^ 2) k1
    linarith [pow_pos hρ0 3]
  have hKK : K ≤ 128 * K ^ 4 := by
    have k1 := le_self_pow₀ hK (by norm_num : 4 ≠ 0)
    linarith
  refine ⟨⟨by positivity, fun _ => hW, fun _ => hWb.symm ▸ hM0, fun _ t p ht => ?_,
    fun U hU' => (hU U hU').trans (mul_le_mul_of_nonneg_right hKK (pathMean_nonneg _)),
      fun F B hF hB0 hFB => ?_⟩, ?_⟩
  · rw [hbK t p (hKK.trans ht), zero_smul]
    rfl
  · obtain ⟨θ, x', y', hθ, hθA, hxy', hfl', hfl1⟩ := hz.exists_isFlowLine D hq hxy hfl
    have k1 := h1 ρ r v b₀ m χ θ A φ A' φ' V _ G x' y' hq hρ1 hv hv1 hb₀ hA hφ hz.contMDiff hθ
      (fun l => ?_) hn hz.isSlowlySmall rfl rfl hxy' hθA hfl' (hfl1.trans hflow) rfl hW ?_ F B hF
        hB0 hFB
    · rw [hWb] at k1
      have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 16 * K ^ 4)
      simp only [hWb, pi_norm_const, norm_div, Real.norm_eq_abs, abs_of_pos hM0]
      refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (k2.trans_eq ?_)) hM0
      · field_simp
      · field_simp
        ring
    · obtain ⟨B₁, k1⟩ := hB l
      obtain ⟨B₂, k2⟩ := hz.exists_norm_pathDerivs_le l
      exact ⟨max B₁ B₂, fun t p => ⟨(k1 t p).1.trans (le_max_left _ _),
        (k1 t p).2.trans (le_max_left _ _), (k2 t p).trans (le_max_right _ _)⟩⟩
    · rw [hWb]
      have k1 : M * pathMean D.frame G ≤ K * ρ * (K * ρ ^ 2) * (2 * K * ρ) :=
        mul_le_mul (hbn.trans (mul_le_mul_of_nonneg_left hb.pathMean_le (by positivity))) hGm'
          (pathMean_nonneg _) (by positivity)
      have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 1 / (16 * K ^ 4))
      rw [← mul_assoc] at k2
      refine k2.trans ?_
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      have k3 := mul_le_mul_of_nonneg_left hbG (by positivity : 0 ≤ 2 * K ^ 3)
      linarith
  · have k1 := mul_le_mul_of_nonneg_left hb.pathMean_le hρ0.le
    have k2 := mul_le_mul_of_nonneg_left hM1 hK0.le
    have k3 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ K ^ 3 * M)
    linarith [mul_nonneg (pow_nonneg hK0.le 3) hM0.le]

end Datum

end SeibergWitten.VortexSurface
