/-
The radius of half Euclidean volume ratio of a kappa solution is on the scale of the curvature.
-/
import Canon.Lemmas.Riemannian.Global.SmallBallVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.FlatLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatioZero

/-!
# Curvature at bounded distance on kappa solutions

A ball of radius `r` in a slice of a three-dimensional kappa solution whose volume is at least
`w r³` and at most half the Euclidean one has `R r²` bounded below at its centre: otherwise a
limit of rescalings would be flat, hence Euclidean.  Every point has a radius of half Euclidean
volume ratio, so by the bound of `R` through the volume the curvature at bounded distance, on the
scale of `R`, is at most a multiple of `R` at the centre.

## Main results

* `Riemannian.KappaSolutions.exists_le_scal_mul_sq`: the lower bound.
* `Riemannian.KappaSolutions.exists_scal_le_mul_of_mem_ball`: curvature at bounded distance.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

variable {κ : ℝ}

/-- **A ball with at most half the Euclidean volume, but not less than `w r³`, sees curvature**:
`R r²` is bounded below at its centre. -/
theorem exists_le_scal_mul_sq {w : ℝ} (hw : 0 < w) :
    ∃ a > 0, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)), IsKappaSolution κ g →
      ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) →
        Riemannian.volumeMeasure (g t) (ball (g t) x r) ≤
          ENNReal.ofReal (r ^ 3 / 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        a ≤ Global.scal (g t) x * r ^ 2 := by
  by_contra! hcon
  have hpick : ∀ i : ℕ, ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (x : M),
      IsKappaSolution κ g ∧ Global.scal (g 0) x ≤ ((i : ℝ) + 1)⁻¹ ∧
      ENNReal.ofReal (w * 1 ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) x 1) ∧
      Riemannian.volumeMeasure (g 0) (ball (g 0) x 1) ≤
        ENNReal.ofReal (1 ^ 3 / 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun i => by
    obtain ⟨M, _, _, _, _, _, _, _, g, hg, t, ht, x, r, hr, hlo, hhi, hR⟩ :=
      hcon ((i : ℝ) + 1)⁻¹ (inv_pos.2 i.cast_add_one_pos)
    have hQ : 0 < (r ^ 2)⁻¹ := inv_pos.2 (pow_pos hr 2)
    have hsq : √(r ^ 2)⁻¹ = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
    have h1 : (1 : ℝ) = √(r ^ 2)⁻¹ * r := by rw [hsq, inv_mul_cancel₀ hr.ne']
    have hb : ball (scaleMetric (g t) (r ^ 2)⁻¹) x 1 = ball (g t) x r := by
      conv_lhs => rw [h1]
      exact ball_scaleMetric hQ x r
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, _, x, (hg.comp_add ht).rescale hQ, ?_⟩
    simp only [zero_div, zero_add]
    rw [hb, Global.scal_scaleMetric hQ, inv_inv, volumeMeasure_scaleMetric hQ, Measure.smul_apply,
      smul_eq_mul, hsq]
    refine ⟨by rw [mul_comm]; exact hR.le, ?_, ?_⟩
    · rw [show w * 1 ^ 3 = r⁻¹ ^ 3 * (w * r ^ 3) by field_simp,
        ENNReal.ofReal_mul (by positivity)]
      gcongr
    · rw [show (1 : ℝ) ^ 3 / 2 = r⁻¹ ^ 3 * (r ^ 3 / 2) by field_simp,
        ENNReal.ofReal_mul (by positivity), mul_assoc]
      gcongr
  choose M iT iH iC iCh iM iMe iB g x hg hR hlo hhi using hpick
  have hbd : ∀ m : ℕ, ∃ B, ∀ᶠ i in atTop, ∀ y ∈ ball (g i 0) (x i) m,
      Global.scal (g i 0) y ≤ B := fun m => by
    obtain ⟨C, hC⟩ := exists_scal_mul_sq_le_of_mem_ball.{u} hasBlowUpLimits_three hasZeroVolumeRatio_three hw
      (Nat.cast_nonneg (α := ℝ) m)
    refine ⟨C, Eventually.of_forall fun i y hy => ?_⟩
    have := hC (M i) (g i) (hg i) 0 le_rfl (x i) 1 one_pos (hlo i) y (by rwa [mul_one])
    rwa [one_pow, mul_one] at this
  obtain ⟨φ, H, _, _, _, _, _, _, _, h, p, F, hφ, hd, hflow, hprop, hlim⟩ :=
    IsKappaSolution.exists_limitFlow (hg 0).kappa_pos M g x hg hbd
  have hF := hlim 0 le_rfl
  have hp : Global.scal (h 0) p = 0 := by
    refine tendsto_nhds_unique (hF.tendsto_scal p) (squeeze_zero'
      (Eventually.of_forall fun i => ((hg (φ i)).nonneg 0 le_rfl).scal_nonneg _)
      (hF.base.mono fun i hi => ?_)
      (tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)))
    show Global.scal (g (φ i) 0) (F i p) ≤ ((φ i : ℝ) + 1)⁻¹
    rw [hi]
    exact hR _
  obtain ⟨i, hi⟩ := (eventually_half_volume_lt hF hd
    (fun r => volumeMeasure_ball_of_scal_eq_zero hflow (hprop 0 le_rfl).1
      (fun t ht => (hprop t ht).2.1) (hg 0).kappa_pos (hprop 0 le_rfl).2.2.2 hp p r)
    one_pos).exists
  exact hi.not_ge (hhi (φ i))

/-- **Curvature at bounded distance**, on the scale of the curvature: on every three-dimensional
kappa solution `R y ≤ Φ D * R x` wherever the distance of `y` from `x` is below `D / √(R x)`. -/
theorem exists_scal_le_mul_of_mem_ball :
    ∃ Φ : ℝ → ℝ, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)), IsKappaSolution κ g →
      ∀ t ≤ 0, ∀ (x y : M) (D : ℝ), y ∈ ball (g t) x (D / √(Global.scal (g t) x)) →
        Global.scal (g t) y ≤ Φ D * Global.scal (g t) x := by
  set v₃ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal with hv₃def
  have hv₃ : 0 < v₃ := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have heuc : ∀ r : ℝ, 0 < r → ENNReal.ofReal (v₃ / 2 * r ^ 3) =
      ENNReal.ofReal (r ^ 3 / 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun r hr => by
      rw [show v₃ / 2 * r ^ 3 = r ^ 3 / 2 * v₃ by ring, ENNReal.ofReal_mul (by positivity), hv₃def,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨a, ha, hlow⟩ := exists_le_scal_mul_sq.{u} (κ := κ) (show 0 < v₃ / 2 / 8 by positivity)
  have hC : ∀ v : ℝ, ∃ C : ℝ, 0 < v →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)), IsKappaSolution κ g →
      ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
        ENNReal.ofReal (v * r ^ 3) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) →
        Global.scal (g t) x * r ^ 2 ≤ C := fun v => by
    by_cases hv : 0 < v
    · obtain ⟨C, hC⟩ := exists_scal_mul_sq_le.{u} hasBlowUpLimits_three hasZeroVolumeRatio_three hv
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose C hC using hC
  refine ⟨fun D => max (C (v₃ / 2 / (1 + D / √(a / 4)) ^ 3 / 8) / 4) 0 / (a / 4), ?_⟩
  intro M _ _ _ _ _ _ _ g hg t ht x y D hy
  have hpos : 0 < Global.scal (g t) x := by
    obtain ⟨z, hz⟩ := hg.scal_pos (t - 1) (by linarith)
    exact hg.flow.scal_pos_of_scal_pos (fun s hs => (hg.nonneg s hs).scal_nonneg)
      (mem_Iic.2 (by linarith : t - 1 ≤ 0)) hz ht (by linarith) x
  have hRx : 0 < √(Global.scal (g t) x) := Real.sqrt_pos.2 hpos
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g t)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := ball_eq_metricBall (g := g t) hd
  set μ := Riemannian.volumeMeasure (g t)
  -- a closed ball as an open ball of twice the radius
  have hcb : ∀ (z : M) (r : ℝ), 0 < r →
      μ (Metric.closedBall z r) ≤ μ (ball (g t) z (2 * r)) := fun z r hr => by
    rw [hball]
    exact measure_mono (Metric.closedBall_subset_ball (by linarith))
  have hob : ∀ (z : M) (r : ℝ), μ (ball (g t) z r) ≤ μ (Metric.closedBall z r) := fun z r => by
    rw [hball]
    exact measure_mono Metric.ball_subset_closedBall
  have hlow' : ∀ (z : M) (r : ℝ), 0 < r →
      ENNReal.ofReal (v₃ / 2 * r ^ 3) ≤ μ (Metric.closedBall z r) →
      μ (Metric.closedBall z (2 * r)) ≤ ENNReal.ofReal (v₃ / 2 * (2 * r) ^ 3) →
      a / 4 ≤ Global.scal (g t) z * r ^ 2 := fun z r hr h1 h2 => by
    have := hlow M g hg t ht z (2 * r) (by positivity)
      (le_trans (le_of_eq (by ring_nf)) (h1.trans (hcb z r hr)))
      ((hob z _).trans (h2.trans (heuc _ (by positivity)).le))
    linarith
  have hC' : ∀ v > 0, ∀ (z : M) (r : ℝ), 0 < r →
      ENNReal.ofReal (v * r ^ 3) ≤ μ (Metric.closedBall z r) →
      Global.scal (g t) z * r ^ 2 ≤ C (v / 8) / 4 := fun v hv z r hr h1 => by
    have := hC (v / 8) (by positivity) M g hg t ht z (2 * r) (by positivity)
      (le_trans (le_of_eq (by ring_nf)) (h1.trans (hcb z r hr)))
    linarith
  -- a small radius of large ratio
  obtain ⟨r₀, hr₀, hsmall⟩ : ∃ r₀ > 0,
      ENNReal.ofReal (v₃ / 2 * r₀ ^ 3) ≤ μ (Metric.closedBall x r₀) := by
    obtain ⟨c, hc, δ, hδ, hvol⟩ := exists_pos_mul_pow_le_volumeMeasure_ball (g t) x
    obtain ⟨b, hb, hlowc⟩ := exists_le_scal_mul_sq.{u} (κ := κ) hc
    by_contra! hcon
    have h0 : Tendsto (fun r : ℝ => Global.scal (g t) x * r ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by ring)).mono_left nhdsWithin_le_nhds
    refine hb.not_ge (ge_of_tendsto h0 ?_)
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
    exact hlowc M g hg t ht x r hr.1 (hvol r hr.1 hr.2)
      ((hob x r).trans ((hcon r hr.1).le.trans (heuc r hr.1).le))
  -- a large radius of small ratio
  obtain ⟨r₁, hr₁, hlarge⟩ : ∃ r₁ > 0,
      μ (Metric.closedBall x r₁) < ENNReal.ofReal (v₃ / 2 * r₁ ^ 3) := by
    by_contra! hcon
    set B := C (v₃ / 2 / 8) / 4 / Global.scal (g t) x
    have hr : 0 < max B 1 + 1 := by linarith [le_max_right B 1]
    have h1 := hC' (v₃ / 2) (half_pos hv₃) x _ hr (hcon _ hr)
    have h2 := (div_lt_iff₀ hpos).1 ((le_max_left B 1).trans_lt (lt_add_one _))
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ max B 1 + 1 by linarith [le_max_right B 1])
      (mul_pos hr hpos).le]
  rw [hball, Metric.mem_ball] at hy
  have hD : 0 ≤ D := le_of_lt (by
    by_contra! hD
    exact absurd hy (not_lt.2 ((div_nonpos_of_nonpos_of_nonneg hD hRx.le).trans dist_nonneg)))
  have hy' : √(Global.scal (g t) x) * dist y x ≤ D := ((lt_div_iff₀' hRx).1 hy).le
  exact le_mul_of_volume_bounds
    (fun o => (hg.nonneg t ht).pow_mul_volumeMeasure_closedBall_le (hg.isComplete t ht) hd o)
    (C := fun v => C (v / 8) / 4) (half_pos hv₃) (by positivity) hC' hlow' hr₀ hr₁ hsmall hlarge
    hD hy'

end Riemannian.KappaSolutions
