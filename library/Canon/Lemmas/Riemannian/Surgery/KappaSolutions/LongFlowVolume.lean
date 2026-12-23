/-
Large volume bounds the curvature of a flow with a long past.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AncientLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.VolumeBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfVolumeRatio

/-!
# Large volume bounds the curvature of flows with a long past

Let a flow of nonnegative curvature in dimension three live on `[-b, 0]`, be complete at the time
`0` and have `(t + b) R` at most `b R` at the time `0`, as the trace Harnack inequality gives. If a
ball of radius `r` at the time `0` has volume at least `w r³` and `r²` is at most a given multiple
of `b`, then `R r²` is bounded at its centre and at bounded distance, by a constant of `w` and
that multiple: otherwise blow-ups have an ancient limit of positive asymptotic volume ratio, a
kappa solution, and there are none. No non-collapsing is assumed.

* `Riemannian.KappaSolutions.exists_rescaled_of_volume`: point picking with rescaling.
* `Riemannian.KappaSolutions.exists_scal_mul_sq_le_of_longFlow`: the bound at the centre.
* `Riemannian.KappaSolutions.exists_scal_mul_sq_le_of_longFlow_of_mem_ball`: at bounded distance.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- A ball of large volume and large curvature at its centre in the last slice of a flow with a
long past yields, after rescaling, a flow with a long past with `R = 1` at a base point, `R ≤ 4`
on a large ball at the last time and large balls about the base point. -/
theorem exists_rescaled_of_volume {b : ℝ} (hflow : IsRicciFlowOn g (Icc (-b) 0))
    (hc : IsComplete (g 0)) (hnn : ∀ t ∈ Icc (-b) 0, HasNonnegSectionalCurvature (g t))
    (hharn : ∀ y, ∀ t ∈ Icc (-b) 0,
      Global.scal (g t) y * (t + b) ≤ Global.scal (g 0) y * b)
    {w A L : ℝ} (hA : 0 < A) {x : M} {r : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hb : L * r ^ 2 ≤ b)
    (hvol : ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) x r))
    (hR : (2 * A) ^ 2 < Global.scal (g 0) x * r ^ 2) :
    ∃ (g' : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (b' : ℝ) (y : M),
      L * (2 * A) ^ 2 ≤ b' ∧ IsRicciFlowOn g' (Icc (-b') 0) ∧ IsComplete (g' 0) ∧
      (∀ t ∈ Icc (-b') 0, HasNonnegSectionalCurvature (g' t)) ∧
      (∀ z, ∀ t ∈ Icc (-b') 0,
        Global.scal (g' t) z * (t + b') ≤ Global.scal (g' 0) z * b') ∧
      Global.scal (g' 0) y = 1 ∧ (∀ z ∈ ball (g' 0) y A, Global.scal (g' 0) z ≤ 4) ∧
      ∀ s ∈ Ioc 0 A, ENNReal.ofReal (w / 2 ^ 3 * s ^ 3) ≤
        Riemannian.volumeMeasure (g' 0) (ball (g' 0) y (2 * s)) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g 0)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := ball_eq_metricBall (g := g 0) hd
  have hb0 : -b ≤ 0 := by
    obtain ⟨t, ht⟩ := hflow.nontrivial.nonempty
    exact ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Icc (-b) 0 := right_mem_Icc.2 hb0
  have := properSpace_of_isComplete (g 0) hc hd
  have hBG := fun o => (hnn 0 h0).pow_mul_volumeMeasure_closedBall_le hc hd o
  have hx : 0 < Global.scal (g 0) x :=
    pos_of_mul_pos_left ((sq_nonneg (2 * A)).trans_lt hR) (sq_nonneg r)
  obtain ⟨y, hxy, hdist, hpick⟩ := PointPicking.exists_of_isCompact hA hx
    (isCompact_closedBall x _) (Global.contMDiff_scal (g 0)).continuous.continuousOn
  set Q := Global.scal (g 0) y
  have hQ : 0 < Q := hx.trans_le hxy
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  have hrad : 2 * A / √(Global.scal (g 0) x) < r := by
    rw [div_lt_iff₀ (Real.sqrt_pos.2 hx)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow r, Real.sq_sqrt hx.le]
    linarith
  have hvol' : ENNReal.ofReal (w * r ^ 3) ≤
      Riemannian.volumeMeasure (g 0) (Metric.closedBall x r) := by
    rw [hball] at hvol
    exact hvol.trans (measure_mono Metric.ball_subset_closedBall)
  have hys : ∀ s ∈ Ioc 0 (A / √Q), ENNReal.ofReal (w / 2 ^ 3 * s ^ 3) ≤
      Riemannian.volumeMeasure (g 0) (Metric.closedBall y s) := fun s hs => by
    have hAQ : 0 ≤ A / √Q := by positivity
    have h := mul_pow_le_measure_closedBall hBG hr zero_le_one hvol'
      (by linarith [dist_comm y x] : dist y x ≤ 1 * r) hs.1
      (by linarith [hs.2, dist_nonneg (x := y) (y := x)])
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have hflow' : IsRicciFlowOn (fun t => scaleMetric (g (Q⁻¹ * t)) Q) (Icc (-(Q * b)) 0) := by
    have h := hflow.rescale (inv_pos.2 hQ)
    rw [inv_inv] at h
    convert h using 1
    ext t
    simp only [mem_preimage, mem_Icc, inv_mul_eq_div, le_div_iff₀ hQ, div_le_iff₀ hQ, zero_mul]
    rw [neg_mul, mul_comm b]
  have hmem : ∀ t ∈ Icc (-(Q * b)) 0, Q⁻¹ * t ∈ Icc (-b) 0 := fun t ht => by
    rw [inv_mul_eq_div, mem_Icc, le_div_iff₀ hQ, div_le_iff₀ hQ, zero_mul]
    exact ⟨by linarith [ht.1, mul_comm b Q], ht.2⟩
  have hzero : scaleMetric (g (Q⁻¹ * 0)) Q = scaleMetric (g 0) Q := by rw [mul_zero]
  refine ⟨fun t => scaleMetric (g (Q⁻¹ * t)) Q, Q * b, y, ?_, hflow', ?_,
    fun t ht => (hnn _ (hmem t ht)).scaleMetric hQ, fun z t ht => ?_, ?_, fun z hz => ?_,
    fun s hs => ?_⟩
  · calc L * (2 * A) ^ 2 ≤ L * (Q * r ^ 2) := mul_le_mul_of_nonneg_left
          (hR.le.trans (mul_le_mul_of_nonneg_right hxy (sq_nonneg r))) hL
      _ = Q * (L * r ^ 2) := by ring
      _ ≤ Q * b := mul_le_mul_of_nonneg_left hb hQ.le
  · simp only [hzero]
    exact hc.scaleMetric hQ
  · have h1 := hharn z _ (hmem t ht)
    rw [Global.scal_scaleMetric hQ, Global.scal_scaleMetric hQ, mul_zero]
    calc Q⁻¹ * Global.scal (g (Q⁻¹ * t)) z * (t + Q * b)
        = Global.scal (g (Q⁻¹ * t)) z * (Q⁻¹ * t + b) := by field_simp
      _ ≤ Global.scal (g 0) z * b := h1
      _ = Q⁻¹ * Global.scal (g 0) z * (Q * b) := by field_simp
  · simp only [hzero]
    rw [Global.scal_scaleMetric hQ, inv_mul_cancel₀ hQ.ne']
  · simp only [hzero] at hz ⊢
    rw [show A = √Q * (A / √Q) by field_simp, ball_scaleMetric hQ, hball] at hz
    rw [Global.scal_scaleMetric hQ, inv_mul_le_iff₀ hQ, mul_comm]
    exact hpick z (Metric.mem_ball.1 hz).le
  · simp only [hzero]
    obtain ⟨s', rfl⟩ : ∃ s', s = √Q * s' := ⟨s / √Q, by field_simp⟩
    have hs' : 0 < s' := pos_of_mul_pos_right hs.1 hsQ.le
    rw [show 2 * (√Q * s') = √Q * (2 * s') by ring, ball_scaleMetric hQ,
      volumeMeasure_scaleMetric hQ, Measure.smul_apply, smul_eq_mul, mul_pow,
      show w / 2 ^ 3 * (√Q ^ 3 * s' ^ 3) = √Q ^ 3 * (w / 2 ^ 3 * s' ^ 3) by ring,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine (hys s' ⟨hs', (le_div_iff₀' hsQ).2 hs.2⟩).trans (measure_mono ?_)
    rw [hball]
    exact Metric.closedBall_subset_ball (by linarith)

/-- **Large volume bounds the curvature at the centre, for flows with a long past.** -/
theorem exists_scal_mul_sq_le_of_longFlow (havr : ∀ κ : ℝ, 0 < κ → HasZeroVolumeRatio 3 κ)
    {w : ℝ} (hw : 0 < w) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (b : ℝ),
      IsRicciFlowOn g (Icc (-b) 0) → IsComplete (g 0) →
      (∀ t ∈ Icc (-b) 0, HasNonnegSectionalCurvature (g t)) →
      (∀ y, ∀ t ∈ Icc (-b) 0, Global.scal (g t) y * (t + b) ≤ Global.scal (g 0) y * b) →
      ∀ (x : M) (r : ℝ), 0 < r → b₀ * r ^ 2 ≤ b →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) x r) →
        Global.scal (g 0) x * r ^ 2 ≤ C := by
  by_contra! hcon
  have hpick : ∀ i : ℕ, ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (b : ℝ) (y : M),
      b₀ * (2 * ((i : ℝ) + 1)) ^ 2 ≤ b ∧ IsRicciFlowOn g (Icc (-b) 0) ∧ IsComplete (g 0) ∧
      (∀ t ∈ Icc (-b) 0, HasNonnegSectionalCurvature (g t)) ∧
      (∀ z, ∀ t ∈ Icc (-b) 0, Global.scal (g t) z * (t + b) ≤ Global.scal (g 0) z * b) ∧
      Global.scal (g 0) y = 1 ∧
      (∀ z ∈ ball (g 0) y ((i : ℝ) + 1), Global.scal (g 0) z ≤ 4) ∧
      ∀ s ∈ Ioc (0 : ℝ) (i + 1), ENNReal.ofReal (w / 2 ^ 3 * s ^ 3) ≤
        Riemannian.volumeMeasure (g 0) (ball (g 0) y (2 * s)) := fun i => by
    obtain ⟨M, _, _, _, _, _, _, _, g, b, hflow, hc, hnn, hharn, x, r, hr, hb, hvol, hR⟩ :=
      hcon ((2 * ((i : ℝ) + 1)) ^ 2)
    obtain ⟨g', b', y, h⟩ := exists_rescaled_of_volume hflow hc hnn hharn
      (Nat.cast_add_one_pos i) hr hb₀.le hb hvol hR
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g', b', y, h⟩
  choose M iT iH iC iCh iM iMe iB g b y hb hflow hc hnn hharn h1 h4 hvol using hpick
  choose m hm hd using fun i => exists_metricSpace (g i 0)
  let _ : ∀ i, MetricSpace (M i) := fun i => (m i).replaceTopology (hm i).symm
  have _ : ∀ i, ProperSpace (M i) := fun i => properSpace_of_isComplete (g i 0) (hc i) (hd i)
  have hball : ∀ i (z : M i) (s : ℝ), ball (g i 0) z s = Metric.ball z s :=
    fun i => ball_eq_metricBall (g := g i 0) (hd i)
  have hev : ∀ c : ℝ, ∀ᶠ i : ℕ in atTop, c ≤ (i : ℝ) + 1 := fun c =>
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨φ, H, iH, _, _, gH, p, F, hφ, _, _, hgH, hlim⟩ := exists_ancientLimit
    (g := g) (x := y) (tendsto_atTop_mono (fun i => le_trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) two_ne_zero) hb₀.le) (hb i))
      (Tendsto.const_mul_atTop hb₀ (Tendsto.const_mul_atTop two_pos
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))))
    hflow hnn (fun i a c => (hd i a c).symm) hharn
    (fun m => ⟨4, (hev m).mono fun i hi z hz => h4 i z (by
      rw [hball] at hz ⊢
      exact Metric.ball_subset_ball hi hz)⟩)
    (fun m => ⟨1, one_pos, fun s hs => ⟨w / 2 ^ 3 / 2 ^ 3 / 2 ^ 3 * (s / 2) ^ 3,
      by have := hs.1; positivity, (hev (m + 1)).mono fun i hi q hq => by
        have h2m : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
        have h1 := hvol i ((m : ℝ) + 1) ⟨by positivity, hi⟩
        rw [hball] at h1 hq
        have h3 : ENNReal.ofReal (w / 2 ^ 3 / 2 ^ 3 * (2 * ((m : ℝ) + 1)) ^ 3) ≤
            Riemannian.volumeMeasure (g i 0) (Metric.closedBall (y i) (2 * ((m : ℝ) + 1))) :=
          le_trans (le_of_eq (by rw [mul_pow]; congr 1; field_simp))
            (h1.trans (measure_mono Metric.ball_subset_closedBall))
        have h2 := mul_pow_le_measure_closedBall (y := q) (s := s / 2)
          (fun o => (hnn i 0
            (right_mem_Icc.2 (by nlinarith [hb i]))).pow_mul_volumeMeasure_closedBall_le
            (hc i) (hd i) o) h2m zero_le_one h3
          (by linarith [Metric.mem_ball.1 hq]) (half_pos hs.1) (by linarith [hs.2])
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
        rw [hball]
        exact h2.trans (measure_mono (Metric.closedBall_subset_ball (half_lt_self hs.1)))⟩⟩)
  obtain ⟨hcH, hnnH, hF, -⟩ := hlim 0 le_rfl
  obtain ⟨mH, hmH, hdH⟩ := exists_metricSpace (gH 0)
  let _ : MetricSpace H :=
    @MetricSpace.replaceTopology H iH.toUniformSpace.toTopologicalSpace mH hmH.symm
  have := properSpace_of_isComplete (gH 0) hcH hdH
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  -- the limit has `R ≤ 4` at the time `0`
  have hR4 : ∀ z, Global.scal (gH 0) z ≤ 4 := fun z => by
    refine le_of_tendsto (hF.tendsto_scal z) ?_
    filter_upwards [IsPointedLimit.eventually_dist_map_le (D := fun i a c => dist a c) hF hdH
      (fun i => hd (φ i)) p (dist p z + 1) one_lt_two, hF.base,
      hφ.tendsto_atTop.eventually (hev (2 * dist p z + 1))] with i hi hbase hA
    refine h4 (φ i) _ ?_
    rw [hball, Metric.mem_ball']
    have h2 := hi z (lt_add_one _)
    rw [hbase] at h2
    linarith
  have hp : Global.scal (gH 0) p = 1 := tendsto_nhds_unique (hF.tendsto_scal p)
    (tendsto_const_nhds.congr' (hF.base.mono fun i hi => by simp only [hi, h1]))
  -- and positive asymptotic volume ratio
  set θ := w / 2 ^ 3 / (2 ^ 3 * 8 ^ 3)
  have hθ : 0 < θ := by positivity
  have hvH : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (θ * s ^ 3) ≤ Riemannian.volumeMeasure (gH 0) (ball (gH 0) p s) := by
    intro s hs
    have hle := (hF.ofReal_le_volumeMeasure hdH (s := 2 * (s / 8))
      (v := w / 2 ^ 3 * (s / 8) ^ 3) ((hφ.tendsto_atTop.eventually (hev (s / 8))).mono
        fun i hi => hvol (φ i) _ ⟨by positivity, hi⟩)).trans
      (mul_le_mul' le_rfl (measure_mono (μ := Riemannian.volumeMeasure (gH 0))
        (Metric.closedBall_subset_ball (show 2 * (2 * (s / 8)) < s by linarith))))
    rw [← ball_eq_metricBall hdH p s] at hle
    refine (ENNReal.mul_le_mul_iff_right (pow_ne_zero 3
      (ENNReal.ofReal_pos.2 zero_lt_two).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1
      (le_trans (le_of_eq ?_) hle)
    rw [← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [θ, div_pow]
    field_simp
  have hK : IsKappaSolution θ gH := .of_volumeRatio hθ hgH hcH (fun t ht => (hlim t ht).2.1)
    (B := 4) (fun t ht z => ((hlim t ht).2.2.2 z).trans (hR4 z)) (x₀ := p)
    (by rw [hp]; exact one_pos) hvH
  obtain ⟨s, hs, hlt⟩ := havr θ hθ H gH hK p θ hθ
  exact hlt.not_ge (hvH s hs)

/-- **Large volume bounds the curvature at bounded distance, for flows with a long past.** -/
theorem exists_scal_mul_sq_le_of_longFlow_of_mem_ball
    (havr : ∀ κ : ℝ, 0 < κ → HasZeroVolumeRatio 3 κ) {w : ℝ} (hw : 0 < w) {D : ℝ} (hD : 0 ≤ D)
    {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (b : ℝ),
      IsRicciFlowOn g (Icc (-b) 0) → IsComplete (g 0) →
      (∀ t ∈ Icc (-b) 0, HasNonnegSectionalCurvature (g t)) →
      (∀ y, ∀ t ∈ Icc (-b) 0, Global.scal (g t) y * (t + b) ≤ Global.scal (g 0) y * b) →
      ∀ (x : M) (r : ℝ), 0 < r → b₀ * r ^ 2 ≤ b →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) x r) →
        ∀ z ∈ ball (g 0) x (D * r), Global.scal (g 0) z * r ^ 2 ≤ C := by
  have h1D : (0 : ℝ) < 1 + D := by linarith
  obtain ⟨C, hC⟩ := exists_scal_mul_sq_le_of_longFlow.{u} havr (w := w / (1 + D) ^ 3)
    (by positivity) (b₀ := b₀ / (1 + D) ^ 2) (by positivity)
  refine ⟨C / (1 + D) ^ 2, ?_⟩
  intro M _ _ _ _ _ _ _ g b hflow hc hnn hharn x r hr hb hvol z hz
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g 0)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := ball_eq_metricBall (g := g 0) hd
  rw [hball, Metric.mem_ball] at hz
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by ring)) (hC M g b hflow hc hnn hharn z ((1 + D) * r)
    (by positivity) (le_trans (le_of_eq (by field_simp)) hb) ?_)
  rw [show w / (1 + D) ^ 3 * ((1 + D) * r) ^ 3 = w * r ^ 3 by rw [mul_pow]; field_simp]
  refine hvol.trans (measure_mono ?_)
  rw [hball, hball]
  exact Metric.ball_subset_ball' (by linarith [dist_comm z x])

end Riemannian.KappaSolutions
