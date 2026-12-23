/-
Points of large curvature in large volume do not exist.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBackVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BlowUpFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.RescaledFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AncientLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.VolumeBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfVolumeRatio
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatioZero

/-!
# No blow-up points of large volume

Blow-up points with the volume ratio `v` at all scales up to sizes `A → ∞` give flows on larger
and larger balls and longer and longer times with `R = 1` at the centre, `R ≤ 8` and almost
nonnegative curvature.  Their limit is a kappa solution of positive asymptotic volume ratio, and
there is none.

* `Riemannian.Surgery.derivSq_zero_le_of_sectionalCurvature`: `sec ≥ -1` and `R ≤ 8` bound `|Rm|`.
* `Riemannian.Surgery.exists_not_isBlowUpPoint`: for large `A` there is no blow-up point.

Route: compactness of flows on balls, recognition of a kappa solution by its volume ratio.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory
open TopologicalSpace (Opens)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

section Bounds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)} {x : M}

/-- Where `sec ≥ -1` and `R ≤ 8`, `|Rm|² ≤ 3600`. -/
theorem derivSq_zero_le_of_sectionalCurvature
    (hK : ∀ a b : Space 3, LinearIndependent ℝ ![a, b] →
      -1 ≤ sectionalCurvature (Global.chartG g x) (Global.chartPt x) a b)
    (hR : Global.scal g x ≤ 8) : Global.derivSq g 0 x ≤ 3600 := by
  have hm := Global.isMetricOn_chartG g x
  have hp := Global.chartPt_mem (n := 3) x
  have hX : ∀ w, w ≠ 0 → HamiltonIvey.defect (Global.chartG g x) (Global.chartPt x) w ≤ 2 :=
    fun w hw => ((HamiltonIvey.forall_le_sectionalCurvature_iff hm hp).1 hK w hw).trans_eq
      (by norm_num)
  have h1 := HamiltonIvey.scal_ge_of_defect_le hm hp hX
  have h2 := HamiltonIvey.curvatureNormSq_le_of_defect_le hm hp zero_le_two hX
  rw [Coord.curvatureNormSq_eq_derivSq_zero hm hp] at h2
  have h3 : |Coord.scal (Global.chartG g x) (Global.chartPt x)| ≤ 8 :=
    abs_le.2 ⟨by linarith, hR⟩
  refine h2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show _ ≤ (10 : ℝ) by linarith) 2) (by norm_num)).trans (by norm_num))

end Bounds

/-- **No blow-up points of large volume**, as no kappa solution has positive asymptotic volume
ratio. -/
theorem exists_not_isBlowUpPoint {v : ℝ} (hv : 0 < v) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), H.IsBubblingOff P →
      ∀ t ∈ Icc S.start S.finish, ∀ y Q, 0 < Q → ¬ IsBlowUpPoint H v A t y Q := by
  by_contra! hcon
  choose P S H hH t ht y Q hQ hb using fun i : ℕ => hcon ((i : ℝ) + 1) i.cast_add_one_pos
  choose U x G hU hx hG hiso hx1 hcurv using fun i =>
    (hb i).exists_flow (hH i) (ht i) i.cast_add_one_pos (hQ i)
  let _ : ∀ i, MeasurableSpace (S i).space.carrier := fun i => borel _
  have _ : ∀ i, BorelSpace (S i).space.carrier := fun i => ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (U i) := fun i => borel _
  have _ : ∀ i, BorelSpace (U i) := fun i => ⟨rfl⟩
  -- the balls as metric spaces
  set ĝ := fun i => scaleMetric ((S i).metric (t i)) (Q i)
  have _ : ∀ i, PreconnectedSpace (U i) := fun i =>
    Subtype.preconnectedSpace (by rw [hU]; exact isPreconnected_ball _ _ _)
  choose m hm hd using fun i => exists_metricSpace (G i 0)
  let _ : ∀ i, MetricSpace (U i) := fun i => (m i).replaceTopology (hm i).symm
  have hball : ∀ i p r, ball (G i 0) p r = Metric.ball p r := fun i =>
    ball_eq_metricBall (g := G i 0) (hd i)
  let Φ := fun i => (U i).openPartialHomeomorphSubtypeCoe ⟨x i⟩
  have hΦ : ∀ i, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ i) (Φ i).source := fun i =>
    contMDiff_subtype_val.contMDiffOn
  have hΦiso : ∀ i, ∀ z ∈ (Φ i).source, ∀ a : TangentSpace (𝓡 3) z,
      Global.comapForm (ĝ i) (Φ i) z a a = (G i 0).inner z a a := fun i z _ a => hiso i z a a
  -- points near the centre in the ball are so in the last stage
  have hdist : ∀ i (p q : U i) (r : ℝ), dist p q < r → (q : (S i).space.carrier) ∈
      ball (ĝ i) p r := fun i p q r hpq => by
    refine (riemannianEDist_map_le (g := G i 0) (h := ĝ i) (Φ := Φ i) (p := p)
      (R := ENNReal.ofReal r) (hΦ i) zero_le_one
      (fun z hz a => by rw [one_pow, one_mul, hΦiso i z hz a]) (fun _ _ => mem_univ _)
      ?_).trans_lt ?_
    · rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hpq)).2 hpq
    · rw [ENNReal.ofReal_one, one_mul, hd]
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hpq)).2 hpq
  have hcpt : ∀ i (p : U i) (r : ℝ), dist (x i) p + r < (i : ℝ) + 1 →
      IsCompact (Metric.closedBall p r) := fun i p r hr => by
    obtain ⟨R, hR1, hR2⟩ := exists_between hr
    let _ : RiemannianBundle (fun z : (S i).space.carrier => TangentSpace (𝓡 3) z) :=
      ⟨(ĝ i).toRiemannianMetric⟩
    set K := {z : (S i).space.carrier |
      Manifold.riemannianEDist (𝓡 3) (y i) z ≤ ENNReal.ofReal R}
    have hK : IsCompact K := isCompact_setOf_riemannianEDist_le (ĝ i)
      (IsComplete.of_compactSpace (ĝ i)) (y i) R
    have hKU : K ⊆ U i := fun z hz => by
      rw [hU]
      exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff i.cast_add_one_pos).2 hR2)
    refine IsCompact.of_isClosed_subset
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by
        rw [Subtype.range_coe]; exact hKU)) Metric.isClosed_closedBall fun q hq => ?_
    have h := hdist i (x i) q R ((dist_triangle _ p q).trans_lt (lt_of_le_of_lt
      (add_le_add le_rfl (by rw [dist_comm]; exact hq)) hR1))
    rw [hx] at h
    exact (show Manifold.riemannianEDist (𝓡 3) (y i) (q : (S i).space.carrier) <
      ENNReal.ofReal R from h).le
  -- small balls are large
  have hvol : ∀ i (p : U i) (s : ℝ), 0 < s → dist (x i) p + s < (i : ℝ) + 1 →
      ENNReal.ofReal (v * (s / 2) ^ 3) ≤ Riemannian.volumeMeasure (G i 0) (ball (G i 0) p s) :=
    fun i p s hs hps => by
    have hcb : ball (G i 0) p (s / 2) ⊆ Metric.closedBall p (s / 2) :=
      (hball i p _).trans_subset Metric.ball_subset_closedBall
    have hle := volumeMeasure_ball_le_mul (g := G i 0) (h := ĝ i) (p := p) (hΦ i) one_pos
      zero_le_one (fun z hz a => by rw [one_pow, one_mul, hΦiso i z hz a])
      (fun z hz a => by rw [one_pow, one_mul, hΦiso i z hz a])
      (hcpt i p (s / 2) (by linarith)) (subset_univ _) (r := s / 2) hcb
    rw [ENNReal.ofReal_one, one_pow, one_mul, one_mul] at hle
    refine le_trans ?_ (hle.trans (measure_mono ((Metric.closedBall_subset_ball
      (half_lt_self hs)).trans (hball i p s).ge)))
    have hsq : 0 < √(Q i) := Real.sqrt_pos.2 (hQ i)
    have hp : (p : (S i).space.carrier) ∈
        ball ((S i).metric (t i)) (y i) (((i : ℝ) + 1) / √(Q i)) := by
      have h1 : (p : (S i).space.carrier) ∈ ball (ĝ i) (y i) ((i : ℝ) + 1) := by
        rw [← hU]
        exact p.2
      rwa [show (i : ℝ) + 1 = √(Q i) * (((i : ℝ) + 1) / √(Q i)) by field_simp,
        ball_scaleMetric (hQ i)] at h1
    have hc := (hb i).2.2 p hp (s / 2 / √(Q i)) ⟨by positivity,
      div_le_div_of_nonneg_right (by linarith [dist_nonneg (x := x i) (y := p)]) hsq.le⟩
    show _ ≤ Riemannian.volumeMeasure (ĝ i) (ball (ĝ i) (p : (S i).space.carrier) (s / 2))
    rw [show ball (ĝ i) (p : (S i).space.carrier) (s / 2) =
        ball ((S i).metric (t i)) p (s / 2 / √(Q i)) by
      conv_lhs => rw [show s / 2 = √(Q i) * (s / 2 / √(Q i)) by field_simp]
      exact ball_scaleMetric (hQ i) _ _, volumeMeasure_scaleMetric (hQ i), Measure.smul_apply,
      smul_eq_mul,
      show v * (s / 2) ^ 3 = √(Q i) ^ 3 * (v * (s / 2 / √(Q i)) ^ 3) by field_simp,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
  -- the limit flow
  have hA : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hwin : ∀ {b : ℝ}, ∀ᶠ i : ℕ in atTop, ∀ u ∈ Icc b 0, u ∈ Icc (-((i : ℝ) + 1) ^ 2) 0 :=
    fun {b} => (hA.eventually_ge_atTop (-b)).mono fun i hi u hu =>
      ⟨by nlinarith [hu.1, i.cast_add_one_pos (α := ℝ)], hu.2⟩
  have hlow : ∀ i : ℕ, ((i : ℝ) + 1)⁻¹ ≤ 1 := fun i => inv_le_one_of_one_le₀ (by simp)
  obtain ⟨φ, K, iK, iC, iM, gH, p, F, hφ, -, hconn, hgH, hc0, hlim, -, hclose⟩ :=
    exists_limitFlow_of_noncollapsed (g := G) (x := x) (I := Iic 0) (t₀ := 0) ordConnected_Iic
      (fun t ht => ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩) (mem_Iic.2 le_rfl)
      (fun b T hbT hsub => hwin.mono fun i hi => (hG i).mono
        (fun u hu => hi u ⟨hu.1, hsub hu⟩) ordConnected_Icc
        (nontrivial_of_lt (left_mem_Icc.2 hbT.le) (right_mem_Icc.2 hbT.le) hbT))
      (fun i a c => (hd i a c).symm)
      (fun k b T _ hsub => ⟨3600, ((hA.eventually_gt_atTop (k : ℝ)).and hwin).mono
        fun i hi => ⟨Metric.closedBall (x i) k, hcpt i (x i) k (by
          rw [dist_self, zero_add]
          exact hi.1), (hball i _ _).trans_subset Metric.ball_subset_closedBall, fun u hu z _ => by
          obtain ⟨h1, h2⟩ := hcurv i u (hi.2 u ⟨hu.1, hsub hu⟩) z
          exact derivSq_zero_le_of_sectionalCurvature
            (fun a b hab => (neg_le_neg (hlow i)).trans (h2 a b hab)) h1⟩⟩)
      (fun k => ⟨1, one_pos, fun s hs => ⟨v * (s / 2) ^ 3, by have := hs.1; positivity,
        (hA.eventually_gt_atTop ((k : ℝ) + 1)).mono fun i hi q hq => hvol i q s hs.1 (by
          rw [hball, Metric.mem_ball, dist_comm] at hq
          linarith [hs.2])⟩⟩)
  -- the metrics grow backwards in the limit
  have hconv : ∀ u ≤ 0, ∀ (z : K) (a : TangentSpace (𝓡 3) z),
      Tendsto (fun i => Global.comapForm (G (φ i) u) (F i) z a a) atTop
        (𝓝 ((gH u).inner z a a)) := by
    intro u hu z a
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have h0 : 0 ≤ (gH u).inner z a a := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact ((gH u).pos z a ha).le
    filter_upwards [hclose {z} isCompact_singleton u u (by simpa using hu)
      (η / ((gH u).inner z a a + 1)) (by positivity)] with i hi
    refine lt_of_le_of_lt (hi u (by simp) z rfl a) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hcomplete : ∀ u ≤ 0, IsComplete (gH u) := fun u hu =>
    hc0.of_le fun z a => by
      have he : Tendsto (fun i => Real.exp (2 * (2 * ((φ i : ℝ) + 1)⁻¹) * (0 - u))) atTop
          (𝓝 1) := by
        have h1 : Tendsto (fun i => 2 * (2 * ((φ i : ℝ) + 1)⁻¹) * (0 - u)) atTop
            (𝓝 (2 * (2 * 0) * (0 - u))) :=
          (((tendsto_inv_atTop_zero.comp (hA.comp hφ.tendsto_atTop)).const_mul 2).const_mul
            2).mul_const _
        rw [mul_zero, mul_zero, zero_mul] at h1
        exact (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp h1
      have h2 := he.mul (hconv u hu z a)
      rw [one_mul] at h2
      refine le_of_tendsto_of_tendsto (hconv 0 le_rfl z a) h2 ?_
      rcases hu.eq_or_lt with rfl | hlt
      · exact Eventually.of_forall fun i => by simp
      filter_upwards [hφ.tendsto_atTop.eventually hwin] with i hi
      exact IsRicciFlowOn.inner_le_exp_mul_of_neg_le
        ((hG (φ i)).mono hi ordConnected_Icc
          (nontrivial_of_lt (left_mem_Icc.2 hu) (right_mem_Icc.2 hu) hlt)) hu
        fun r hr => neg_mul_le_ricciTensor_of_sectionalCurvature ((hcurv _ r (hi r hr) _).2) _
  have hlim' := fun u (hu : u ≤ 0) => hlim u hu (hcomplete u hu)
  have hnn : ∀ u ≤ 0, KappaSolutions.HasNonnegSectionalCurvature (gH u) := fun u hu =>
    (hlim' u hu).hasNonnegSectionalCurvature_of_eventually fun ε hε => by
      filter_upwards [hφ.tendsto_atTop.eventually hwin,
        (hA.comp hφ.tendsto_atTop).eventually_ge_atTop ε⁻¹] with i hi hi' z a b hab
      exact (neg_le_neg (inv_le_of_inv_le₀ hε hi')).trans
        ((hcurv _ u (hi u ⟨le_rfl, hu⟩) z).2 a b hab)
  have hR : ∀ u ≤ 0, ∀ z, Global.scal (gH u) z ≤ 8 := fun u hu z =>
    le_of_tendsto ((hlim' u hu).tendsto_scal z) ((hφ.tendsto_atTop.eventually hwin).mono
      fun i hi => (hcurv _ u (hi u ⟨le_rfl, hu⟩) _).1)
  have hF := hlim' 0 le_rfl
  have hp : Global.scal (gH 0) p = 1 := tendsto_nhds_unique (hF.tendsto_scal p)
    (tendsto_const_nhds.congr' (hF.base.mono fun i hi => by
      show 1 = Global.scal (G (φ i) 0) (F i p)
      rw [hi, hx1]))
  obtain ⟨mK, hmK, hdK⟩ := exists_metricSpace (gH 0)
  let _ : MetricSpace K :=
    @MetricSpace.replaceTopology K iK.toUniformSpace.toTopologicalSpace mK hmK.symm
  have := properSpace_of_isComplete (gH 0) hc0 hdK
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  set θ := v / 4096 with hθdef
  have hθ : 0 < θ := by positivity
  have hbig : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (θ * r ^ 3) ≤ Riemannian.volumeMeasure (gH 0) (ball (gH 0) p r) := by
    intro r hr
    have h := hF.ofReal_le_volumeMeasure hdK (s := r / 4) (v := v * (r / 4 / 2) ^ 3)
      (((hA.comp hφ.tendsto_atTop).eventually_gt_atTop (r / 4)).mono fun i hi =>
        hvol (φ i) (x (φ i)) (r / 4) (by linarith) (by simpa [dist_self] using hi))
    rw [← ENNReal.ofReal_pow zero_le_two,
      show v * (r / 4 / 2) ^ 3 = 2 ^ 3 * (θ * r ^ 3) by rw [hθdef]; ring,
      ENNReal.ofReal_mul (by norm_num)] at h
    refine ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      ENNReal.ofReal_ne_top).1 h).trans (measure_mono ?_)
    rw [ball_eq_metricBall hdK]
    exact Metric.closedBall_subset_ball (by linarith)
  obtain ⟨r, hr, hlt⟩ := KappaSolutions.hasZeroVolumeRatio_three K gH (KappaSolutions.IsKappaSolution.of_volumeRatio hθ hgH
    hc0 hnn hR (x₀ := p) (hp ▸ one_pos) hbig) p θ hθ
  exact (hbig r hr).not_gt hlt

end Riemannian.Surgery
