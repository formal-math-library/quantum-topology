/-
Finite total curvature makes the earlier curvature small on far annuli.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Conformal
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceNoncompact.Harnack
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The curvature of far annuli at earlier times

On a surface flow with curvature growing in time, bounded by `A / d²` at time `0`, of finite
total curvature and with balls of area at least `θ s²` at time `0`, the curvature at time
`-δ r²` on the annulus `r / 4 ≤ d ≤ 2 r` is `o(r⁻²)`: by the Harnack inequality a point of larger
curvature would force a definite curvature mass in a ball far out.

* `Riemannian.KappaSolutions.exists_forall_scal_le_div_sq`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Filter MeasureTheory Set

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- Near a point of an annulus `r / 4 ≤ d` the curvature at time `0` controls the one at time
`-δ r²`. -/
theorem scal_mul_exp_le_of_dist_le
    (hg : IsRicciFlowOn g (Iic 0))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z)
    (hrate : ∀ t ≤ 0, ∀ z,
      0 ≤ Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z)
    (hgrad : ∀ t ≤ 0, ∀ z, Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) z ≤
      Global.scal (g t) z * (Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z))
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z)
    {p x z : M} {A δ r : ℝ} (hA : ∀ z, Global.scal (g 0) z * dist p z ^ 2 ≤ A) (hδ : 0 < δ)
    (hr : 0 < r) (hx : r / 4 ≤ dist p x) (hz : dist x z < r / 16) :
    Global.scal (g (-(δ * r ^ 2))) x * Real.exp (-(Real.exp (64 * A * δ) / (4 * 256 * δ))) ≤
      Global.scal (g 0) z := by
  set a := -(δ * r ^ 2) with ha
  have ha0 : a < 0 := by rw [ha]; exact neg_lt_zero.2 (by positivity)
  set L := Real.exp (32 * A * δ) with hL
  have hL2 : L ^ 2 = Real.exp (64 * A * δ) := by
    rw [hL, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hK : ∀ w ∈ Metric.ball x (r / 16), ∀ v : TangentSpace (𝓡 2) w,
      (g a).inner w v v ≤ L ^ 2 * (g 0).inner w v v := fun w hw v => by
    have hA0 : 0 ≤ A := (mul_nonneg (hR 0 le_rfl w) (sq_nonneg _)).trans (hA w)
    have hdw : r / 8 ≤ dist p w := by
      rw [Metric.mem_ball] at hw
      linarith [dist_triangle p w x]
    have hRw : Global.scal (g 0) w ≤ 64 * A / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hA w, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hdw 2) (hR 0 le_rfl w)]
    refine (hg.inner_le_exp_scal_mul ha0.le Icc_subset_Iic_self
      (fun u hu => (hmono u 0 hu.2 le_rfl w).trans hRw) v).trans (le_of_eq ?_)
    rw [hL2, ha]
    congr 2
    field_simp
    ring
  have hdist : (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) :=
        ⟨(g a).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 2) x z) < ENNReal.ofReal (L * (r / 16)) := by
    have hzb : z ∈ ball (g 0) x (r / 16) := by
      rw [ball_eq_metricBall hd, Metric.mem_ball, dist_comm]
      exact hz
    refine (riemannianEDist_le_mul_of_inner_le_on_ball (g 0) (g a) (Real.exp_pos _) (fun w hw =>
      hK w (by rwa [ball_eq_metricBall hd] at hw)) hzb).trans_lt ?_
    rw [hd, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (mul_lt_mul_of_pos_left hz (Real.exp_pos _))
  have h := hg.scal_mul_exp_le ha0 Icc_subset_Iic_self zero_le_one (fun t ht w v =>
      hg.inner_le_of_scal_nonneg ht.1 (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 ht.2))
        (fun u hu => hR u (hu.2.trans ht.2) w) v)
    (fun t ht => hR t ht.2) (fun t ht => hrate t ht.2)
    (fun t ht w => by rw [one_mul]; exact hgrad t ht.2 w) hdist
  refine le_trans (le_of_eq ?_) h
  congr 2
  rw [← hL2, ha]
  field_simp
  ring

/-- **The earlier curvature of far annuli is `o(r⁻²)`.** -/
theorem exists_forall_scal_le_div_sq [MeasurableSpace M] [BorelSpace M] [ProperSpace M]
    (hg : IsRicciFlowOn g (Iic 0))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hR : ∀ t ≤ 0, ∀ z, 0 ≤ Global.scal (g t) z)
    (hrate : ∀ t ≤ 0, ∀ z,
      0 ≤ Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z)
    (hgrad : ∀ t ≤ 0, ∀ z, Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) z ≤
      Global.scal (g t) z * (Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z))
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ z, Global.scal (g s) z ≤ Global.scal (g t) z)
    {p : M} {A θ δ ε : ℝ} (hA : ∀ z, Global.scal (g 0) z * dist p z ^ 2 ≤ A) (hθ : 0 < θ)
    (harea : ∀ (x : M) (s : ℝ), 0 < s →
      ENNReal.ofReal (θ * s ^ 2) ≤ Riemannian.volumeMeasure (g 0) (Metric.ball x s))
    (hint : Integrable (Global.scal (g 0)) (Riemannian.volumeMeasure (g 0)))
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ x, r / 4 ≤ dist p x →
      Global.scal (g (-(δ * r ^ 2))) x ≤ ε / r ^ 2 := by
  set μ := Riemannian.volumeMeasure (g 0)
  set η := Real.exp (-(Real.exp (64 * A * δ) / (4 * 256 * δ)))
  have hη : 0 < η := Real.exp_pos _
  -- the curvature mass far out is small
  have htail := tendsto_setIntegral_of_antitone (s := fun k : ℕ => {z : M | (k : ℝ) ≤ dist p z})
    (f := Global.scal (g 0)) (μ := μ)
    (fun k => measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable)
    (fun i j hij z (hz : (j : ℝ) ≤ dist p z) => show (i : ℝ) ≤ dist p z from
      (Nat.cast_le.2 hij).trans hz)
    ⟨0, hint.integrableOn⟩
  have hempty : ⋂ k : ℕ, {z : M | (k : ℝ) ≤ dist p z} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨k, hk⟩ := exists_nat_gt (dist p z)
      exact (mem_iInter.1 hz k).not_gt hk
  rw [hempty, setIntegral_empty] at htail
  obtain ⟨k, hk⟩ := (htail.eventually (eventually_lt_nhds
    (show (0 : ℝ) < ε * η * θ / 256 by positivity))).exists
  refine ⟨8 * k + 1, fun r hr x hx => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  set B := Metric.ball x (r / 16)
  have hBfin : μ B ≠ ⊤ := ne_top_of_le_ne_top
    (volumeMeasure_compact_lt_top (g 0) (isCompact_closedBall x (r / 16))).ne
    (measure_mono Metric.ball_subset_closedBall)
  have hvol : θ * (r / 16) ^ 2 ≤ μ.real B :=
    (ENNReal.ofReal_le_iff_le_toReal hBfin).1 (harea x _ (by positivity))
  have hsub : B ⊆ {z : M | (k : ℝ) ≤ dist p z} := fun z hz => by
    rw [Metric.mem_ball] at hz
    show (k : ℝ) ≤ dist p z
    linarith [dist_triangle p z x]
  have hlow : Global.scal (g (-(δ * r ^ 2))) x * η * μ.real B ≤
      ∫ z in B, Global.scal (g 0) z ∂μ := by
    rw [show Global.scal (g (-(δ * r ^ 2))) x * η * μ.real B =
        ∫ _ in B, Global.scal (g (-(δ * r ^ 2))) x * η ∂μ by
      rw [setIntegral_const, smul_eq_mul]; ring]
    exact setIntegral_mono_on (integrableOn_const hBfin) hint.integrableOn
      Metric.isOpen_ball.measurableSet
      fun z hz => scal_mul_exp_le_of_dist_le hg hd hR hrate hgrad hmono hA hδ hr0 hx
        (by rw [dist_comm]; exact Metric.mem_ball.1 hz)
  have hup : ∫ z in B, Global.scal (g 0) z ∂μ ≤ ∫ z in {z : M | (k : ℝ) ≤ dist p z},
      Global.scal (g 0) z ∂μ :=
    setIntegral_mono_set hint.integrableOn (ae_of_all _ (hR 0 le_rfl)) (ae_of_all _ hsub)
  have hRa : 0 ≤ Global.scal (g (-(δ * r ^ 2))) x :=
    hR _ (neg_nonpos.2 (by positivity)) x
  rw [le_div_iff₀ (by positivity)]
  have h1 := (mul_le_mul_of_nonneg_left hvol (mul_nonneg hRa hη.le)).trans
    ((hlow.trans hup).trans hk.le)
  refine le_of_mul_le_mul_left ?_ (show 0 < η * θ / 256 by positivity)
  linarith

end Riemannian.KappaSolutions
