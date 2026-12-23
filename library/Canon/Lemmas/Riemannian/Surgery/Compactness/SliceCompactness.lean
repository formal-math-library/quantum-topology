/-
Compactness of pointed metrics, through embeddings.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitEmbeddings
import Canon.Lemmas.Riemannian.Surgery.Compactness.Noncollapsed
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Compactness of pointed metrics

Metrics with bounded curvature and derivatives at bounded distance from base points, non-collapsed
there, have a subsequence converging through embeddings to a complete metric on a connected
manifold. For flows this is the convergence at a single time; no flow is asked for.

* `Riemannian.exists_limitSlice_of_uniformCharts`: from uniform charts.
* `Riemannian.exists_limitSlice`: from curvature bounds and non-collapsing.
-/

open Filter Set Bundle Topology
open scoped ContDiff Manifold ENNReal
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (Space n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : M i => TangentSpace (𝓡 n) y)}
  {x : ∀ i, M i}

/-- **Compactness of pointed metrics**, from uniform charts. The distance of the limit space is
that of the limit metric. -/
theorem exists_limitSlice_of_uniformCharts
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) := ⟨(g i).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    {ρ : ℕ → ℝ} {χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i)}
    (hρ : ∀ m, 0 < ρ m) (hχ : ∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i))
    (hcentre : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hlow : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ v,
        4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i).inner (χ i p).symm y v v)
    (hgb : ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
        ‖iteratedFDeriv ℝ k (chartMetric (g i).inner (χ i p).symm) y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (gH : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : H => TangentSpace (𝓡 n) y))
      (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ ProperSpace H ∧ ConnectedSpace H ∧ IsComplete gH ∧
      (letI : RiemannianBundle (fun y : H => TangentSpace (𝓡 n) y) := ⟨gH.toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop (fun i => g (φ i)) (fun i => x (φ i)) gH p F := by
  have hseg : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ y' ∈ Metric.ball (0 : Space n) (ρ m), ∀ b > 0,
        (∀ w ∈ segment ℝ y y', chartMetric (g i).inner (χ i p).symm w (y' - y) (y' - y) ≤ b ^ 2) →
          dist (χ i p y) (χ i p y') ≤ b := fun m =>
    (hcentre m).mono fun i hi p hp y hy y' hy' b hb h =>
      (ENNReal.ofReal_le_ofReal_iff hb.le).1 <| (hdist i _ _).trans_le <|
        riemannianEDist_le_of_chartMetric_segment (g i) (hχ i p) hb.le
          (((convex_ball (0 : Space n) (ρ m)).segment_subset hy hy').trans (hi p hp).1) h
  have hinner : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m, ∀ y s, 0 < s →
      Metric.closedBall y s ⊆ Metric.ball (0 : Space n) (ρ m) →
        Metric.ball (χ i p y) (s / 2) ⊆ χ i p '' Metric.closedBall y s := fun m =>
    ((hcentre m).and (hlow m)).mono fun i hi p hp y s hs hsub q hq => by
      refine mem_image_closedBall_of_riemannianEDist_lt (g i) (hχ i p) hs
        (hsub.trans (hi.1 p hp).1) (fun w hw => hi.2 p hp w (hsub hw)) ?_
      rw [← hdist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_comm]
      exact hq
  have hlen : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
      ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ :=
    fun i y R δ hR hδ h => exists_dist_le_of_dist_le_add (g i) (hdist i) hR hδ h
  obtain ⟨κ, _, o, L, c, φ, H, iH, _, _, gH, P, ho, hc, hφ, hproper, hcomplete, hP, hcov, hG,
      htrans, hdlim, hne⟩ := LimitSpace.exists_pointedLimit_of_uniformCharts
    (g := fun i p => chartMetric (g i).inner (χ i p).symm) hρ
    (fun m => (hcentre m).mono fun i hi p hp => ⟨(hi p hp).1, (hi p hp).2,
      have h := isMetricOn_chartMetric_of_smooth (g i) (contMDiffOn_of_mem_maximalAtlas (hχ i p))
        (contMDiffOn_symm_of_mem_maximalAtlas (hχ i p))
      ⟨Metric.isOpen_ball, h.contDiffOn.mono (hi p hp).1, h.symm,
        fun y hy => h.pos y ((hi p hp).1 hy)⟩⟩)
    hgb (fun m => ⟨4⁻¹, by norm_num, hlow m⟩) hseg hinner hlen
    (fun m m' => (hcentre m).mono fun i hi p hp q _ y hy hyq _ =>
      pullsBackNear_transition (g i) (hχ i p) (hχ i q) ((hi p hp).1 hy) hyq)
  have hev : ∀ a, ∀ᶠ i in atTop, Metric.ball 0 (ρ (L a)) ⊆ (χ (φ i) (c (φ i) a)).source ∧
      χ (φ i) (c (φ i) a) 0 = c (φ i) a := fun a =>
    (hφ.tendsto_atTop.eventually (hcentre (L a))).mono fun i hi => hi _ (hc _ a)
  have h0 : (0 : Space n) ∈ (P o).source := (hP o).1.ge (Metric.mem_ball_self (hρ _))
  have : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace (Space n) H
  have hpre : PreconnectedSpace H := LimitSpace.preconnectedSpace_of_tendsto_dist
    (X := fun i => M (φ i)) (x := fun i => x (φ i)) (q := fun i a => χ (φ i) (c (φ i) a)) hcov h0
    ((hev o).mono fun i hi => hi.2.trans (ho _))
    (fun a b y hy y' hy' => hdlim a b y ((hP a).1.le hy) y' ((hP b).1.le hy'))
    (fun a z hz => by
      obtain ⟨r, hr, hrB⟩ :=
        Metric.nhds_basis_ball.mem_iff.1 (Metric.isOpen_ball.mem_nhds ((hP a).1.le hz))
      obtain ⟨C, hC⟩ := hgb (L a) 0
      refine ⟨r, hr, √|C| + 1, ?_⟩
      filter_upwards [hφ.tendsto_atTop.eventually hC, hφ.tendsto_atTop.eventually (hseg (L a))]
        with i h1 h2 y hy y' hy'
      exact LimitSpace.dist_le_of_segment_bound (fun w hw => by
          simpa only [norm_iteratedFDeriv_zero] using h1 _ (hc _ a) w
            ((convex_ball (0 : Space n) (ρ (L a))).segment_subset (hrB hy) (hrB hy') hw))
        (h2 _ (hc _ a) y (hrB hy) y' (hrB hy')))
    (fun a z hz s hs hsub => ⟨s / 2, half_pos hs,
      (hφ.tendsto_atTop.eventually (hinner (L a))).mono fun i hi =>
        hi _ (hc _ a) z s hs (hsub.trans (hP a).1.le)⟩)
    fun i => hlen (φ i)
  have hconn : ConnectedSpace H := { toPreconnectedSpace := hpre, toNonempty := ⟨P o 0⟩ }
  -- the constant families at the single time zero
  obtain ⟨F, hF, -, -⟩ := exists_limitEmbeddings (g := fun _ : ℝ => gH) (I := {0})
    (gM := fun i _ => g (φ i)) (e := fun a => (P a).symm)
    (ψ := fun i a => χ (φ i) (c (φ i) a)) (x := fun i => x (φ i))
    (fun a => IsManifold.subset_maximalAtlas (hP a).2) hcov (fun i a => hχ _ _)
    (fun b z hz => by
      filter_upwards [prod_mem_prod (hev b) (Metric.isOpen_ball.mem_nhds ((hP b).1.le hz))]
        with q hq
      exact hq.1.1 hq.2)
    (fun a b y hya hyb => htrans b a _ ((hP b).1.le ((P b).map_target hyb))
      (by rwa [(P b).right_inv hyb]))
    (fun a b z hz z' hz' h => hne a b z ((hP a).1.le hz) z' ((hP b).1.le hz') h)
    (fun a _ _ z hz => TendstoNear.comp_tendsto (hG a z ((hP a).1.le hz)) tendsto_fst
      (Eventually.of_forall fun _ => rfl))
    (fun y _ _ => SmoothConvergence.tendstoNear_const
      (chartAt (Space n) y).open_target ((chartAt (Space n) y).map_source (mem_chart_source _ y))
      (isMetricOn_chartMetric gH (chart_mem_atlas _ y)).contDiffOn)
    (o := o) (p := P o 0) ((P o).map_source h0)
    (by
      filter_upwards [hev o] with i hi
      rw [show (P o).symm (P o 0) = 0 from (P o).left_inv h0]
      exact hi.2.trans (ho _))
  -- the distance of the limit metric
  obtain ⟨mH, hmH, hdH⟩ := exists_metricSpace gH
  let m' : MetricSpace H :=
    @MetricSpace.replaceTopology H iH.toUniformSpace.toTopologicalSpace mH hmH.symm
  exact ⟨φ, H, m', inferInstance, inferInstance, gH, P o 0, F, hφ,
    properSpace_of_isComplete gH hcomplete hdH, hconn, hcomplete, hdH, hF 0 rfl hcomplete⟩

variable [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- **Compactness of non-collapsed pointed metrics.** Compact balls, bounds on all derivatives of
the curvature at bounded distance and a lower bound on the volumes of small balls give a
subsequence converging to a complete metric on a connected manifold. -/
theorem exists_limitSlice
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) := ⟨(g i).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    (hcompact : ∀ m : ℕ, ∀ᶠ i in atTop, ∃ K, IsCompact K ∧ ball (g i) (x i) m ⊆ K)
    (hcurv : ∀ m k : ℕ, ∃ C, ∀ᶠ i in atTop, ∀ y ∈ ball (g i) (x i) m,
      Global.derivSq (g i) k y ≤ C)
    (hvol : ∀ m : ℕ, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∃ v > 0, ∀ᶠ i in atTop,
      ∀ p ∈ ball (g i) (x i) m,
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i) (ball (g i) p s)) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (gH : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : H => TangentSpace (𝓡 n) y))
      (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ ProperSpace H ∧ ConnectedSpace H ∧ IsComplete gH ∧
      (letI : RiemannianBundle (fun y : H => TangentSpace (𝓡 n) y) := ⟨gH.toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop (fun i => g (φ i)) (fun i => x (φ i)) gH p F := by
  obtain ⟨ρ, χ, hρ, hχ, hcentre, hlow, hgb⟩ :=
    exists_uniformCharts_of_derivSq_le hcompact hcurv hvol
  simp only [← metricBall_eq_ball (hdist _)] at hcentre hlow hgb
  exact exists_limitSlice_of_uniformCharts hdist hρ hχ hcentre hlow hgb

end Riemannian
