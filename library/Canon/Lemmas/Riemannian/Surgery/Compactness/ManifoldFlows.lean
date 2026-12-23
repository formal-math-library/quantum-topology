/-
Compactness of pointed Ricci flows on manifolds with uniform charts at one time.
-/
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Global.SmoothChart
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedFlowLimit
import Canon.Lemmas.Riemannian.Tensor.RicciDeriv

/-!
# Compactness of pointed Ricci flows on manifolds

Ricci flows `g i` on manifolds `M i`, which may be open pieces of larger ones, are defined
eventually on every closed subinterval of an interval `I`.  At one time `t₀` the distance of
`M i` is that of `g i t₀` and every point of the ball of radius `m` about the base point `x i` is
the centre of a parametrisation by the coordinate ball of radius `ρ m` in which the coefficients
are at least a quarter of the Euclidean ones and bounded with all derivatives.  If on these balls
and on closed subintervals of `I` every `|∇^k Rm|²` is eventually bounded, a subsequence
converges to a Ricci flow on `I` on a connected manifold, complete at the time `t₀`.

## Main results

* `Riemannian.exists_pointedFlowLimit_of_uniformCharts`: the limit of flows in uniform charts.
* `Riemannian.exists_pointedFlowLimit_of_ricciFlows`: the limit of Ricci flows on manifolds.
-/

open Filter Set Metric Bundle Topology
open scoped ContDiff Manifold ENNReal
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space Form IsFlowOn compSq covIter ricComp)

variable {n : ℕ} {I : Set ℝ} {t₀ : ℝ}

/-- A flow in coordinates restricted to a smaller open set. -/
theorem Coord.IsFlowOn.restrict {G : ℝ → Space n → Form n} {J : Set ℝ} {U V : Set (Space n)}
    (h : IsFlowOn G J U) (hV : IsOpen V) (hVU : V ⊆ U) : IsFlowOn G J V where
  isMetricOn t := ⟨hV, (h.isMetricOn t).contDiffOn.mono hVU, (h.isMetricOn t).symm,
    fun y hy => (h.isMetricOn t).pos y (hVU hy)⟩
  contDiffOn := h.contDiffOn.mono (prod_mono_right hVU)
  hasDerivWithinAt t ht y hy i j := h.hasDerivWithinAt t ht y (hVU hy) i j

section Charts

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {x : ∀ i, X i}
  {χ : ∀ i, X i → OpenPartialHomeomorph (Space n) (X i)}
  {G : ∀ i, X i → ℝ → Space n → Form n} {ρ : ℕ → ℝ}

/-- **Compactness of pointed flows in uniform charts.** -/
theorem exists_pointedFlowLimit_of_uniformCharts (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (ht₀ : t₀ ∈ I) (hρ : ∀ m, 0 < ρ m)
    (hchart : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hflow : ∀ (m : ℕ) b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      IsFlowOn (G i p) (Icc b T) (Metric.ball 0 (ρ m)))
    (hgb : ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ‖iteratedFDeriv ℝ k (G i p t₀) y‖ ≤ C)
    (hell : ∀ m : ℕ, ∃ c > 0, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ v, c * ‖v‖ ^ 2 ≤ G i p t₀ y v v)
    (hR : ∀ (m : ℕ) b T, Icc b T ⊆ I → ∀ k, ∃ C, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ t ∈ Icc b T, ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
        compSq (G i p t) (covIter (G i p t) k (ricComp (G i p t))) y ≤ C)
    (hseg : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ y' ∈ Metric.ball (0 : Space n) (ρ m), ∀ b > 0,
        (∀ w ∈ segment ℝ y y', G i p t₀ w (y' - y) (y' - y) ≤ b ^ 2) →
          dist (χ i p y) (χ i p y') ≤ b)
    (hinner : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m, ∀ y s, 0 < s →
      closedBall y s ⊆ Metric.ball (0 : Space n) (ρ m) →
        Metric.ball (χ i p y) (s / 2) ⊆ χ i p '' closedBall y s)
    (hlength : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
      ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ)
    (hiso : ∀ (m m' : ℕ) b T, Icc b T ⊆ I → ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ q ∈ Metric.ball (x i) m', ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
        χ i p y ∈ (χ i q).target → (χ i q).symm (χ i p y) ∈ Metric.ball (0 : Space n) (ρ m') →
          ContDiffAt ℝ ∞ ((χ i q).symm ∘ χ i p) y ∧
            ∀ t ∈ Icc b T, PullsBackNear (G i p t) (G i q t) ((χ i q).symm ∘ χ i p) y) :
    ∃ (κ : Type) (_ : Countable κ) (o : κ) (L : κ → ℕ) (c : ∀ i, κ → X i)
      (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun x : H => TangentSpace (𝓡 n) x))
      (P : κ → OpenPartialHomeomorph (Space n) H),
      (∀ i, c i o = x i) ∧ (∀ i a, c i a ∈ Metric.ball (x i) (L a)) ∧
      StrictMono φ ∧ ProperSpace H ∧ IsRicciFlowOn g I ∧ IsComplete (g t₀) ∧
      (∀ a, (P a).source = Metric.ball 0 (ρ (L a)) ∧ (P a).symm ∈ atlas (Space n) H) ∧
      (⋃ a, (P a).target) = univ ∧
      (∀ a b T, b < T → Icc b T ⊆ I → ∀ K ⊆ Metric.ball (0 : Space n) (ρ (L a)), IsCompact K →
        ∀ l, TendstoUniformlyOn
          (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) (c (φ k) a) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (chartMetric (g p.1).inner (P a).symm) p.2) atTop
          (Icc b T ×ˢ K)) ∧
      (∀ a, ∀ t ∈ I, ∀ y ∈ Metric.ball (0 : Space n) (ρ (L a)),
        TendstoNear atTop (fun i => G (φ i) (c (φ i) a) t)
          (chartMetric (g t).inner (P a).symm) y) ∧
      (∀ a b, ∀ z ∈ Metric.ball (0 : Space n) (ρ (L a)), P a z ∈ (P b).target →
        (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z,
          χ (φ q.1) (c (φ q.1) a) q.2 ∈ (χ (φ q.1) (c (φ q.1) b)).target) ∧
        TendstoNear atTop
          (fun i y => (χ (φ i) (c (φ i) b)).symm (χ (φ i) (c (φ i) a) y))
          ((P b).symm ∘ P a) z) ∧
      (∀ a b, ∀ y ∈ Metric.ball (0 : Space n) (ρ (L a)),
        ∀ y' ∈ Metric.ball (0 : Space n) (ρ (L b)),
          Tendsto (fun i => dist (χ (φ i) (c (φ i) a) y) (χ (φ i) (c (φ i) b) y')) atTop
            (𝓝 (dist (P a y) (P b y')))) ∧
      ∀ a b, ∀ z ∈ Metric.ball (0 : Space n) (ρ (L a)),
        ∀ z' ∈ Metric.ball (0 : Space n) (ρ (L b)), P a z ≠ P b z' →
          ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (z, z'),
            χ (φ p.1) (c (φ p.1) a) p.2.1 ≠ χ (φ p.1) (c (φ p.1) b) p.2.2 := by
  obtain ⟨κ, _, o, L, c, ho, hc, hsrc, hbd, hball, hsep, hcov⟩ :=
    LimitSpace.exists_chart_net (g := fun i p => G i p t₀) hρ hchart
      (fun m => (hgb m 0).imp fun C hC => hC.mono fun i hi p hp y hy => by
        simpa only [norm_iteratedFDeriv_zero] using hi p hp y hy)
      hseg hinner hlength
  obtain ⟨φ, H, i₁, i₂, i₃, g, P, hout⟩ := exists_pointedFlowLimit
    (B := fun a : κ => Metric.ball (0 : Space n) (ρ (L a))) (ψ := fun i a => χ i (c i a))
    (G := fun i a => G i (c i a)) hI hI' ht₀ (fun a => Metric.isOpen_ball)
    ⟨o, 0, Metric.mem_ball_self (hρ _)⟩ hsrc
    (fun a b T hbT hsub => (hflow (L a) b T hbT hsub).mono fun i hi => hi _ (hc i a))
    (fun a m k _ K hK _ => (hgb (L a) k).imp fun C hC =>
      hC.mono fun i hi y hy => hi _ (hc i a) y (hK hy))
    (fun a K hK _ => (hell (L a)).imp fun e he =>
      ⟨he.1, he.2.mono fun i hi y hy => hi _ (hc i a) y (hK hy)⟩)
    (fun a b T hsub K hK _ k => (hR (L a) b T hsub k).imp fun C hC =>
      hC.mono fun i hi t ht y hy => hi _ (hc i a) t ht y (hK hy))
    (fun b T hsub a a' => (hiso (L a) (L a') b T hsub).mono fun i hi y hy _ hyt hyB =>
      hi _ (hc i a) _ (hc i a') y hy hyt hyB)
    (fun a z hz => by
      obtain ⟨r, hr, hrB⟩ := nhds_basis_ball.mem_iff.1 (Metric.isOpen_ball.mem_nhds hz)
      exact ⟨r, hr, (hseg (L a)).mono fun i hi y hy y' hy' =>
        hi _ (hc i a) y (hrB hy) y' (hrB hy')⟩)
    hbd hball hsep hcov
  exact ⟨κ, inferInstance, o, L, c, φ, H, i₁, i₂, i₃, g, P, ho, hc, hout⟩

end Charts

section Manifolds

variable {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (Space n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun y : M i => TangentSpace (𝓡 n) y)}
  {x : ∀ i, M i} {χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i)} {ρ : ℕ → ℝ}

/-- In a metric space whose distance is that of a Riemannian metric a point at distance at most
`R + δ` from the centre is at distance less than `2δ` from one at distance at most `R`. -/
theorem exists_dist_le_of_dist_le_add {N : Type*} [MetricSpace N] [ChartedSpace (Space n) N]
    [IsManifold (𝓡 n) ∞ N]
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : N => TangentSpace (𝓡 n) y))
    (hdist : ∀ y z : N,
      letI : RiemannianBundle (fun y : N => TangentSpace (𝓡 n) y) := ⟨h.toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    {p y : N} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (hy : dist y p ≤ R + δ) :
    ∃ z, dist z p ≤ R ∧ dist z y < 2 * δ := by
  let _ : RiemannianBundle (fun y : N => TangentSpace (𝓡 n) y) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space n) (fun y : N => TangentSpace (𝓡 n) y) :=
    isContinuousRiemannianBundle h
  obtain ⟨z, hz, hzy⟩ := exists_riemannianEDist_le_of_le_add (p := p) (y := y) hR hδ.le
    (half_pos hδ) (by
      rw [← hdist, dist_comm]
      exact ENNReal.ofReal_le_ofReal hy)
  rw [← hdist] at hz hzy
  rw [ENNReal.ofReal_le_ofReal_iff hR] at hz
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hzy
  exact ⟨z, by rwa [dist_comm], by linarith⟩

/-- **Compactness of pointed Ricci flows.** -/
theorem exists_pointedFlowLimit_of_ricciFlows (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (ht₀ : t₀ ∈ I) (hflow : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop,
      IsRicciFlowOn (g i) (Icc b T))
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) :=
        ⟨(g i t₀).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    (hρ : ∀ m, 0 < ρ m) (hχ : ∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i))
    (hcentre : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hlow : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ v,
        4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i t₀).inner (χ i p).symm y v v)
    (hgb : ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
        ‖iteratedFDeriv ℝ k (chartMetric (g i t₀).inner (χ i p).symm) y‖ ≤ C)
    (hcurv : ∀ (m : ℕ) b T, Icc b T ⊆ I → ∀ k, ∃ C, ∀ᶠ i in atTop,
      ∀ y ∈ Metric.ball (x i) m, ∀ t ∈ Icc b T, Global.derivSq (g i t) k y ≤ C) :
    ∃ (κ : Type) (_ : Countable κ) (o : κ) (L : κ → ℕ) (c : ∀ i, κ → M i)
      (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space n) H)
      (_ : IsManifold (𝓡 n) ∞ H)
      (gH : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun y : H => TangentSpace (𝓡 n) y))
      (P : κ → OpenPartialHomeomorph (Space n) H),
      (∀ i, c i o = x i) ∧ (∀ i a, c i a ∈ Metric.ball (x i) (L a)) ∧
      StrictMono φ ∧ ProperSpace H ∧ ConnectedSpace H ∧ IsRicciFlowOn gH I ∧ IsComplete (gH t₀) ∧
      (∀ a, (P a).source = Metric.ball 0 (ρ (L a)) ∧ (P a).symm ∈ atlas (Space n) H) ∧
      (⋃ a, (P a).target) = univ ∧
      (∀ a b T, b < T → Icc b T ⊆ I → ∀ K ⊆ Metric.ball (0 : Space n) (ρ (L a)), IsCompact K →
        ∀ l, TendstoUniformlyOn
          (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l
            (chartMetric (g (φ k) p.1).inner (χ (φ k) (c (φ k) a)).symm) p.2)
          (fun p => iteratedFDeriv ℝ l (chartMetric (gH p.1).inner (P a).symm) p.2) atTop
          (Icc b T ×ˢ K)) ∧
      (∀ a, ∀ t ∈ I, ∀ y ∈ Metric.ball (0 : Space n) (ρ (L a)),
        TendstoNear atTop (fun i => chartMetric (g (φ i) t).inner (χ (φ i) (c (φ i) a)).symm)
          (chartMetric (gH t).inner (P a).symm) y) ∧
      (∀ a b, ∀ z ∈ Metric.ball (0 : Space n) (ρ (L a)), P a z ∈ (P b).target →
        (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z,
          χ (φ q.1) (c (φ q.1) a) q.2 ∈ (χ (φ q.1) (c (φ q.1) b)).target) ∧
        TendstoNear atTop
          (fun i y => (χ (φ i) (c (φ i) b)).symm (χ (φ i) (c (φ i) a) y))
          ((P b).symm ∘ P a) z) ∧
      (∀ a b, ∀ y ∈ Metric.ball (0 : Space n) (ρ (L a)),
        ∀ y' ∈ Metric.ball (0 : Space n) (ρ (L b)),
          Tendsto (fun i => dist (χ (φ i) (c (φ i) a) y) (χ (φ i) (c (φ i) b) y')) atTop
            (𝓝 (dist (P a y) (P b y')))) ∧
      ∀ a b, ∀ z ∈ Metric.ball (0 : Space n) (ρ (L a)),
        ∀ z' ∈ Metric.ball (0 : Space n) (ρ (L b)), P a z ≠ P b z' →
          ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (z, z'),
            χ (φ p.1) (c (φ p.1) a) p.2.1 ≠ χ (φ p.1) (c (φ p.1) b) p.2.2 := by
  -- distances in the charts
  have hseg : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ y' ∈ Metric.ball (0 : Space n) (ρ m), ∀ b > 0,
        (∀ w ∈ segment ℝ y y',
          chartMetric (g i t₀).inner (χ i p).symm w (y' - y) (y' - y) ≤ b ^ 2) →
          dist (χ i p y) (χ i p y') ≤ b := fun m =>
    (hcentre m).mono fun i hi p hp y hy y' hy' b hb h =>
      (ENNReal.ofReal_le_ofReal_iff hb.le).1 <| (hdist i _ _).trans_le <|
        riemannianEDist_le_of_chartMetric_segment (g i t₀) (hχ i p) hb.le
          (((convex_ball (0 : Space n) (ρ m)).segment_subset hy hy').trans (hi p hp).1) h
  have hreach : ∀ m : ℕ, ∃ m' : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ y ∈ Metric.ball (0 : Space n) (ρ m), χ i p y ∈ Metric.ball (x i) m' := fun m => by
    obtain ⟨C, hC⟩ := hgb m 0
    refine ⟨⌈(√|C| + 1) * ρ m + m⌉₊, ?_⟩
    filter_upwards [hC, hseg m, hcentre m] with i h1 h2 h3 p hp y hy
    have h0 : (0 : Space n) ∈ Metric.ball (0 : Space n) (ρ m) := Metric.mem_ball_self (hρ m)
    have h := LimitSpace.dist_le_of_segment_bound (fun w hw => by
        simpa only [norm_iteratedFDeriv_zero] using
          h1 p hp w ((convex_ball (0 : Space n) (ρ m)).segment_subset hy h0 hw))
      (h2 p hp y hy 0 h0)
    rw [(h3 p hp).2, sub_zero] at h
    refine Metric.mem_ball.2 ((dist_triangle _ p _).trans_lt ?_)
    refine lt_of_lt_of_le (add_lt_add_of_le_of_lt h (Metric.mem_ball.1 hp)) ?_
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
      (Nat.le_ceil _)
    exact (mem_ball_zero_iff.1 hy).le
  have hinner : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m, ∀ y s, 0 < s →
      closedBall y s ⊆ Metric.ball (0 : Space n) (ρ m) →
        Metric.ball (χ i p y) (s / 2) ⊆ χ i p '' closedBall y s := fun m =>
    ((hcentre m).and (hlow m)).mono fun i hi p hp y s hs hsub q hq => by
      refine mem_image_closedBall_of_riemannianEDist_lt (g i t₀) (hχ i p) hs
        (hsub.trans (hi.1 p hp).1) (fun w hw => hi.2 p hp w (hsub hw)) ?_
      rw [← hdist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_comm]
      exact hq
  have hR : ∀ (m : ℕ) b T, Icc b T ⊆ I → ∀ k, ∃ C, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
      ∀ t ∈ Icc b T, ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
        compSq (chartMetric (g i t).inner (χ i p).symm)
          (covIter (chartMetric (g i t).inner (χ i p).symm) k
            (ricComp (chartMetric (g i t).inner (χ i p).symm))) y ≤ C := fun m b T hsub k => by
    rcases lt_or_ge T b with hTb | hbT
    · exact ⟨0, Eventually.of_forall fun i p _ t ht => absurd (ht.1.trans ht.2) (not_le.2 hTb)⟩
    obtain ⟨b', T', hbT', hsub', hIcc⟩ : ∃ b' T', b' < T' ∧ Icc b' T' ⊆ I ∧
        Icc b T ⊆ Icc b' T' := by
      rcases hbT.lt_or_eq with h | rfl
      · exact ⟨b, T, h, hsub, subset_rfl⟩
      · obtain ⟨b', T', h, hm, hsub', -⟩ :=
          SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' (hsub (left_mem_Icc.2 le_rfl))
        exact ⟨b', T', h, hsub', fun s hs => le_antisymm hs.2 hs.1 ▸ hm⟩
    obtain ⟨C₀, hC₀, hRic⟩ := Coord.exists_compSq_covIter_ricComp_le n k
    obtain ⟨m', hm'⟩ := hreach m
    obtain ⟨C, hC⟩ := hcurv m' b T hsub k
    refine ⟨C₀ * C, ?_⟩
    filter_upwards [hC, hm', hcentre m, hflow b' T' hbT' hsub'] with i h1 h2 h3 h4 p hp t ht y hy
    refine (hRic _ _ _ (h4.isFlowOn_of_mem_maximalAtlas (hχ i p)) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hbT'.le) (right_mem_Icc.2 hbT'.le) hbT'.ne)
      t (hIcc ht) y ((h3 p hp).1 hy)).trans
        (mul_le_mul_of_nonneg_left ?_ hC₀)
    refine le_trans (le_of_eq ?_) (h1 _ (h2 p hp y hy) t ht)
    rw [Global.derivSq_eq_of_mem_maximalAtlas (g i t) (hχ i p)
      (show χ i p y ∈ (χ i p).symm.source from (χ i p).map_source ((h3 p hp).1 hy))]
    rw [(χ i p).left_inv ((h3 p hp).1 hy)]
  have hlen : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
      ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ :=
    fun i y R δ hR hδ h => exists_dist_le_of_dist_le_add (g i t₀) (hdist i) hR hδ h
  obtain ⟨κ, _, o, L, c, φ, H, i₁, i₂, i₃, gH, P, ho, hc, hφ, hproper, hgH, hcomplete, hP, hcov,
      hu, hslice, htrans, hdlim, hne⟩ := exists_pointedFlowLimit_of_uniformCharts
    (G := fun i p t => chartMetric (g i t).inner (χ i p).symm) hI hI' ht₀ hρ hcentre
    (fun m b T hbT hsub => ((hflow b T hbT hsub).and (hcentre m)).mono fun i hi p hp =>
      (hi.1.isFlowOn_of_mem_maximalAtlas (hχ i p)).restrict Metric.isOpen_ball (hi.2 p hp).1)
    hgb (fun m => ⟨4⁻¹, by norm_num, hlow m⟩) hR hseg
    hinner hlen
    (fun m m' b T _ => (hcentre m).mono fun i hi p hp q _ y hy hyq _ =>
      ⟨(pullsBackNear_transition (g i t₀) (hχ i p) (hχ i q) ((hi p hp).1 hy) hyq).1,
        fun t _ => (pullsBackNear_transition (g i t) (hχ i p) (hχ i q) ((hi p hp).1 hy) hyq).2⟩)
  have : LocallyConnectedSpace H := ChartedSpace.locallyConnectedSpace (Space n) H
  have h0 : (0 : Space n) ∈ (P o).source := (hP o).1.ge (Metric.mem_ball_self (hρ _))
  have hpre : PreconnectedSpace H := LimitSpace.preconnectedSpace_of_tendsto_dist
    (X := fun i => M (φ i)) (x := fun i => x (φ i)) (q := fun i a => χ (φ i) (c (φ i) a)) hcov h0
    (by
      filter_upwards [hφ.tendsto_atTop.eventually (hcentre (L o))] with i hi
      exact (hi _ (hc _ o)).2.trans (ho _))
    (fun a b y hy y' hy' => hdlim a b y ((hP a).1.le hy) y' ((hP b).1.le hy'))
    (fun a z hz => by
      obtain ⟨r, hr, hrB⟩ :=
        nhds_basis_ball.mem_iff.1 (Metric.isOpen_ball.mem_nhds ((hP a).1.le hz))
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
  have : ConnectedSpace H := { toPreconnectedSpace := hpre, toNonempty := ⟨P o 0⟩ }
  exact ⟨κ, inferInstance, o, L, c, φ, H, i₁, i₂, i₃, gH, P, ho, hc, hφ, hproper, inferInstance,
    hgH, hcomplete, hP, hcov, hu, hslice, htrans, hdlim, hne⟩

end Manifolds

end Riemannian
