/-
The data of the compactness of flows from curvature bounds and non-collapsing.
-/
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityCharts
import Canon.Lemmas.Riemannian.Surgery.Compactness.ChartFamily
import Canon.Lemmas.Riemannian.Surgery.Compactness.DerivativeBounds
import Canon.Lemmas.Riemannian.Surgery.Compactness.ManifoldFlows

/-!
# Non-collapsed flows with bounded curvature at bounded distance

Ricci flows on an interval without a first time have, at bounded distance at the time `t₀` from
base points, bounded curvature on compact subintervals, compact balls, and small balls of volume
bounded below.  Then they satisfy the hypotheses of
`Riemannian.exists_pointedFlowLimit_of_ricciFlows`.

* `Riemannian.exists_uniformCharts_of_derivSq_le`: charts of uniform size for a sequence of
  metrics.
* `Riemannian.exists_flowLimitData_of_noncollapsed`: the data of the compactness of flows.
-/

open Filter Set Bundle Topology
open scoped ContDiff Manifold ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (Space n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {x : ∀ i, M i}

/-- Where the distance is that of the metric the balls agree. -/
theorem metricBall_eq_ball {N : Type*} [MetricSpace N] [ChartedSpace (Space n) N]
    [IsManifold (𝓡 n) ∞ N]
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun y : N => TangentSpace (𝓡 n) y)}
    (hdist : ∀ y z : N,
      letI : RiemannianBundle (fun y : N => TangentSpace (𝓡 n) y) := ⟨h.toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z) (p : N) (r : ℝ) :
    Metric.ball p r = ball h p r := by
  ext y
  let _ : RiemannianBundle (fun y : N => TangentSpace (𝓡 n) y) := ⟨h.toRiemannianMetric⟩
  rw [Metric.mem_ball, dist_comm, ball, mem_ofPred_eq, ← hdist]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).symm

/-- **Uniform charts along a sequence of metrics.** -/
theorem exists_uniformCharts_of_derivSq_le
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun y : M i => TangentSpace (𝓡 n) y)}
    (hcompact : ∀ m : ℕ, ∀ᶠ i in atTop, ∃ K, IsCompact K ∧ ball (g i) (x i) m ⊆ K)
    (hcurv : ∀ m k : ℕ, ∃ C, ∀ᶠ i in atTop, ∀ y ∈ ball (g i) (x i) m,
      Global.derivSq (g i) k y ≤ C)
    (hvol : ∀ m : ℕ, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∃ v > 0, ∀ᶠ i in atTop,
      ∀ p ∈ ball (g i) (x i) m,
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i) (ball (g i) p s)) :
    ∃ (ρ : ℕ → ℝ) (χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i)),
      (∀ m, 0 < ρ m) ∧ (∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i)) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
        Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ v,
          4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i).inner (χ i p).symm y v v) ∧
      ∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
          ‖iteratedFDeriv ℝ k (chartMetric (g i).inner (χ i p).symm) y‖ ≤ C := by
  obtain ⟨c₀, hc₀, hlem⟩ := exists_normalChart n
  -- bounds for all orders at once
  have hall : ∀ m : ℕ, ∃ C : ℕ → ℝ, ∀ᶠ i in atTop, ∀ k, ∀ y ∈ ball (g i) (x i) (m + 2 : ℕ),
      Global.derivSq (g i) k y ≤ C k := fun m => by
    obtain ⟨C₀, h₀⟩ := hcurv (m + 2) 0
    exact (exists_forall_derivSq_le (S := fun i => ball (g i) (x i) (m + 2 : ℕ))
      (hcompact (m + 2)) h₀ (hcurv (m + 2))).imp fun C hC => hC.2
  choose C hC using hall
  choose s₀ hs₀ hv using hvol
  set r : ℕ → ℝ := fun m => min (min 1 (8 * s₀ m)) (c₀ / (|C m 0| + 1))
  have hr : ∀ m, 0 < r m := fun m =>
    lt_min (lt_min one_pos (by linarith [hs₀ m])) (by positivity)
  have hr1 : ∀ m, r m ≤ 1 := fun m => (min_le_left _ _).trans (min_le_left _ _)
  have hrC : ∀ m, C m 0 * r m ^ 4 ≤ c₀ := fun m => by
    calc C m 0 * r m ^ 4 ≤ (|C m 0| + 1) * r m :=
          mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
            (pow_le_of_le_one (hr m).le (hr1 m) (by norm_num))
            (pow_nonneg (hr m).le 4) (by positivity)
      _ ≤ c₀ := (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  choose v hv0 hvol using fun m => hv m (r m / 8)
    ⟨by linarith [hr m], by
      linarith [(min_le_left (min 1 (8 * s₀ m)) (c₀ / (|C m 0| + 1))).trans (min_le_right _ _)]⟩
  choose ρ hρ _ c hgood using fun m => hlem (r m) (C m) (v m) (hr m) (hv0 m) (hrC m)
  refine exists_chartFamily (ρ := ρ) (c := c) hρ fun m => ?_
  filter_upwards [hC m, hvol m, hcompact (m + 2)] with i hCi hvi hKi p hp
  obtain ⟨K, hK, hKb⟩ := hKi
  let _ : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) := ⟨(g i).toRiemannianMetric⟩
  have hnear : ∀ y, Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal (r m) →
      y ∈ ball (g i) (x i) (m + 2 : ℕ) := fun y hy => by
    refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := p))
      (lt_of_lt_of_le (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy)
        hp hy) ?_)
    rw [← ENNReal.ofReal_add (Nat.cast_nonneg m) (hr m).le]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith [hr1 m])
  have hclosed : IsClosed {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal (r m)} := by
    have : IsContinuousRiemannianBundle (Space n) (fun y : M i => TangentSpace (𝓡 n) y) :=
      isContinuousRiemannianBundle (g i)
    let _ : PseudoEMetricSpace (M i) := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) (M i)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  obtain ⟨χ, hχ, hsrc, h0, -, hb⟩ := hgood m (M i) (g i) p
    (hK.of_isClosed_subset hclosed fun y hy => hKb (hnear y hy))
    (fun k y hy => hCi k y (hnear y hy.le)) (hvi p hp)
  exact ⟨χ, hχ, hsrc.ge, h0, fun y hy => ⟨fun u =>
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ‖u‖)).trans ((hb y hy).1 u).1,
    (hb y hy).2⟩⟩

/-- **The data of the compactness of non-collapsed flows.** -/
theorem exists_flowLimitData_of_noncollapsed
    {g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
      (fun y : M i => TangentSpace (𝓡 n) y)}
    {I : Set ℝ} {t₀ : ℝ} (hI : I.OrdConnected) (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) (ht₀ : t₀ ∈ I)
    (hflow : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, IsRicciFlowOn (g i) (Icc b T))
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 n) y) :=
        ⟨(g i t₀).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 n) y z)
    (hcurv : ∀ (m : ℕ) b T, b < T → Icc b T ⊆ I → ∃ B, ∀ᶠ i in atTop, ∃ K, IsCompact K ∧
      ball (g i t₀) (x i) m ⊆ K ∧
      ∀ t ∈ Icc b T, ∀ y ∈ K, Global.derivSq (g i t) 0 y ≤ B)
    (hvol : ∀ m : ℕ, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∃ v > 0, ∀ᶠ i in atTop,
      ∀ p ∈ ball (g i t₀) (x i) m,
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i t₀) (ball (g i t₀) p s)) :
    ∃ (ρ : ℕ → ℝ) (χ : ∀ i, M i → OpenPartialHomeomorph (Space n) (M i)),
      (∀ m, 0 < ρ m) ∧ (∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i)) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
        Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
        ∀ y ∈ Metric.ball (0 : Space n) (ρ m), ∀ v,
          4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i t₀).inner (χ i p).symm y v v) ∧
      (∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Metric.ball (x i) m,
        ∀ y ∈ Metric.ball (0 : Space n) (ρ m),
          ‖iteratedFDeriv ℝ k (chartMetric (g i t₀).inner (χ i p).symm) y‖ ≤ C) ∧
      ∀ (m : ℕ) b T, Icc b T ⊆ I → ∀ k, ∃ C, ∀ᶠ i in atTop,
        ∀ y ∈ Metric.ball (x i) m, ∀ t ∈ Icc b T, Global.derivSq (g i t) k y ≤ C := by
  have hball : ∀ i (r : ℝ), Metric.ball (x i) r = ball (g i t₀) (x i) r := fun i r =>
    metricBall_eq_ball (hdist i) (x i) r
  simp only [hball]
  have hder : ∀ (m : ℝ) b T, Icc b T ⊆ I → ∀ k, ∃ C, ∀ᶠ i in atTop,
      ∀ y ∈ ball (g i t₀) (x i) m, ∀ t ∈ Icc b T, Global.derivSq (g i t) k y ≤ C :=
    fun m b T hsub k => Shi.exists_eventually_derivSq_le hI hleft ht₀ hflow hcurv m hsub k
  obtain ⟨s, hs, hst⟩ := hleft t₀ ht₀
  have hsub : Icc s t₀ ⊆ I := hI.out hs ht₀
  obtain ⟨ρ, χ, h₁, h₂, h₃, h₄, h₅⟩ := exists_uniformCharts_of_derivSq_le
    (g := fun i => g i t₀) (x := x)
    (fun m => (hcurv m s t₀ hst hsub).choose_spec.mono fun i ⟨K, hK, hKb, _⟩ => ⟨K, hK, hKb⟩)
    (fun m k => (hder m s t₀ hsub k).imp fun C hC =>
      hC.mono fun i hi y hy => hi y hy t₀ ⟨hst.le, le_rfl⟩)
    hvol
  exact ⟨ρ, χ, h₁, h₂, h₃, h₄, h₅, fun m => hder m⟩

end Riemannian
