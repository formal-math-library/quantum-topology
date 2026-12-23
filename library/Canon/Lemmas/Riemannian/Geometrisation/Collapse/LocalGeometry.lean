/-
Uniform charts on balls from bounds on the curvature and the volume of one ball.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityCharts
import Canon.Lemmas.Riemannian.VolumeComparison.Volume

/-!
# Local geometry of sequences with bounded curvature

Let metrics on a closed connected 3-manifold have unit balls about base points of volume at least
`w > 0`, and on each larger ball eventually curvature bounded below and all derivatives of the
curvature bounded.  Then they have normal charts of a uniform size on each ball, with coefficients
bounded with all derivatives: the input of the theorem on pointed limits.

Route: relative volume comparison carries the volume to every small ball, and the uniform normal
charts apply there.

* `Geometrisation.exists_forall_derivSq_le`: eventual bounds hold for all terms on a compact
  manifold.
* `Geometrisation.exists_uniform_charts`: the charts.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Geometrisation

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (x : ℕ → M)

omit [T2Space M] in
/-- A bound of a derivative of the curvature that holds eventually on balls of a compact manifold
holds, enlarged, for all terms of the sequence. -/
theorem exists_forall_derivSq_le (A : ℝ) (m : ℕ)
    (h : ∃ C, ∀ᶠ i in atTop, ∀ y ∈ Riemannian.ball (g i) (x i) A,
      Riemannian.Global.derivSq (g i) m y ≤ C) :
    ∃ C, ∀ i, ∀ y ∈ Riemannian.ball (g i) (x i) A, Riemannian.Global.derivSq (g i) m y ≤ C := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  choose b hb using fun i => (isCompact_univ.bddAbove_image
    (Riemannian.Global.contMDiff_derivSq (g i) m).continuous.continuousOn)
  refine ⟨|C| + ∑ i ∈ Finset.range N, |b i|, fun i y hy => ?_⟩
  have hnn : 0 ≤ ∑ i ∈ Finset.range N, |b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases lt_or_ge i N with hi | hi
  · calc _ ≤ |b i| := (hb i (mem_image_of_mem _ (mem_univ y))).trans (le_abs_self _)
      _ ≤ ∑ j ∈ Finset.range N, |b j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_range.2 hi)
      _ ≤ _ := le_add_of_nonneg_left (abs_nonneg C)
  · exact ((hN i hi y hy).trans (le_abs_self C)).trans (le_add_of_nonneg_right hnn)

variable [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {w : ℝ}

/-- **Uniform charts.** Metrics with unit balls of volume at least `w` about the base points, and
on each larger ball eventually curvature bounded below and bounded derivatives of curvature, have
charts of a uniform radius on each ball with uniformly bounded coefficients. -/
theorem exists_uniform_charts (hw : 0 < w)
    (hvol : ∀ i, w ≤ (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) (x i) 1))
    (hsec : ∀ A : ℝ, ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ i in atTop,
      CurvatureMemOn (g i) (Riemannian.ball (g i) (x i) A) (Ici (-k)))
    (hder : ∀ (A : ℝ) (m : ℕ), ∃ C, ∀ᶠ i in atTop, ∀ y ∈ Riemannian.ball (g i) (x i) A,
      Riemannian.Global.derivSq (g i) m y ≤ C) :
    ∃ (χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) (ρ : ℕ → ℝ),
      (∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) ∧ (∀ m, 0 < ρ m) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        Metric.ball 0 (ρ m) ⊆ (χ i p).source ∧ χ i p 0 = p) ∧
      (∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m), ∀ v,
          4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (g i).inner (χ i p).symm y v v) ∧
      (∀ m k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m),
          ‖iteratedFDeriv ℝ k (chartMetric (g i).inner (χ i p).symm) y‖ ≤ C) ∧
      ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m), ∀ v,
          chartMetric (g i).inner (χ i p).symm y v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  obtain ⟨c₀, hc₀, hchart⟩ := exists_normalChart 3
  choose B hB using fun m : ℕ => fun j : ℕ =>
    exists_forall_derivSq_le g x (4 * (m + 2)) j (hder _ j)
  choose k hk0 hk using fun m : ℕ => hsec (4 * (m + 2))
  -- the radius of the level `m`, the volume there, and the charts
  let r : ℕ → ℝ := fun m => min 1 (c₀ / (|B m 0| + 1))
  have hr : ∀ m, 0 < r m := fun m => lt_min one_pos (by positivity)
  have hrC : ∀ m, B m 0 * r m ^ 4 ≤ c₀ := fun m => by
    have h1 : r m ≤ 1 := min_le_left _ _
    have h2 : r m * (|B m 0| + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc B m 0 * r m ^ 4 ≤ (|B m 0| + 1) * r m := by
          refine mul_le_mul (by linarith [le_abs_self (B m 0)]) ?_ (by positivity) (by positivity)
          simpa using pow_le_pow_of_le_one (hr m).le h1 (show 1 ≤ 4 by norm_num)
      _ ≤ c₀ := by linarith
  let v : ℕ → ℝ := fun m =>
    w / (3 * Real.exp (2 * k m * (m + 2) ^ 2) / (r m / 8 / (m + 2))) ^ 3
  have hv : ∀ m, 0 < v m := fun m => by have := hr m; positivity
  choose ρ hρ _ c hc using fun m => hchart (r m) (B m) (v m) (hr m) (hv m) (hrC m)
  let P : ℕ → M → ℕ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M → Prop := fun i p m χ =>
    χ.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ Metric.ball 0 (ρ m) ⊆ χ.source ∧ χ 0 = p ∧
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ m),
        (∀ u, 1 / 2 * ‖u‖ ^ 2 ≤ chartMetric (g i).inner χ.symm y u u ∧
          chartMetric (g i).inner χ.symm y u u ≤ 2 * ‖u‖ ^ 2) ∧
        ∀ j, ‖iteratedFDeriv ℝ j (chartMetric (g i).inner χ.symm) y‖ ≤ c m j
  have hP : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m, ∃ χ, P i p m χ := by
    intro m
    filter_upwards [hk m] with i hki p hp
    have : IsFiniteMeasure (Riemannian.volumeMeasure (g i)) := isFiniteMeasure_volumeMeasure (g i)
    obtain ⟨d, hd', hd⟩ := exists_metricSpace (g i)
    let d' : MetricSpace M := d.replaceTopology hd'.symm
    have hball : ∀ z a, Riemannian.ball (g i) z a = Metric.ball z a := ball_eq_metricBall hd
    rw [hball, Metric.mem_ball] at hp
    have hmem : ∀ (z : M) (a : ℝ), z ∈ Riemannian.ball (g i) p a → a ≤ 3 * (m + 2 : ℝ) →
        z ∈ Riemannian.ball (g i) (x i) (4 * (m + 2)) := fun z a hz ha => by
      rw [hball, Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z p (x i), Nat.cast_nonneg (α := ℝ) m]
    have hK : IsCompact {y | letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g i).toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 3) p y ≤ ENNReal.ofReal (r m)} := by
      simp only [hd, ENNReal.ofReal_le_ofReal_iff (hr m).le]
      exact (isClosed_le (continuous_const.dist continuous_id) continuous_const).isCompact
    have hder' : ∀ j, ∀ z ∈ Riemannian.ball (g i) p (r m),
        Riemannian.Global.derivSq (g i) j z ≤ B m j := fun j z hz =>
      hB m j i z (hmem z _ hz (by
        linarith [min_le_left (1 : ℝ) (c₀ / (|B m 0| + 1)), Nat.cast_nonneg (α := ℝ) m]))
    have hm2 : (0 : ℝ) < m + 2 := by positivity
    have h1 : r m ≤ 1 := min_le_left _ _
    have hlow := volume_real_ball_le_of_sectional_ge (g i) (p := p) (R := (m + 2 : ℝ)) (hk0 m)
      (fun e he z hz hzm u v huv => by
        have := hki _ (hmem _ _ hzm (by linarith)) e he (e.map_target hz) u v huv
        rwa [e.right_inv hz] at this) (t := r m / 8 / (m + 2))
      ⟨by have := hr m; positivity, by rw [div_le_one hm2]; linarith⟩
    rw [div_mul_cancel₀ _ hm2.ne'] at hlow
    have hvol' : v m ≤ (Riemannian.volumeMeasure (g i)).real
        (Riemannian.ball (g i) p (r m / 8)) := by
      refine (div_le_iff₀' (by have := hr m; positivity)).2 (((hvol i).trans ?_).trans hlow)
      refine measureReal_mono ?_
      rw [hball, hball]
      exact Metric.ball_subset_ball' (by linarith [dist_comm p (x i)])
    obtain ⟨χ, h1, h2, h3, -, h4⟩ := hc m M (g i) p hK hder'
      ((ENNReal.ofReal_le_ofReal hvol').trans_eq (ofReal_measureReal (measure_ne_top _ _)))
    exact ⟨χ, h1, h2.ge, h3, h4⟩
  let χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M := fun i p =>
    if h : ∃ m χ, P i p m χ then (Nat.find_spec h).choose
    else (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm
  have hχ : ∀ m : ℕ, ∀ᶠ i in atTop, ∀ p ∈ Riemannian.ball (g i) (x i) m,
      ∃ j ≤ m, P i p j (χ i p) := fun m => (hP m).mono fun i hi p hp => by
    have h : ∃ j χ, P i p j χ := ⟨m, hi p hp⟩
    exact ⟨Nat.find h, Nat.find_le (hi p hp), by
      simp only [χ, dif_pos h]; exact (Nat.find_spec h).choose_spec⟩
  let ρ' : ℕ → ℝ := fun m => (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one ρ
  have hρ' : ∀ {j m : ℕ}, j ≤ m → ρ' m ≤ ρ j := fun hj =>
    Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨χ, ρ', fun i p => ?_, fun m => (Finset.lt_inf'_iff _).2 fun j _ => hρ j,
    fun m => (hχ m).mono fun i hi p hp => ?_, fun m => (hχ m).mono fun i hi p hp y hy u => ?_,
    fun m j => ⟨∑ l ∈ Finset.range (m + 1), |c l j|, (hχ m).mono fun i hi p hp y hy => ?_⟩,
    fun m => (hχ m).mono fun i hi p hp y hy u => ?_⟩
  · by_cases h : ∃ m χ, P i p m χ
    · simp only [χ, dif_pos h]
      exact (Nat.find_spec h).choose_spec.1
    · simp only [χ, dif_neg h, OpenPartialHomeomorph.symm_symm]
      exact IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)
  · obtain ⟨j, hj, -, h2, h3, -⟩ := hi p hp
    exact ⟨(Metric.ball_subset_ball (hρ' hj)).trans h2, h3⟩
  · obtain ⟨j, hj, -, -, -, h4⟩ := hi p hp
    have := ((h4 y (Metric.ball_subset_ball (hρ' hj) hy)).1 u).1
    linarith [sq_nonneg ‖u‖]
  · obtain ⟨l, hl, -, -, -, h4⟩ := hi p hp
    exact ((h4 y (Metric.ball_subset_ball (hρ' hl) hy)).2 j).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |c l j|) (fun l _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))))
  · obtain ⟨j, hj, -, -, -, h4⟩ := hi p hp
    exact ((h4 y (Metric.ball_subset_ball (hρ' hj) hy)).1 u).2

end Geometrisation
