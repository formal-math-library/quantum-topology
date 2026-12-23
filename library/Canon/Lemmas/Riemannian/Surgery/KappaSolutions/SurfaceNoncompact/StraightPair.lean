/-
Nearly straight pairs of long segments exclude positive curvature in between.
-/
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Geodesic.LaplacianComparison
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Hinge

/-!
# Straight pairs and positive curvature

If `Ric ≥ 0` and `Ric ≥ c` on the ball of radius `ρ` about `y`, two points far from `y` cannot
have distance nearly the sum of their distances from `y`: otherwise
`d_a + d_b + λ d_y²` has a minimum inside the ball of radius `ρ / 2`, where the Laplacian
comparison, gaining from `c` on the first piece of the segment to `a`, makes it negative.

* `Riemannian.mul_le_of_straight_pair`: the inequality between `c ρ`, the reciprocal distances
  and the deficit of the triangle inequality.
* `Riemannian.exists_ricci_lt_of_tendsto`: so in an open manifold of non-negative curvature the
  Ricci curvature is small somewhere on balls that are small against their distance from a point.
* `Riemannian.exists_scal_lt_of_tendsto`: on a surface this is said with the scalar curvature.
-/

open Bundle Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)
open _root_.LocalModels (IsSeg IsNonnegCurved)

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  [ProperSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))

omit [ProperSpace M] in
/-- The Ricci curvature of the velocity of a unit geodesic that stays where `Ric ≥ c` is at
least `c`. -/
theorem le_ricciAlong {γ : ℝ → M} {s c : ℝ} (h : IsUnitGeodesicAt g γ s)
    (hc : ∀ v, c * g.inner (γ s) v v ≤ ricciTensor g (γ s) v v) : c ≤ ricciAlong g γ s := by
  have hs := mem_chart_source (Space n) (γ s)
  have he := chart_mem_atlas (Space n) (γ s)
  obtain ⟨-, -, -, -, J, hsJ, hm, hJ⟩ := h.1.exists_chart he hs
  have hunit := h.2 _ he hs
  rw [LocalModels.chartMetric_chartAt] at hunit
  set v : TangentSpace (𝓡 n) (γ s) := deriv (chartAt (Space n) (γ s) ∘ γ) s with hv
  have hv1 : g.inner (γ s) v v = 1 := hunit
  have hcv := hc v
  rw [hv1, mul_one] at hcv
  rw [ricciAlong_eq he hm hJ hsJ]
  exact hcv

/-- **A straight pair bounds the curvature between.** If `Ric ≥ 0`, `Ric ≥ c` on the ball of
radius `ρ` about `y`, and `a`, `b` have distance at least `s ≥ 2 ρ` from `y`, then `c ρ / 8` is at
most `2 (n - 1) / (s - ρ/2)` plus `8 n / ρ²` times the deficit `d(y,a) + d(y,b) - d(a,b)`. -/
theorem mul_le_of_straight_pair
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hric : ∀ z v, 0 ≤ ricciTensor g z v v) {y a b : M} {c ρ s : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hball : ∀ z ∈ Metric.ball y ρ, ∀ v, c * g.inner z v v ≤ ricciTensor g z v v)
    (hs : 2 * ρ ≤ s) (ha : s ≤ dist y a) (hb : s ≤ dist y b) :
    c * ρ / 8 ≤ 2 * ((n : ℝ) - 1) / (s - ρ / 2) +
      8 * n * (dist y a + dist y b - dist a b) / ρ ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set η₀ := dist y a + dist y b - dist a b with hη₀
  have hdef : 0 ≤ η₀ := by linarith [dist_triangle a y b, dist_comm a y]
  by_contra hcon
  push Not at hcon
  set A := c * ρ / 8 - (2 * ((n : ℝ) - 1) / (s - ρ / 2) + 8 * n * η₀ / ρ ^ 2)
    with hAdef
  have hA : 0 < A := sub_pos.2 hcon
  set lam := 4 * η₀ / ρ ^ 2 + A / (4 * (n + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set F : M → ℝ := fun z => dist z a + dist z b + lam * dist y z ^ 2 with hF
  -- the minimum is inside
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall y (ρ / 2)).exists_isMinOn
    ⟨y, Metric.mem_closedBall_self (half_pos hρ).le⟩
    (show ContinuousOn F (Metric.closedBall y (ρ / 2)) from
      (((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const)).add
        (continuous_const.mul ((continuous_const.dist continuous_id).pow 2))).continuousOn)
  have hzy : dist y z < ρ / 2 := by
    rcases (Metric.mem_closedBall'.1 hz).lt_or_eq with h | h
    · exact h
    exfalso
    have h1 : F z ≤ F y := hmin (Metric.mem_closedBall_self (half_pos hρ).le)
    simp only [hF, dist_self, h] at h1
    have h2 : η₀ < lam * (ρ / 2) ^ 2 := by
      rw [hlam, add_mul, div_pow, show 4 * η₀ / ρ ^ 2 * (ρ ^ 2 / 2 ^ 2) = η₀ by field_simp; ring]
      exact lt_add_of_pos_right _ (by positivity)
    linarith [dist_triangle a z b, dist_comm a z]
  have hev : ∀ᶠ q in 𝓝 z, F z ≤ F q := by
    filter_upwards [Metric.ball_mem_nhds z (sub_pos.2 hzy)] with q hq
    refine hmin (Metric.mem_closedBall'.2 ?_)
    linarith [Metric.mem_ball'.1 hq, dist_triangle y z q]
  -- the frame and the curves at the minimum
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Space n,
      ∀ i j, g.inner z (f i) (f j) = if i = j then 1 else 0 := exists_orthonormal_family g z
  set e := chartAt (Space n) z with he'
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  set p : Fin n → ℝ → M := fun i x =>
    e.symm (variationPoint (chartMetric g.inner e) (e z) (x • f i)) with hp
  have hp0 : ∀ i, Tendsto (p i) (𝓝 0) (𝓝 z) := fun i => by
    have h1 : Tendsto (fun x : ℝ => variationPoint (chartMetric g.inner e) (e z) (x • f i))
        (𝓝 0) (𝓝 (e z)) := by
      simp only [variationPoint_smul]
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have := (e.continuousAt_symm (e.map_source (mem_chart_source _ z))).tendsto.comp h1
    rwa [e.left_inv (mem_chart_source _ z)] at this
  -- supports from a geodesic to a point far off or near
  have geo : ∀ q, 0 < dist z q → ∃ γ : ℝ → M, γ 0 = z ∧
      (∀ t ∈ Icc 0 (dist z q), IsUnitGeodesicAt g γ t ∧ dist z (γ t) = t) ∧
      ∃ S H : Fin n → ℝ, ∑ i, S i ^ 2 = 1 ∧
        ∑ i, H i ≤ ((n : ℝ) - 1) / dist z q -
          ∫ t in 0..dist z q, (1 - t / dist z q) ^ 2 * ricciAlong g γ t ∧
        ∀ i, ∀ η > 0, ∀ᶠ x in 𝓝 (0 : ℝ),
          dist (p i x) q ≤ dist z q + S i * x + (H i + η) * x ^ 2 / 2 := by
    intro q hq
    obtain ⟨γ, δ, hδ, h0, h1, hγ, hdist⟩ := exists_minimal_geodesic g hq (hd z q) (by
      simp_rw [hd, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm z]
      exact isCompact_closedBall z _)
    have hγ' : ∀ t ∈ Icc 0 (dist z q), IsUnitGeodesicAt g γ t := fun t ht =>
      hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨γ, h0, fun t ht => ⟨hγ' t ht, ?_⟩, ?_⟩
    · have := hdist 0 t le_rfl ht.1 ht.2
      rwa [hd, sub_zero, h0, ENNReal.ofReal_eq_ofReal_iff dist_nonneg ht.1] at this
    obtain ⟨S, H, hS, hH, hsup⟩ := exists_upperSupport_dist_trace g hq hγ' f (by
      rw [h0]; exact hf)
    refine ⟨S, H, hS, hH, fun i η hη => ?_⟩
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ dist z q + S i * x + (H i + η) * x ^ 2 / 2 :=
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (Ioi_mem_nhds hq)).mono
        fun x hx => (mem_Ioi.1 hx).le
    filter_upwards [hsup i η hη, hpos] with x hx hx0
    rw [h0, h1, hd, ENNReal.ofReal_le_ofReal_iff hx0] at hx
    exact hx
  have hza : s - ρ / 2 < dist z a := by linarith [dist_triangle y z a]
  have hzb : s - ρ / 2 < dist z b := by linarith [dist_triangle y z b]
  have hs' : 0 < s - ρ / 2 := by linarith
  obtain ⟨γa, hγa0, hγa, Sa, Ha, -, hHa, hsa⟩ := geo a (hs'.trans hza)
  obtain ⟨γb, -, hγb, Sb, Hb, -, hHb, hsb⟩ := geo b (hs'.trans hzb)
  -- the squared distance from `y`
  obtain ⟨Sy, Qy, hQy, hsy⟩ : ∃ Sy Qy : Fin n → ℝ, ∑ i, Qy i ≤ n ∧ ∀ i, ∀ η > 0,
      ∀ᶠ x in 𝓝 (0 : ℝ), dist y (p i x) ^ 2 ≤ dist y z ^ 2 + Sy i * x + (Qy i + η) * x ^ 2 := by
    rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h | h
    · obtain rfl := dist_eq_zero.1 h.symm
      refine ⟨0, fun _ => 1, by simp, fun i η hη => ?_⟩
      filter_upwards [eventually_sq_dist_variationPoint_le g hd he (mem_chart_source _ y) (f i) hη]
        with x hx
      have h1 : chartMetric g.inner e (e y) (f i) (f i) = 1 := by
        rw [LocalModels.chartMetric_chartAt]
        exact (hf i i).trans (if_pos rfl)
      simpa [hp, h1] using hx
    · rw [dist_comm] at h
      obtain ⟨γ, -, hγ, S, H, hS, hH, hsup⟩ := geo y h
      refine ⟨fun i => 2 * dist z y * S i, fun i => S i ^ 2 + dist z y * H i, ?_, fun i η hη => ?_⟩
      · have hI : 0 ≤ ∫ t in 0..dist z y, (1 - t / dist z y) ^ 2 * ricciAlong g γ t :=
          intervalIntegral.integral_nonneg h.le fun t ht => mul_nonneg (sq_nonneg _)
            (le_ricciAlong g (hγ t ht).1 fun v => by simpa using hric (γ t) v)
        rw [Finset.sum_add_distrib, hS, ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (le_trans hH (sub_le_self _ hI)) h.le
        rw [mul_div_cancel₀ _ h.ne'] at this
        linarith
      set r := η / (2 * (dist z y + 1))
      have hr : 0 < r := by positivity
      have htail : ∀ᶠ x in 𝓝 (0 : ℝ),
          S i * (H i + r) * x + (H i + r) ^ 2 * x ^ 2 / 4 < η / 2 :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (Iio_mem_nhds (half_pos hη))
      filter_upwards [hsup i r hr, htail] with x hx hx2
      rw [dist_comm y (p i x), dist_comm y z]
      refine (pow_le_pow_left₀ dist_nonneg hx 2).trans ?_
      have h1 := mul_le_mul_of_nonneg_right hx2.le (sq_nonneg x)
      have h2 : dist z y * r ≤ η / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
      linarith
  -- the second order test in each direction
  have htest : ∀ i, 0 ≤ Ha i / 2 + Hb i / 2 + lam * Qy i := fun i => by
    refine nonneg_of_eventually_quadratic_nonneg (S := Sa i + Sb i + lam * Sy i) fun η hη => ?_
    have hr : 0 < η / (1 + lam) := by positivity
    filter_upwards [hsa i _ hr, hsb i _ hr, hsy i _ hr, (hp0 i).eventually hev] with x h1 h2 h3 h4
    simp only [hF] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hlam0.le
    have h6 : (η / (1 + lam) + lam * (η / (1 + lam))) * x ^ 2 = η * x ^ 2 := by
      field_simp
    linarith
  have hsum : 0 ≤ ∑ i, (Ha i / 2 + Hb i / 2 + lam * Qy i) :=
    Finset.sum_nonneg fun i _ => htest i
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  -- the gain on the first piece of the segment to `a`
  have hLa : ρ ≤ dist z a := by linarith
  have hcontA : ContinuousOn (fun t => (1 - t / dist z a) ^ 2 * ricciAlong g γa t)
      (Icc 0 (dist z a)) :=
    (by fun_prop : Continuous fun t => (1 - t / dist z a) ^ 2).continuousOn.mul
      (continuousOn_ricciAlong fun t ht => (hγa t ht).1.1)
  have hgain : c * ρ / 8 ≤ ∫ t in 0..dist z a, (1 - t / dist z a) ^ 2 * ricciAlong g γa t := by
    have hle : ρ / 2 ≤ dist z a := by linarith
    have hint := hcontA.intervalIntegrable_of_Icc (μ := volume) (hρ.le.trans hLa)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ρ / 2)
      (hint.mono_set (by rw [uIcc_of_le (half_pos hρ).le, uIcc_of_le (hρ.le.trans hLa)]
                         exact Icc_subset_Icc le_rfl hle))
      (hint.mono_set (by rw [uIcc_of_le hle, uIcc_of_le (hρ.le.trans hLa)]
                         exact Icc_subset_Icc (half_pos hρ).le le_rfl))]
    refine le_add_of_le_of_nonneg ?_ (intervalIntegral.integral_nonneg hle fun t ht =>
      mul_nonneg (sq_nonneg _) (le_ricciAlong g (hγa t ⟨(half_pos hρ).le.trans ht.1, ht.2⟩).1
        fun v => by simpa using hric (γa t) v))
    calc c * ρ / 8 ≤ ∫ _ in 0..ρ / 2, c / 4 := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          linarith
      _ ≤ _ := intervalIntegral.integral_mono_on (half_pos hρ).le intervalIntegrable_const
          (hint.mono_set (by rw [uIcc_of_le (half_pos hρ).le, uIcc_of_le (hρ.le.trans hLa)]
                             exact Icc_subset_Icc le_rfl hle)) fun t ht => by
            obtain ⟨hu, hdist⟩ := hγa t ⟨ht.1, ht.2.trans hle⟩
            have h1 := le_ricciAlong g hu (hball (γa t) (Metric.mem_ball'.2 (by
              linarith [dist_triangle y z (γa t), ht.2])))
            have h2 : t / dist z a ≤ 1 / 2 := by
              rw [div_le_iff₀ (hs'.trans hza)]
              linarith [ht.2]
            calc c / 4 = 1 / 4 * c := by ring
              _ ≤ _ := mul_le_mul (by nlinarith) h1 hc (sq_nonneg _)
  have hIb : 0 ≤ ∫ t in 0..dist z b, (1 - t / dist z b) ^ 2 * ricciAlong g γb t :=
    intervalIntegral.integral_nonneg dist_nonneg fun t ht => mul_nonneg (sq_nonneg _)
      (le_ricciAlong g (hγb t ht).1 fun v => by simpa using hric (γb t) v)
  -- both reciprocal distances
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨-, -, -, S, -, hS, -⟩ := geo a (hs'.trans hza)
    simp at hS
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hra := div_le_div_of_nonneg_left hn1 hs' hza.le
  have hrb := div_le_div_of_nonneg_left hn1 hs' hzb.le
  have hQ := mul_le_mul_of_nonneg_left hQy hlam0.le
  have hfin : 2 * (lam * n) ≤ 8 * n * η₀ / ρ ^ 2 + A / 2 := by
    have h1 : A / (4 * ((n : ℝ) + 1)) * (2 * n) ≤ A / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [hlam]
    calc 2 * ((4 * η₀ / ρ ^ 2 + A / (4 * ((n : ℝ) + 1))) * n)
        = 8 * n * η₀ / ρ ^ 2 + A / (4 * ((n : ℝ) + 1)) * (2 * n) := by ring
      _ ≤ _ := by linarith
  have h2 : 2 * ((n : ℝ) - 1) / (s - ρ / 2) = 2 * (((n : ℝ) - 1) / (s - ρ / 2)) :=
    mul_div_assoc _ _ _
  linarith

/-- **Small Ricci curvature far out.** In a complete manifold of non-negative curvature let
`y k` tend to infinity and `ρ k` be small against the distance. Then for every `κ₀ > 0` some ball
`B(y k, ρ k)` contains a vector with `Ric(v,v) < κ₀ / (ρ k)² |v|²`. -/
theorem exists_ricci_lt_of_tendsto
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hM : IsNonnegCurved M) (hric : ∀ z v, 0 ≤ ricciTensor g z v v) (o : M) {y : ℕ → M}
    {ρ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hy : Tendsto (fun k => dist o (y k)) atTop atTop)
    (hρy : Tendsto (fun k => dist o (y k) / ρ k) atTop atTop) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ k, ∃ z ∈ Metric.ball (y k) (ρ k), ∃ v,
      ricciTensor g z v v < κ₀ / ρ k ^ 2 * g.inner z v v := by
  by_contra hno
  push Not at hno
  -- the separation and the straightness
  set N : ℝ := 2 + 64 * n / κ₀ with hN
  have hN2 : 2 ≤ N := le_add_of_nonneg_right (by positivity)
  set δ : ℝ := min 1 (κ₀ / (64 * n * N + 1)) with hδ'
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hρy.eventually_ge_atTop N)
  obtain ⟨k, l, hKk, -, hjl, hang⟩ := hM.exists_straight_pair o hy hδ K
  have hAN : N * ρ k ≤ dist (y k) o := by
    rw [dist_comm]
    exact (le_div_iff₀ (hρ k)).1 (hK k hKk)
  set A := dist (y k) o with hA
  set C := dist (y k) (y l) with hC
  have hAC : A ≤ C := by
    linarith [dist_triangle o (y k) (y l), dist_comm o (y k)]
  have hρk := hρ k
  set s := N * ρ k with hs
  have hs0 : 0 < s := by positivity
  have hA0 : 0 < A := hs0.trans_le hAN
  have hC0 : 0 < C := hA0.trans_le hAC
  obtain ⟨γ, hγ⟩ := hM.exists_seg (y k) o
  obtain ⟨η, hη⟩ := hM.exists_seg (y k) (y l)
  have ht : s / A ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hA0).2 hAN⟩
  have hu : s / C ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hC0).2 (hAN.trans hAC)⟩
  have hst := hM.le_sq_dist_of_straight hγ hη ht hu hδ.le hang
  rw [div_mul_cancel₀ _ hA0.ne', div_mul_cancel₀ _ hC0.ne'] at hst
  set a := γ (s / A)
  set b := η (s / C)
  have hya : dist (y k) a = s := by rw [hγ.dist_left ht]; exact div_mul_cancel₀ _ hA0.ne'
  have hyb : dist (y k) b = s := by rw [hη.dist_left hu]; exact div_mul_cancel₀ _ hC0.ne'
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hab : (1 - δ / 4) * (2 * s) ≤ dist a b := by
    refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (le_trans ?_ hst)
    rw [mul_pow, ← two_mul s]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  have key := mul_le_of_straight_pair g hd hric hρk (c := κ₀ / ρ k ^ 2) (by positivity)
    (hno k) (by nlinarith : 2 * ρ k ≤ s) hya.ge hyb.ge
  -- multiply by `ρ`
  replace key := mul_le_mul_of_nonneg_right key hρk.le
  have e1 : κ₀ / ρ k ^ 2 * ρ k / 8 * ρ k = κ₀ / 8 := by field_simp
  have e2 : 2 * ((n : ℝ) - 1) / (s - ρ k / 2) * ρ k = 2 * ((n : ℝ) - 1) / (N - 1 / 2) := by
    rw [show s - ρ k / 2 = (N - 1 / 2) * ρ k by ring, ← div_div, div_mul_cancel₀ _ hρk.ne']
  have e3 : 8 * n * (dist (y k) a + dist (y k) b - dist a b) / ρ k ^ 2 * ρ k ≤ 4 * n * N * δ := by
    rw [show 4 * (n : ℝ) * N * δ = 8 * n * (s * δ / 2) / ρ k ^ 2 * ρ k by field_simp [hs]; ring]
    gcongr
    linarith
  rw [e1, add_mul, e2] at key
  have h1 : 2 * ((n : ℝ) - 1) / (N - 1 / 2) < κ₀ / 16 := by
    rw [div_lt_iff₀ (by linarith)]
    have h : κ₀ * N = 2 * κ₀ + 64 * n := by rw [hN]; field_simp
    linarith
  have h2 : 4 * n * N * δ < κ₀ / 16 := by
    have h : δ ≤ κ₀ / (64 * n * N + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  linarith

/-- **Small curvature far out on a surface.** On a complete surface of non-negative curvature the
balls `B(y k, ρ k)`, far out and small against their distance from a point, cannot all have
`R ≥ κ₀ / (ρ k)²`. -/
theorem exists_scal_lt_of_tendsto {M : Type*} [MetricSpace M] [ChartedSpace (Space 2) M]
    [IsManifold (𝓡 2) ∞ M] [ProperSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (Space 2) (fun x : M => TangentSpace (𝓡 2) x))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    (hM : IsNonnegCurved M) (hscal : ∀ z, 0 ≤ Global.scal g z) (o : M) {y : ℕ → M} {ρ : ℕ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hy : Tendsto (fun k => dist o (y k)) atTop atTop)
    (hρy : Tendsto (fun k => dist o (y k) / ρ k) atTop atTop) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ k, ∃ z ∈ Metric.ball (y k) (ρ k), Global.scal g z < κ₀ / ρ k ^ 2 := by
  have hpos : ∀ z v, 0 ≤ g.inner z v v := fun z v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos z v hv).le
  obtain ⟨k, z, hz, v, hv⟩ := exists_ricci_lt_of_tendsto g hd hM (fun z v => by
    rw [Global.ricciTensor_eq_half_scal_mul]
    exact mul_nonneg (div_nonneg (hscal z) two_pos.le) (hpos z v)) o hρ hy hρy (half_pos hκ)
  refine ⟨k, z, hz, ?_⟩
  rw [Global.ricciTensor_eq_half_scal_mul] at hv
  have := lt_of_mul_lt_mul_right hv (hpos z v)
  rw [div_div, mul_comm (2 : ℝ), ← div_div] at this
  linarith

end Riemannian
