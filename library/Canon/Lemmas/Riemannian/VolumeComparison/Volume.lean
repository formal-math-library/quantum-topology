/-
Relative comparison of the volumes of balls under a lower bound of the sectional curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.HausdorffVolume
import Canon.Lemmas.Riemannian.VolumeComparison.Contraction

/-!
# Relative volume comparison

On the ball of radius `R` about `p` let the sectional curvature be at least `-k ≤ 0`.  Then for
`0 < t ≤ 1` the ball of radius `R` has at most `(3 exp (2 k R²) / t) ^ n` times the volume of the
ball of radius `t R`.  This is the theorem of Bishop and Gromov with a crude constant, as collapse
needs it: balls double, and thinness at a scale passes to comparable scales.

Route: contraction towards `p` shrinks short distances by a bounded factor, so it has a locally
Lipschitz inverse, and the Hausdorff measure grows at most by that factor to the power `n`.

## Main results

* `Riemannian.hausdorffMeasure_image_le_of_locally`: the image of a set under a map that is
  Lipschitz near each of its points.
* `Riemannian.volumeMeasure_ball_le_of_sectional_ge`: the comparison for a proper metric space.
* `Riemannian.volume_real_ball_le_of_sectional_ge`: its form on a compact manifold.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg)

variable {n : ℕ}

section Metric

variable {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Near each of its points let `f` be `K`-Lipschitz on `s`. Then the Hausdorff measure of the
image of `s` is at most `K ^ d` times that of `s`. -/
theorem hausdorffMeasure_image_le_of_locally {X Y : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X} {K : ℝ≥0} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ z ∈ s, ∃ u, IsOpen u ∧ z ∈ u ∧ LipschitzOnWith K f (s ∩ u)) :
    μH[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μH[d] s := by
  choose! u hu hzu hlip using h
  obtain ⟨T, hTs, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := u) (s := s)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hu z hz).mem_nhds (hzu z hz))
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hTne : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hT hz₀)
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  have hes : ∀ i, e i ∈ s := fun i => hTs (he ▸ mem_range_self i)
  set Q := disjointed fun i => u (e i)
  have hQm : ∀ i, MeasurableSet (Q i) :=
    MeasurableSet.disjointed fun i => (hu _ (hes i)).measurableSet
  set S := toMeasurable μH[d] s
  have hsub : f '' s ⊆ ⋃ i, f '' (s ∩ Q i) := by
    rw [← image_iUnion, ← inter_iUnion, iUnion_disjointed]
    refine image_mono fun z hz => ⟨hz, ?_⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hT hz)
    obtain ⟨j, rfl⟩ := he ▸ hi
    exact mem_iUnion.2 ⟨j, hzi⟩
  calc μH[d] (f '' s) ≤ ∑' i, μH[d] (f '' (s ∩ Q i)) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i, (K : ℝ≥0∞) ^ d * μH[d] (S ∩ Q i) := ENNReal.tsum_le_tsum fun i =>
        (((hlip _ (hes i)).mono (inter_subset_inter_right _
          (disjointed_subset (fun i => u (e i)) i))).hausdorffMeasure_image_le hd).trans
          (mul_le_mul' le_rfl (measure_mono (inter_subset_inter_left _ (subset_toMeasurable _ _))))
    _ = (K : ℝ≥0∞) ^ d * μH[d] (⋃ i, S ∩ Q i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion
          (fun i j hij => (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right)
          fun i => (measurableSet_toMeasurable _ _).inter (hQm i)]
    _ ≤ (K : ℝ≥0∞) ^ d * μH[d] s := by
        refine mul_le_mul' le_rfl ?_
        rw [← measure_toMeasurable (μ := μH[d]) s]
        exact measure_mono (iUnion_subset fun i => inter_subset_left)

/-- Contraction towards `p` on a ball of radius `R`: distances up to `δ` shrink by a bounded factor
at the points that are `δ` inside. -/
theorem mul_dist_le_of_dist_le
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {p : M} {k R : ℝ} (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      e.symm y ∈ Metric.ball p R → ∀ u v, LinearIndependent ℝ ![u, v] →
        -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {γ σ : ℝ → M} {x y : M} (hγ : IsSeg γ p x) (hσ : IsSeg σ p y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : dist p x + δ < R) (hy : dist p y + δ < R) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t * Real.exp (-(2 * k * R ^ 2)) * min (dist x y) δ ≤ 3 * dist (γ t) (σ t) := by
  wlog hle : dist p x ≤ dist p y generalizing γ σ x y
  · rw [dist_comm x y, dist_comm (γ t)]
    exact this hσ hγ hy hx (le_of_not_ge hle)
  set a := dist p x
  set b := dist p y
  have ha : 0 ≤ a := dist_nonneg
  have hR : 0 ≤ R := by linarith
  have haR : a ≤ R := by linarith
  set E := Real.exp (-(2 * k * R ^ 2))
  have hE : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  -- the difference of the lengths survives contraction
  have h₁ : t * (b - a) ≤ dist (γ t) (σ t) := by
    have := dist_triangle p (γ t) (σ t)
    rw [hγ.dist_left ht', hσ.dist_left ht'] at this
    linarith
  rcases eq_or_lt_of_le (dist_nonneg : (0 : ℝ) ≤ b) with hb | hb
  · have hxy : dist x y = 0 := le_antisymm ((dist_triangle_left x y p).trans (by
      show a + b ≤ 0
      linarith)) dist_nonneg
    rw [hxy, min_eq_left hδ, mul_zero]
    exact mul_nonneg (by norm_num) dist_nonneg
  -- cut the longer segment to the length of the shorter
  set l := a / b
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha hb.le, (div_le_one hb).2 hle⟩
  have hσ' : IsSeg (fun s => σ (l * s)) p (σ l) := by
    refine ⟨by simp [hσ.1], by simp, fun s hs u hu => ?_⟩
    rw [hσ.2.2 _ ⟨mul_nonneg hl.1 hs.1, mul_le_one₀ hl.2 hs.1 hs.2⟩ _
      ⟨mul_nonneg hl.1 hu.1, mul_le_one₀ hl.2 hu.1 hu.2⟩, ← mul_sub, abs_mul,
      abs_of_nonneg hl.1, hσ.dist_left hl]
    ring
  have hlb : l * b = a := div_mul_cancel₀ a hb.ne'
  have hσl : dist p (σ l) = a := by rw [hσ.dist_left hl, hlb]
  have h₂ := mul_dist_le_of_sectional_ge g hd Metric.isOpen_ball hk hK hγ hσ' rfl hσl
    (Metric.closedBall_subset_ball hx) (le_add_of_nonneg_right hδ) ht
  have h₃ : dist (σ (l * t)) (σ t) = t * (b - a) := by
    rw [hσ.2.2 _ ⟨mul_nonneg hl.1 ht'.1, mul_le_one₀ hl.2 ht'.1 ht'.2⟩ _ ht', abs_of_nonpos
      (sub_nonpos.2 (mul_le_of_le_one_left ht'.1 hl.2))]
    linarith [congrArg (fun z => t * z) hlb]
  have h₄ : dist (σ l) y = b - a := by rw [hσ.dist_right hl, sub_mul, one_mul, hlb]
  have h₅ : E ≤ Real.exp (-(2 * k * a ^ 2)) := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haR 2) (by positivity)))
  have hE0 : 0 < E := Real.exp_pos _
  have h₆ : t * E * min (dist x (σ l)) (2 * δ) ≤ dist (γ t) (σ t) + t * (b - a) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ ht.1.le)
      (le_min dist_nonneg (by linarith))).trans (le_trans ?_
        (h₂.trans ((dist_triangle_right _ _ (σ t)).trans_eq (by rw [h₃]))))
    rw [add_sub_cancel_left]
  have h₇ : t * E * (b - a) ≤ t * (b - a) := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ht.1.le hE) (sub_nonneg.2 hle)
  have hxy : min (dist x y) δ ≤ min (dist x (σ l)) (2 * δ) + (b - a) := by
    rcases min_cases (dist x (σ l)) (2 * δ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact (min_le_left _ _).trans (h₄ ▸ dist_triangle _ _ _)
    · exact (min_le_right _ _).trans (by linarith)
  have h₈ := mul_le_mul_of_nonneg_left hxy (mul_nonneg ht.1.le hE0.le)
  rw [mul_add] at h₈
  linarith

variable [MeasurableSpace M] [BorelSpace M]

/-- **Relative volume comparison.** Where the sectional curvature is at least `-k` on the ball of
radius `R` about `p`, the volume of the ball of radius `R` is at most `(3 exp (2 k R²) / t) ^ n`
times that of the ball of radius `t R`. -/
theorem volumeMeasure_ball_le_of_sectional_ge
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {p : M} {k R : ℝ} (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      e.symm y ∈ Metric.ball p R → ∀ u v, LinearIndependent ℝ ![u, v] →
        -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Riemannian.volumeMeasure g (Metric.ball p R) ≤
      ENNReal.ofReal (3 * Real.exp (2 * k * R ^ 2) / t) ^ n *
        Riemannian.volumeMeasure g (Metric.ball p (t * R)) := by
  have : Nonempty M := ⟨p⟩
  have : SecondCountableTopology M := secondCountable_of_proper
  obtain ⟨c, -, -, hc⟩ := exists_volumeMeasure_eq_mul_hausdorffMeasure g fun x y => by
    rw [edist_dist, hd]
  choose γ hγ using exists_isSeg g hd p
  set Φ : M → M := fun x => γ x t
  set A := Metric.ball p R
  set E := Real.exp (-(2 * k * R ^ 2))
  set K := 3 * Real.exp (2 * k * R ^ 2) / t
  have hK0 : 0 ≤ K := div_nonneg (by positivity) ht.1.le
  have hE : 0 < t * E := mul_pos ht.1 (Real.exp_pos _)
  have hKE : ∀ D, K * D = 3 * D / (t * E) := fun D => by
    simp only [K, E, Real.exp_neg]
    field_simp
  have hdist : ∀ x, dist p (Φ x) = t * dist p x := fun x => (hγ x).dist_left ⟨ht.1.le, ht.2⟩
  have hΦ : ∀ x y δ, 0 ≤ δ → dist p x + δ < R → dist p y + δ < R →
      3 * dist (Φ x) (Φ y) < t * E * δ → dist x y ≤ K * dist (Φ x) (Φ y) := by
    intro x y δ hδ hx hy hclose
    have h := mul_dist_le_of_dist_le g hd hk hK (hγ x) (hγ y) hδ hx hy ht
    rcases min_cases (dist x y) δ with ⟨hm, -⟩ | ⟨hm, -⟩
    · rw [hKE, le_div_iff₀ hE, mul_comm]
      rw [hm] at h
      exact h
    · rw [hm] at h
      exact absurd (hclose.trans_le h) (lt_irrefl _)
  have hinj : InjOn Φ A := fun x hx y hy h => by
    have hxR := Metric.mem_ball'.1 hx
    have hxy : dist p y = dist p x := mul_left_cancel₀ ht.1.ne' (by rw [← hdist, ← hdist, h])
    have hle := hΦ x y ((R - dist p x) / 2) (by linarith) (by linarith)
      (by rw [hxy]; linarith) (by
        rw [h, dist_self, mul_zero]
        exact mul_pos hE (by linarith))
    rw [h, dist_self, mul_zero] at hle
    exact dist_le_zero.1 hle
  have hlip : ∀ z ∈ Φ '' A, ∃ u, IsOpen u ∧ z ∈ u ∧
      LipschitzOnWith (Real.toNNReal K) (Function.invFunOn Φ A) (Φ '' A ∩ u) := by
    rintro _ ⟨x, hx, rfl⟩
    set δ := (R - dist p x) / 3 with hδdef
    have hδ : 0 < δ := by
      have := Metric.mem_ball'.1 hx
      simp only [hδdef]
      linarith
    set ε := min (t * δ) (t * E * δ / 6)
    have hε : 0 < ε := lt_min (mul_pos ht.1 hδ) (div_pos (mul_pos hE hδ) (by norm_num))
    refine ⟨Metric.ball (Φ x) ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, hyε⟩ _ ⟨⟨z, hz, rfl⟩, hzε⟩
    have hnear : ∀ w, dist (Φ w) (Φ x) < ε → dist p w + δ < R := fun w hw => by
      have h1 := dist_triangle p (Φ x) (Φ w)
      rw [hdist, hdist, dist_comm (Φ x)] at h1
      have h2 : t * dist p w < t * (dist p x + δ) := by
        rw [mul_add]
        linarith [min_le_left (t * δ) (t * E * δ / 6)]
      linarith [lt_of_mul_lt_mul_left h2 ht.1.le, hδdef]
    rw [hinj.leftInvOn_invFunOn hy, hinj.leftInvOn_invFunOn hz, Real.coe_toNNReal _ hK0]
    refine hΦ y z δ hδ.le (hnear y hyε) (hnear z hzε) ?_
    linarith [dist_triangle_right (Φ y) (Φ z) (Φ x), Metric.mem_ball.1 hyε, Metric.mem_ball.1 hzε,
      min_le_right (t * δ) (t * E * δ / 6)]
  have h := hausdorffMeasure_image_le_of_locally (d := n) n.cast_nonneg hlip
  rw [hinj.leftInvOn_invFunOn.image_image, ENNReal.rpow_natCast] at h
  have himg : Φ '' A ⊆ Metric.ball p (t * R) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball', hdist]
    exact mul_lt_mul_of_pos_left (Metric.mem_ball'.1 hx) ht.1
  rw [hc, hc, mul_left_comm]
  exact mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl (measure_mono himg)))

end Metric

section Compact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **Relative volume comparison** on a compact connected manifold, for real volumes. -/
theorem volume_real_ball_le_of_sectional_ge {p : M} {k R : ℝ} (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target,
      e.symm y ∈ Riemannian.ball g p R → ∀ u v, LinearIndependent ℝ ![u, v] →
        -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (Riemannian.volumeMeasure g).real (Riemannian.ball g p R) ≤
      (3 * Real.exp (2 * k * R ^ 2) / t) ^ n *
        (Riemannian.volumeMeasure g).real (Riemannian.ball g p (t * R)) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace g
  let m' : MetricSpace M := m.replaceTopology hm.symm
  simp only [ball_eq_metricBall (g := g) hd] at hK ⊢
  have := isFiniteMeasure_volumeMeasure g
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
    (volumeMeasure_ball_le_of_sectional_ge g hd hk hK ht)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) ht.1.le)] at h

end Compact

end Riemannian
