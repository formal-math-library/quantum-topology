/-
The Hausdorff measure of the Riemannian distance is the volume, and Bishop-Gromov.
-/
import Canon.Lemmas.Riemannian.AlmostIsometricChart
import Canon.Lemmas.Riemannian.VolumeMeasure
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BallGrowth

/-!
# Volume as a Hausdorff measure, and Bishop-Gromov

When the distance of `M` is the Riemannian distance of `g`, the `n`-dimensional Hausdorff measure is
a fixed multiple of the volume measure of `g`, the multiple being the ratio of Hausdorff and
Lebesgue measure on `ℝⁿ` (`Riemannian.hausdorffMeasure_eq_smul_volumeMeasure`).  With the growth of
balls of non-negatively curved spaces this is the inequality of Bishop and Gromov for volumes
(`Riemannian.pow_mul_volumeMeasure_closedBall_le`, `Riemannian.pow_mul_volumeMeasure_ball_le`).
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- A measure bounded by another near each point of a second countable space is bounded by it. -/
theorem _root_.MeasureTheory.Measure.le_of_forall_exists_isOpen {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    (h : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ B ⊆ U, MeasurableSet B → μ B ≤ ν B) : μ ≤ ν := by
  choose U hU hxU hle using h
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  refine Measure.le_iff.2 fun B hB => ?_
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have : B = ∅ := eq_empty_of_forall_notMem fun x _ => by
      have : x ∈ ⋃ i, U i := mem_iUnion.2 ⟨x, hxU x⟩
      rw [← ht] at this
      simp at this
    simp [this]
  obtain ⟨s, rfl⟩ := htc.exists_eq_range hne
  set D := disjointed fun k => U (s k)
  have hD : ∀ k, MeasurableSet (D k) := fun k =>
    MeasurableSet.disjointed (fun k => (hU _).measurableSet) k
  have hcov : B = ⋃ k, B ∩ D k := by
    rw [← inter_iUnion, iUnion_disjointed, ← biUnion_range (g := U), ht, eq_comm, inter_eq_left]
    exact fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k => B ∩ D k) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  rw [hcov, measure_iUnion hdisj fun k => hB.inter (hD k),
    measure_iUnion hdisj fun k => hB.inter (hD k)]
  exact ENNReal.tsum_le_tsum fun k =>
    hle _ _ (inter_subset_right.trans (disjointed_subset _ k)) (hB.inter (hD k))

variable {n : ℕ}

/-- On `ℝⁿ` the `n`-dimensional Hausdorff measure is an additive Haar measure. -/
theorem isAddHaarMeasure_hausdorffMeasure_euclidean :
    (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
  have h := isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))
  rwa [finrank_euclideanSpace_fin] at h

/-- On `ℝⁿ` the `n`-dimensional Hausdorff measure is a positive multiple of Lebesgue measure. -/
theorem exists_hausdorffMeasure_euclidean_eq_smul_volume :
    ∃ a : ℝ≥0, 0 < a ∧
      (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) = (a : ℝ≥0∞) • volume := by
  have := isAddHaarMeasure_hausdorffMeasure_euclidean (n := n)
  refine ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μH[(n : ℝ)]
    (volume : Measure (EuclideanSpace ℝ (Fin n))), ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul _ _

variable {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Near each point Hausdorff measure and volume agree up to a factor as near to one as desired. -/
theorem exists_isOpen_hausdorffMeasure_le_and_le
    (hd : ∀ x y : M, edist x y =
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y)
    {a : ℝ≥0} (ha : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) = (a : ℝ≥0∞) • volume)
    {τ : ℝ≥0} (hτ : 1 < τ) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ B ⊆ U, MeasurableSet B →
      μH[(n : ℝ)] B ≤ (τ : ℝ≥0∞) ^ (n + 1) * (a * Riemannian.volumeMeasure g B) ∧
      a * Riemannian.volumeMeasure g B ≤ (τ : ℝ≥0∞) ^ (n + 1) * μH[(n : ℝ)] B := by
  obtain ⟨e, he, L, U, hU, hxU, hUe, hdist, hdens⟩ := exists_almostIsometric_chart g x hτ
  simp only [← hd] at hdist
  set D := ENNReal.ofReal
    |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|
  refine ⟨U, hU, hxU, fun B hBU hB => ?_⟩
  set φ : M → EuclideanSpace ℝ (Fin n) := fun p => L (e p)
  set ψ : EuclideanSpace ℝ (Fin n) → M := fun z => e.symm (L.symm z)
  have hψ : ∀ p ∈ U, ψ (φ p) = p := fun p hp => by simp [φ, ψ, e.left_inv (hUe hp)]
  have hlφ : LipschitzOnWith τ φ U := fun p hp q hq => (hdist p hp q hq).2
  have hlψ : LipschitzOnWith τ ψ (φ '' U) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [hψ p hp, hψ q hq]
    exact (hdist p hp q hq).1
  -- the Hausdorff measure of the image is `a |det L|` times the coordinate volume
  have himg : μH[(n : ℝ)] (φ '' B) = a * (D * volume (e '' B)) := by
    rw [ha, Measure.smul_apply, smul_eq_mul, show φ '' B = L '' (e '' B) by rw [image_image],
      Measure.addHaar_image_continuousLinearEquiv]
    rfl
  have h1 : μH[(n : ℝ)] (φ '' B) ≤ (τ : ℝ≥0∞) ^ n * μH[(n : ℝ)] B := by
    have := (hlφ.mono hBU).hausdorffMeasure_image_le (d := n) n.cast_nonneg
    rwa [ENNReal.rpow_natCast] at this
  have h2 : μH[(n : ℝ)] B ≤ (τ : ℝ≥0∞) ^ n * μH[(n : ℝ)] (φ '' B) := by
    have := (hlψ.mono (image_mono hBU)).hausdorffMeasure_image_le (d := n) n.cast_nonneg
    rwa [ENNReal.rpow_natCast, image_image, image_congr fun p hp => hψ p (hBU hp),
      image_id'] at this
  have hv := volumeMeasure_apply_of_subset_source (g := g) he hB (hBU.trans hUe)
  have heB : MeasurableSet (e '' B) := by
    rw [e.image_eq_target_inter_inv_preimage (hBU.trans hUe), inter_comm]
    exact measurableSet_symm_preimage_inter_target hB e
  have h3 : Riemannian.volumeMeasure g B ≤ τ * (D * volume (e '' B)) := by
    rw [hv, ← mul_assoc, ← setLIntegral_const]
    refine setLIntegral_mono' heB ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hdens p (hBU hp)).1
  have h4 : D * volume (e '' B) ≤ τ * Riemannian.volumeMeasure g B := by
    rw [hv, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' heB ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hdens p (hBU hp)).2
  constructor
  · calc μH[(n : ℝ)] B ≤ (τ : ℝ≥0∞) ^ n * (a * (D * volume (e '' B))) := himg ▸ h2
      _ ≤ (τ : ℝ≥0∞) ^ n * (a * (τ * Riemannian.volumeMeasure g B)) := by gcongr
      _ = _ := by ring
  · calc a * Riemannian.volumeMeasure g B ≤ a * (τ * (D * volume (e '' B))) := by gcongr
      _ = τ * μH[(n : ℝ)] (φ '' B) := by rw [himg]; ring
      _ ≤ τ * ((τ : ℝ≥0∞) ^ n * μH[(n : ℝ)] B) := by gcongr
      _ = _ := by ring

/-- **Volume is Hausdorff measure.** When the distance is the Riemannian distance of `g`, the
`n`-dimensional Hausdorff measure is the volume measure of `g` times the ratio `a` of Hausdorff and
Lebesgue measure on `ℝⁿ`. -/
theorem hausdorffMeasure_eq_smul_volumeMeasure [SecondCountableTopology M]
    (hd : ∀ x y : M, edist x y =
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y)
    {a : ℝ≥0} (ha : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) = (a : ℝ≥0∞) • volume) :
    (μH[(n : ℝ)] : Measure M) = (a : ℝ≥0∞) • Riemannian.volumeMeasure g := by
  have key : ∀ μ ν : Measure M,
      (∀ τ : ℝ≥0, 1 < τ → μ ≤ ((τ : ℝ≥0∞) ^ (n + 1)) • ν) → μ ≤ ν := fun μ ν h => by
    refine Measure.le_iff.2 fun B _ => ?_
    have ht : Tendsto (fun τ : ℝ≥0 => (τ : ℝ≥0∞) ^ (n + 1) * ν B) (𝓝[>] 1) (𝓝 (ν B)) := by
      have h1 : Tendsto (fun τ : ℝ≥0 => (τ : ℝ≥0∞) ^ (n + 1)) (𝓝[>] 1) (𝓝 1) := by
        have := ((ENNReal.continuous_pow (n + 1)).comp ENNReal.continuous_coe).tendsto (1 : ℝ≥0)
        simp only [Function.comp_apply, ENNReal.coe_one, one_pow] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := ν B)
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun τ hτ => (h τ hτ B).trans_eq (by
      rw [Measure.smul_apply, smul_eq_mul]))
  refine le_antisymm (key _ _ fun τ hτ => ?_) (key _ _ fun τ hτ => ?_) <;>
  refine Measure.le_of_forall_exists_isOpen fun x => ?_
  all_goals
    obtain ⟨U, hU, hxU, h⟩ := exists_isOpen_hausdorffMeasure_le_and_le g hd ha hτ x
    refine ⟨U, hU, hxU, fun B hBU hB => ?_⟩
    simp only [Measure.smul_apply, smul_eq_mul]
  · exact (h B hBU hB).1
  · exact (h B hBU hB).2

section BishopGromov

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- For the Riemannian distance the volume measure is a fixed positive multiple of Hausdorff
measure. -/
theorem exists_volumeMeasure_eq_mul_hausdorffMeasure
    (hd : ∀ x y : M, edist x y =
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y) :
    ∃ b : ℝ≥0∞, b ≠ 0 ∧ b ≠ ⊤ ∧ ∀ B, Riemannian.volumeMeasure g B = b * μH[(n : ℝ)] B := by
  obtain ⟨a, ha0, ha⟩ := exists_hausdorffMeasure_euclidean_eq_smul_volume (n := n)
  have ha0' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
  refine ⟨(a : ℝ≥0∞)⁻¹, ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top, ENNReal.inv_ne_top.2 ha0',
    fun B => ?_⟩
  rw [hausdorffMeasure_eq_smul_volumeMeasure g hd ha, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel ha0' ENNReal.coe_ne_top, one_mul]

/-- **Bishop-Gromov for closed balls.** In a non-negatively curved space the volume of the ball
about `o` of radius `t r` is at least `t ^ n` times that of radius `r`, for `t ≤ 1`. -/
theorem pow_mul_volumeMeasure_closedBall_le
    (hd : ∀ x y : M, edist x y =
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y)
    (hX : LocalModels.IsNonnegCurved M) (o : M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (r : ℝ) :
    ENNReal.ofReal t ^ n * Riemannian.volumeMeasure g (Metric.closedBall o r) ≤
      Riemannian.volumeMeasure g (Metric.closedBall o (t * r)) := by
  obtain ⟨b, -, -, hb⟩ := exists_volumeMeasure_eq_mul_hausdorffMeasure g hd
  have h := hX.hausdorffMeasure_closedBall_mul_le o (d := n) n.cast_nonneg ht ht1 r
  rw [ENNReal.rpow_natCast] at h
  rw [hb, hb, mul_left_comm]
  exact mul_le_mul' le_rfl h

/-- **Bishop-Gromov for open balls.** -/
theorem pow_mul_volumeMeasure_ball_le
    (hd : ∀ x y : M, edist x y =
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y)
    (hX : LocalModels.IsNonnegCurved M) (o : M) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (r : ℝ) :
    ENNReal.ofReal t ^ n * Riemannian.volumeMeasure g (Metric.ball o r) ≤
      Riemannian.volumeMeasure g (Metric.ball o (t * r)) := by
  set s : ℕ → ℝ := fun k => r - 1 / (k + 1)
  have hs : Metric.ball o r = ⋃ k, Metric.closedBall o (s k) := by
    ext y
    simp only [mem_iUnion, Metric.mem_closedBall, Metric.mem_ball, s]
    refine ⟨fun hy => ?_, fun ⟨k, hk⟩ => hk.trans_lt (sub_lt_self _ (by positivity))⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
    exact ⟨k, by linarith⟩
  have hmono : Monotone fun k => Metric.closedBall o (s k) := fun i j hij =>
    Metric.closedBall_subset_closedBall (by simp only [s]; gcongr)
  rw [hs, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => (pow_mul_volumeMeasure_closedBall_le g hd hX o ht ht1 _).trans
    (measure_mono (Metric.closedBall_subset_ball ?_))
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) ht

end BishopGromov

end Riemannian
