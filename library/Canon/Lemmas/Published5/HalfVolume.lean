/-
Volumes of small balls of a closed Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.AlmostIsometricChart
import Canon.Lemmas.Riemannian.Global.BallVolume

/-!
# Small balls have at least half the Euclidean volume

* `Published5.exists_half_volume_le`: on a closed Riemannian manifold there is a radius up to which
  all balls have at least half the volume of a Euclidean ball of the same radius.
* `Published5.exists_mul_pow_le_volume`: up to any radius the volume of the balls of radius `r` is
  at least a constant times `rⁿ`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

set_option maxSynthPendingDepth 3

namespace Published5

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Small balls** of a closed Riemannian manifold have at least half the Euclidean volume. -/
theorem exists_half_volume_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) :
    ∃ r₀ > 0, ∀ (x : M), ∀ r ∈ Ioc 0 r₀, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) / 2 ≤
      Riemannian.volumeMeasure g (Riemannian.ball g x r) := by
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ : ℝ≥0, 1 < τ ∧ τ ^ (n + 1) = 2 :=
    ⟨2 ^ ((n + 1 : ℕ) : ℝ)⁻¹, NNReal.one_lt_rpow one_lt_two (by positivity),
      NNReal.rpow_inv_natCast_pow _ n.succ_ne_zero⟩
  suffices ∃ r₀ > 0, ∀ x ∈ (univ : Set M), ∀ r ∈ Ioc 0 r₀,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) / 2 ≤
        Riemannian.volumeMeasure g (Riemannian.ball g x r) by simpa using this
  refine isCompact_univ.induction_on ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨r₀, h₀, h⟩ => ⟨r₀, h₀, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨r₀, h₀, h⟩ ⟨r₁, h₁, h'⟩ => ⟨min r₀ r₁, lt_min h₀ h₁, fun x hx r hr => ?_⟩)
    fun x _ => ?_
  · exact hx.elim (fun hx => h x hx r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
      fun hx => h' x hx r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, he, L, U, hU, hxU, hUe, hdist, hdens⟩ :=
    Riemannian.exists_almostIsometric_chart g x hτ
  have hτ0 : 0 < (τ : ℝ) := by exact_mod_cast one_pos.trans hτ
  set φ : M → EuclideanSpace ℝ (Fin n) := fun p => L (e p)
  have hφ : ContinuousOn φ U := (L.continuous.comp_continuousOn e.continuousOn).mono hUe
  obtain ⟨s, hs, hsU⟩ : ∃ s > 0, Metric.ball (φ x) s ⊆ φ '' U := by
    refine Metric.isOpen_iff.1 ?_ _ (mem_image_of_mem φ hxU)
    rw [show φ '' U = L '' (e '' U) by rw [image_image]]
    exact L.toHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source hU hUe)
  refine ⟨U ∩ φ ⁻¹' Metric.ball (φ x) (s / 2), mem_nhdsWithin_of_mem_nhds
    ((hφ.isOpen_inter_preimage hU Metric.isOpen_ball).mem_nhds
      ⟨hxU, Metric.mem_ball_self (half_pos hs)⟩), s / 2, half_pos hs, fun q hq r hr => ?_⟩
  -- the points whose coordinates are in a slightly smaller ball
  have hr' : 0 < r / τ := div_pos hr.1 hτ0
  set A := U ∩ φ ⁻¹' Metric.ball (φ q) (r / τ)
  have hφA : φ '' A = Metric.ball (φ q) (r / τ) := by
    rw [image_inter_preimage, inter_eq_right]
    refine (Metric.ball_subset_ball' ?_).trans hsU
    have h1 : r / τ ≤ r := div_le_self hr.1.le (by exact_mod_cast hτ.le)
    linarith [hr.2, Metric.mem_ball.1 hq.2]
  have hAU : A ⊆ e.source := inter_subset_left.trans hUe
  have hAo : IsOpen A := hφ.isOpen_inter_preimage hU Metric.isOpen_ball
  refine le_trans ?_ (measure_mono (s := A) fun p hp => ?_)
  · set D := ENNReal.ofReal
      |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|
    have himg : volume (Metric.ball (φ q) (r / τ)) = D * volume (e '' A) := by
      rw [← hφA, show φ '' A = L '' (e '' A) by rw [image_image],
        Measure.addHaar_image_continuousLinearEquiv]
      rfl
    have hle : D * volume (e '' A) ≤ τ * Riemannian.volumeMeasure g A := by
      rw [Riemannian.volumeMeasure_apply_of_subset_source (g := g) he hAo.measurableSet hAU,
        ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' (e.isOpen_image_of_subset_source hAo hAU).measurableSet ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hdens p hp.1).2
    rw [← himg, Measure.addHaar_ball_center] at hle
    refine ENNReal.div_le_of_le_mul' ?_
    calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
        = (τ : ℝ≥0∞) ^ n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / τ)) := by
          conv_lhs => rw [← mul_div_cancel₀ r hτ0.ne']
          rw [Measure.addHaar_ball_mul_of_pos volume _ hτ0, finrank_euclideanSpace_fin,
            ENNReal.ofReal_pow hτ0.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ (τ : ℝ≥0∞) ^ n * (τ * Riemannian.volumeMeasure g A) := by gcongr
      _ = 2 * Riemannian.volumeMeasure g A := by
          rw [← mul_assoc, ← pow_succ, ← ENNReal.coe_pow, hτ2, ENNReal.coe_ofNat]
  · show Manifold.riemannianEDist (𝓡 n) q p < ENNReal.ofReal r
    refine (hdist q hq.1 p hp.1).1.trans_lt ?_
    have h : edist (φ q) (φ p) < ENNReal.ofReal (r / τ) := by
      rw [edist_dist, dist_comm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr').2 hp.2
    calc (τ : ℝ≥0∞) * edist (φ q) (φ p) < τ * ENNReal.ofReal (r / τ) :=
          ENNReal.mul_lt_mul_right (by exact_mod_cast (one_pos.trans hτ).ne') ENNReal.coe_ne_top h
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hτ0.le, mul_div_cancel₀ _ hτ0.ne']

/-- Up to a given radius `ρ` the volume of the balls of radius `r` of a closed Riemannian manifold
is at least a constant times `rⁿ`. -/
theorem exists_mul_pow_le_volume (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ κ > 0, ∀ (x : M), ∀ r ∈ Ioc 0 ρ,
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r) := by
  obtain ⟨r₀, h₀, h⟩ := exists_half_volume_le g
  set V := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2
  have hV : V ≠ 0 := (ENNReal.half_pos (Metric.measure_ball_pos volume _ one_pos).ne').ne'
  have hV' : V ≠ ⊤ := ENNReal.div_ne_top measure_ball_lt_top.ne two_ne_zero
  have hc : 0 < min 1 (r₀ / ρ) := lt_min one_pos (div_pos h₀ hρ)
  refine ⟨V.toReal * min 1 (r₀ / ρ) ^ n, mul_pos (ENNReal.toReal_pos hV hV') (pow_pos hc n),
    fun x r hr => ?_⟩
  have h1 : min 1 (r₀ / ρ) * r ≤ r₀ := by
    refine (mul_le_mul (min_le_right _ _) hr.2 hr.1.le (div_pos h₀ hρ).le).trans ?_
    rw [div_mul_cancel₀ _ hρ.ne']
  refine le_trans ?_ ((h x _ ⟨mul_pos hc hr.1, h1⟩).trans (measure_mono
    (Riemannian.ball_subset_ball g x (mul_le_of_le_one_left hr.1.le (min_le_left _ _)))))
  rw [Measure.addHaar_ball_of_pos volume _ (mul_pos hc hr.1), finrank_euclideanSpace_fin, mul_assoc,
    ← mul_pow, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV', mul_comm,
    mul_div_assoc]

end Published5
