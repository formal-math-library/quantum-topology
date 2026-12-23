/-
Covers without four common points of a collapsed Riemannian 3-manifold.
-/
import Canon.Lemmas.Riemannian.AlmostIsometricChart
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Geometrisation.CollapseCover.Scale
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# The collapse cover of a Riemannian manifold

Small balls of a Riemannian manifold have at least a universal multiple of the Euclidean volume, so
on a compact connected Riemannian 3-manifold a slowly varying scale at which the balls double and
have little volume gives a finite open cover without four common points.

## Main results

* `CollapseCover.exists_mul_pow_le_volume_ball`: the universal density at small radii.
* `CollapseCover.exists_riemannian_cover_of_scale`: the cover.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

namespace CollapseCover

section Density

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [RegularSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Balls of small radius have at least a universal multiple of the Euclidean volume. -/
theorem exists_mul_pow_le_volume_ball (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 ε, ENNReal.ofReal (ρ ^ n) *
      ((2 ^ (n + 1))⁻¹ * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
        Riemannian.volumeMeasure g (Riemannian.ball g x ρ) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨e, he, L, U, hU, hxU, hUe, hdist, hdens⟩ :=
    Riemannian.exists_almostIsometric_chart g x (τ := 2) one_lt_two
  set φ : M → EuclideanSpace ℝ (Fin n) := fun p => L (e p)
  obtain ⟨s, hs, hsU⟩ : ∃ s > 0, Metric.ball (φ x) s ⊆ φ '' U := by
    refine Metric.isOpen_iff.1 ?_ _ (mem_image_of_mem φ hxU)
    rw [show φ '' U = L '' (e '' U) by rw [image_image]]
    exact L.toHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source hU hUe)
  set ρ := min ε s
  have hρ : 0 < ρ := lt_min hε hs
  set A := U ∩ φ ⁻¹' Metric.ball (φ x) (ρ / 2)
  have hφA : φ '' A = Metric.ball (φ x) (ρ / 2) := by
    rw [image_inter_preimage, inter_eq_right]
    exact (Metric.ball_subset_ball (by linarith [min_le_right ε s])).trans hsU
  have hAU : A ⊆ e.source := inter_subset_left.trans hUe
  have hAo : IsOpen A :=
    ((L.continuous.comp_continuousOn e.continuousOn).mono hUe).isOpen_inter_preimage hU
      Metric.isOpen_ball
  refine ⟨ρ, ⟨hρ, min_le_left _ _⟩, le_trans ?_ (measure_mono (s := A) fun p hp => ?_)⟩
  · set D := ENNReal.ofReal
      |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|
    have himg : volume (Metric.ball (φ x) (ρ / 2)) = D * volume (e '' A) := by
      rw [← hφA, show φ '' A = L '' (e '' A) by rw [image_image],
        Measure.addHaar_image_continuousLinearEquiv]
      rfl
    have hle : D * volume (e '' A) ≤ 2 * Riemannian.volumeMeasure g A := by
      rw [Riemannian.volumeMeasure_apply_of_subset_source (g := g) he hAo.measurableSet hAU,
        ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine setLIntegral_mono' (e.isOpen_image_of_subset_source hAo hAU).measurableSet ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (hdens p hp.1).2
    rw [← himg, Measure.addHaar_ball_of_pos volume _ (half_pos hρ), finrank_euclideanSpace_fin,
      div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num) (p := 2),
      ENNReal.ofReal_ofNat] at hle
    refine le_trans (le_of_eq ?_) ((ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).2 hle)
    rw [pow_succ, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), div_eq_mul_inv]
    ring
  · show Manifold.riemannianEDist (𝓡 n) x p < ENNReal.ofReal ρ
    refine (hdist x hxU p hp.1).1.trans_lt ?_
    have h : edist (φ p) (φ x) < ENNReal.ofReal (ρ / 2) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).2 hp.2
    rw [edist_comm]
    calc ((2 : ℝ≥0) : ℝ≥0∞) * edist (φ p) (φ x) < (2 : ℝ≥0) * ENNReal.ofReal (ρ / 2) :=
          ENNReal.mul_lt_mul_right (by simp) ENNReal.coe_ne_top h
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by simp)]
          simp [mul_div_cancel₀]

end Density

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **The collapse cover.**  For each doubling constant `C` there is `δ > 0` such that a scale that
varies slowly, at which balls of any metric double by at most `C` and have volume at most
`δ r ^ 3`, gives a finite open cover in doubled balls, no four members meeting, with a chosen ball in one member. -/
theorem exists_riemannian_cover_of_scale (C : ℝ) :
    ∃ δ > 0, ∀ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (r : M → ℝ), (∀ y, 0 < r y) →
      (∀ (y z : M) (ρ : ℝ), z ∈ Riemannian.ball g y ρ → |r y - r z| ≤ ρ / 16) →
      (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (21 * r y)) ≤
        C * (Riemannian.volumeMeasure g).real (Riemannian.ball g y (r y / 4))) →
      (∀ y, (Riemannian.volumeMeasure g).real (Riemannian.ball g y (4 * r y)) ≤ δ * r y ^ 3) →
      ∀ x₀ : M, ∃ (n : ℕ) (U : Fin (n + 1) → Set M) (x : Fin (n + 1) → M),
        x 0 = x₀ ∧ (∀ i, IsOpen (U i)) ∧ (∀ y, ∃ i, y ∈ U i) ∧
        (∀ i, U i ⊆ Riemannian.ball g (x i) (2 * r (x i))) ∧
        Riemannian.ball g x₀ (r x₀) ⊆ U 0 ∧
        (∀ i ≠ 0, Disjoint (U i) (closure (Riemannian.ball g x₀ (r x₀)))) ∧
        ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅ := by
  set c₀ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal / 16
  have hc₀ : 0 < c₀ := by
    have : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  refine ⟨c₀ / (4096 * |C| ^ 3 + 1), by positivity, fun g r hr hlip hdouble hthin x₀ => ?_⟩
  obtain ⟨m, hm, hd⟩ := Riemannian.exists_metricSpace g
  let m' : MetricSpace M := m.replaceTopology hm.symm
  have hball : ∀ x ρ, Riemannian.ball g x ρ = Metric.ball x ρ := Riemannian.ball_eq_metricBall hd
  simp only [hball] at hlip hdouble hthin ⊢
  have := Riemannian.isFiniteMeasure_volumeMeasure g
  have hlip' : ∀ y z, |r y - r z| ≤ dist y z / 16 := fun y z =>
    le_of_forall_gt_imp_ge_of_dense fun a ha => by
      have h := hlip y z (16 * a) (Metric.mem_ball'.2 (by linarith))
      linarith
  have hdens : ∀ y, ∀ ε > 0, ∃ ρ ∈ Ioc 0 ε,
      c₀ * ρ ^ 3 ≤ (Riemannian.volumeMeasure g).real (Metric.closedBall y ρ) := fun y ε hε => by
    obtain ⟨ρ, hρ, h⟩ := exists_mul_pow_le_volume_ball g y hε
    refine ⟨ρ, hρ, ?_⟩
    rw [hball] at h
    refine le_trans (le_of_eq ?_) ((ENNReal.toReal_mono (measure_ne_top _ _) h).trans
      (measureReal_mono Metric.ball_subset_closedBall))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.1.le 3), ENNReal.toReal_mul]
    norm_num [c₀]
    ring
  obtain ⟨n, U, x, hx, hUo, hcov, hUb, h0, hmiss, hfour⟩ :=
    exists_cover_of_scale (Riemannian.volumeMeasure g) r hr hlip' (C := |C|) (c := c₀)
      (δ := c₀ / (4096 * |C| ^ 3 + 1)) hc₀ hdens
      (fun y => (measureReal_mono (Metric.closedBall_subset_ball (by linarith [hr y]))).trans
        ((hdouble y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) measureReal_nonneg)))
      (fun y => (measureReal_mono (Metric.closedBall_subset_ball (by linarith [hr y]))).trans
        (hthin y))
      (by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith [hc₀]) x₀
  exact ⟨n, U, x, hx, hUo, hcov, hUb, Metric.ball_subset_closedBall.trans h0,
    fun i hi => (hmiss i hi).mono_right Metric.closure_ball_subset_closedBall, hfour⟩

end CollapseCover
