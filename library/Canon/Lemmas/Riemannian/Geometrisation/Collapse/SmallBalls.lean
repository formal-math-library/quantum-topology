/-
Small balls near the anchors of collapse.
-/
import Canon.Lemmas.Riemannian.Flat.Volume
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Anchor
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.LocalGeometry
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Rescaling
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit
import Canon.Lemmas.Riemannian.Global.LocalComparison

/-!
# Small balls near anchors are Euclidean in volume

At a small multiple `ι s` of the radius of an anchor the balls near it have volume at least a
universal multiple of the cube of their radius, which does not feel the lower bound of the volume at
the anchor.  So a scale at which the balls are thin is not much smaller than nearby anchors.

Route: uniform normal charts after rescaling at failing anchors.

* `Riemannian.mul_pow_le_volume_real_ball_of_chart`: balls in a chart near the flat metric.
* `Geometrisation.exists_small_ball_volume`: small balls near anchors.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- In a chart with coefficients between a quarter and twice the Euclidean ones the balls about the
centre have a fixed multiple of the Euclidean volume. -/
theorem mul_pow_le_volume_real_ball_of_chart
    {χ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}
    (hχ : χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {p : M} {ρ t : ℝ} (ht : t ∈ Ioc 0 ρ)
    (hsrc : Metric.ball 0 ρ ⊆ χ.source) (h0 : χ 0 = p)
    (hlow : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ∀ v,
      4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric g.inner χ.symm y v v)
    (hup : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ∀ v,
      chartMetric g.inner χ.symm y v v ≤ 2 * ‖v‖ ^ 2) :
    (4 ^ n : ℝ)⁻¹ * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * t ^ n ≤
      (Riemannian.volumeMeasure g).real (Riemannian.ball g p t) := by
  have := isFiniteMeasure_volumeMeasure g
  have ht0 := ht.1
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (t / 2)
  have hB : B ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (by linarith [ht.2])
  have hI : IsMetricOn (fun _ : EuclideanSpace ℝ (Fin n) => (innerSL ℝ :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ u v => real_inner_comm v u,
      fun _ _ _ hu => real_inner_self_pos.2 hu⟩
  have himg : χ '' B ⊆ Riemannian.ball g p t := by
    rintro _ ⟨y, hy, rfl⟩
    have hseg : segment ℝ 0 y ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
      (convex_ball _ _).segment_subset (Metric.mem_ball_self (ht0.trans_le ht.2)) (hB hy)
    have h := riemannianEDist_le_of_chartMetric_segment g hχ (b := 3 / 2 * ‖y‖) (by positivity)
      (hseg.trans hsrc) fun w hw => by
        rw [sub_zero]
        exact (hup w (hseg hw) y).trans (by nlinarith [sq_nonneg ‖y‖])
    rw [h0] at h
    rw [mem_ball_zero_iff] at hy
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ht0).2 (by linarith [norm_nonneg y]))
  have hmain : ENNReal.ofReal (√4⁻¹ ^ n) * volume B ≤
      Riemannian.volumeMeasure g (χ '' B) := by
    have hG : chartMetric g.inner χ.symm =
        fun y : EuclideanSpace ℝ (Fin n) => comapForm (χ : EuclideanSpace ℝ (Fin n) → M) g y :=
      rfl
    have hpull : ∀ y ∈ χ.source, ∀ a b, g.inner (χ y) (mfderiv (𝓡 n) (𝓡 n) χ y a)
        (mfderiv (𝓡 n) (𝓡 n) χ y b) = chartMetric g.inner χ.symm y a b := fun y _ a b => by
      rw [hG]
      rfl
    have hsmooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ χ χ.source :=
      contMDiffOn_symm_of_mem_maximalAtlas hχ
    rw [volumeMeasure_image_eq_lintegral_gramDensity χ.open_source hsmooth
      (G := chartMetric g.inner χ.symm) hpull Metric.isOpen_ball.measurableSet (hB.trans hsrc)
      (χ.injOn.mono (hB.trans hsrc)),
      ← setLIntegral_const]
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
    have hsymm : ∀ a b, chartMetric g.inner χ.symm y a b = chartMetric g.inner χ.symm y b a :=
      fun a b => by
        rw [← hpull y (hsrc (hB hy)) a b, ← hpull y (hsrc (hB hy)) b a]
        exact g.symm _ _ _
    have h := Global.ofReal_mul_gramDensity_le (P := chartMetric g.inner χ.symm y)
      (c := (4 : ℝ)⁻¹) hI (mem_univ y) hsymm (by norm_num) fun v => by
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
        exact hlow y (hB hy) v
    rwa [Flat.gramDensity_innerSL, mul_one] at h
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (hmain.trans (measure_mono himg))
  rw [Measure.addHaar_ball_of_pos volume _ (half_pos ht0), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  rw [show √(4⁻¹ : ℝ) = 2⁻¹ from by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num, div_pow, inv_pow,
    show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp

end Riemannian

namespace Geometrisation

open Riemannian

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Small balls near anchors.** There is a universal `c₀` such that for every `A` there are `ι`
and `ε` so that, for large `n`, the balls of radius `t ≤ ι s` about points at distance less than
`A s` from an anchor of radius `s` have volume at least `c₀ t³`. -/
theorem exists_small_ball_volume : ∃ c₀ > (0 : ℝ), ∀ {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ},
    (∀ j, 0 < rbar j) → ∀ (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {φ : ℕ → ℕ}, Tendsto φ atTop atTop →
    (∀ n, HasLocalControl (g n) (φ n) rbar K) → ∀ {w : ℝ}, 0 < w → ∀ A : ℝ,
    ∃ ι > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z s, IsAnchor (g n) w ε z s →
      ∀ y ∈ Riemannian.ball (g n) z (A * s), ∀ t ∈ Ioc 0 (ι * s),
        c₀ * t ^ 3 ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) y t) := by
  refine ⟨(4 ^ 3 : ℝ)⁻¹ * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal,
    mul_pos (by norm_num) (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
      measure_ball_lt_top.ne), fun {rbar K} hrbar g {φ} hφ hctrl {w} hw A => ?_⟩
  by_contra! hneg
  have hfail : ∀ i : ℕ, ∃ n ≥ i, ∃ (z : M) (s : ℝ), IsAnchor (g n) w (1 / (i + 1 : ℝ)) z s ∧
      ∃ y ∈ Riemannian.ball (g n) z (A * s), ∃ t ∈ Ioc 0 (1 / (i + 1 : ℝ) * s),
        (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) y t) <
          (4 ^ 3 : ℝ)⁻¹ * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal * t ^ 3 :=
    fun i => frequently_atTop.1
      (hneg (1 / (i + 1 : ℝ)) (by positivity) (1 / (i + 1 : ℝ)) (by positivity)) i
  choose n hn z s hanchor y hy t ht hbad using hfail
  have hs : ∀ i, 0 < s i := fun i => (hanchor i).1.1
  have hε : ∀ i : ℕ, (0 : ℝ) < 1 / (i + 1 : ℝ) := fun i => by positivity
  have hε0 : Tendsto (fun i : ℕ => 1 / (i + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun i => (hs i).le) (fun i => (hanchor i).1.2) hε0
  have hφn : Tendsto (fun i => φ (n i)) atTop atTop :=
    hφ.comp (tendsto_atTop_mono hn tendsto_id)
  have hcurv := fun i => (hanchor i).2.1
  have hvol := fun i => (hanchor i).2.2
  have hsec := eventually_curvatureMemOn_rescaled (fun i => g (n i)) hs hε hε0 z hcurv
  obtain ⟨χ, ρ, hχ, hρ, hcentre, hlow, -, hup⟩ :=
    exists_uniform_charts (fun i => scaleMetric (g (n i)) ((s i)⁻¹ ^ 2)) z hw
      (le_volume_real_ball_rescaled (fun i => g (n i)) hs z hvol)
      (fun A => ⟨1, zero_le_one, hsec A one_pos⟩)
      (exists_eventually_derivSq_rescaled_le (fun i => g (n i)) hs hε hε0 z hcurv hvol hw hs0 hφn
        hrbar (fun i => hctrl (n i)))
  set m := ⌈A⌉₊
  obtain ⟨i, ⟨⟨hci, hli⟩, hui⟩, hρi⟩ := ((((hcentre m).and (hlow m)).and (hup m)).and
    (hε0.eventually (ge_mem_nhds (hρ m)))).exists
  have hsi := hs i
  have hy' : y i ∈ Riemannian.ball (scaleMetric (g (n i)) ((s i)⁻¹ ^ 2)) (z i) m := by
    rw [ball_rescaled hsi]
    refine ball_subset_ball (g (n i)) (z i) ?_ (hy i)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil A) hsi.le
  have h := mul_pow_le_volume_real_ball_of_chart (hχ i (y i)) (t := t i / s i)
    ⟨div_pos (ht i).1 hsi, ((div_le_iff₀ hsi).2 (ht i).2).trans hρi⟩ (hci _ hy').1 (hci _ hy').2
    (hli _ hy') (hui _ hy')
  rw [ball_rescaled hsi, mul_div_cancel₀ _ hsi.ne', volumeMeasure_scaleMetric (by positivity),
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_sq (inv_nonneg.2 hsi.le), div_pow, inv_pow, ← mul_div_assoc,
    div_le_iff₀ (by positivity), mul_comm ((s i ^ 3)⁻¹), mul_assoc,
    mul_assoc _ ((s i ^ 3)⁻¹), inv_mul_cancel₀ (by positivity), mul_one, ← mul_assoc] at h
  exact (hbad i).not_ge h

end Geometrisation
