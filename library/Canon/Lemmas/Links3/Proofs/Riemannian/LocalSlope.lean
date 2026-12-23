/-
The local slope of a function on a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.AlmostIsometricChart
import Canon.Lemmas.Riemannian.Cutoff.Slope
import Canon.Lemmas.Riemannian.Geodesic.NormalBall
import Canon.Published3.Analysis.LocalLipschitz

/-!
# The local slope of a function on a Riemannian manifold

The proofs say in charts that a function on a Riemannian manifold has slope at most one at a point:
to first order it changes by at most the length of the displacement. For the Riemannian distance
this means that the local Lipschitz constant at the point is at most one.

## Main results

* `Published3.Links.LocalSlope.eventually_edist_eq`: to first order the Riemannian distance from a
  point is the length of the displacement in a chart.
* `Published3.Links.LocalSlope.hasSlopeLE_iff`: the two notions agree.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Published3.Links.LocalSlope

open _root_.Riemannian
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.Riemannian.Coord (Space)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {e : OpenPartialHomeomorph M (Space n)} {p : M}

/-- In a chart the length of a vector at a point is the norm of its image under a linear
automorphism of the coordinates, and comparable with the norm of the vector. -/
theorem exists_sqrt_chartMetric_eq (he : e ∈ atlas (Space n) M) (hp : p ∈ e.source) :
    ∃ (L : Space n →L[ℝ] Space n) (K : ℝ), 0 < K ∧
      (∀ v, √(chartMetric g.inner e (e p) v v) = ‖L v‖) ∧
      (∀ v, ‖L v‖ ≤ K * ‖v‖) ∧ ∀ v, ‖v‖ ≤ K * ‖L v‖ := by
  obtain ⟨L, hL, -⟩ := Coord.exists_normalising (isMetricOn_chartMetric g he) (e.map_source hp)
  refine ⟨L, max ‖(L : Space n →L[ℝ] Space n)‖ ‖(L.symm : Space n →L[ℝ] Space n)‖ + 1,
    by positivity, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [← hL, Real.sqrt_sq (norm_nonneg _)]
    rfl
  · exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (lt_add_one _).le) (norm_nonneg _))
  · have h := (L.symm : Space n →L[ℝ] Space n).le_opNorm (L v)
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (lt_add_one _).le) (norm_nonneg _))

/-- To first order the Riemannian distance from a point is the length of the displacement in a
chart, for the metric at the point. -/
theorem eventually_edist_eq
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, edist x y = Manifold.riemannianEDist (𝓡 n) x y)
    (he : e ∈ atlas (Space n) M) (hp : p ∈ e.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (e p), ∃ d : ℝ, 0 ≤ d ∧ edist (e.symm z) p = ENNReal.ofReal d ∧
      |d - √(chartMetric g.inner e (e p) (z - e p) (z - e p))| ≤ ε * ‖z - e p‖ := by
  obtain ⟨L, K, hK, hN, hLK, hLK'⟩ := exists_sqrt_chartMetric_eq (g := g) he hp
  obtain ⟨r, Ex, Lg, hX⟩ := exists_isExpNear (isMetricOn_chartMetric g he) (e.map_source hp)
  have hc : e p ∈ ball (e p) r := mem_ball_self hX.pos
  -- to first order the exponential map is a translation
  have hA : HasFDerivAt (fun v => Ex (e p, v)) (ContinuousLinearMap.id ℝ (Space n)) 0 := by
    have h := hX.hasFDerivAt hc (mem_ball_self hX.pos)
    have h1 : fderiv ℝ (fun v => Ex (e p, v)) 0 = ContinuousLinearMap.id ℝ (Space n) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 := hX.deriv_eq hc (v := v) (t := 0) (by simpa using hX.pos)
      rw [hX.deriv_zero _ hc, zero_smul] at h2
      exact h2.symm
    rwa [h1] at h
  set η : ℝ := min (1 / 2) (ε / (2 * K))
  have hη : 0 < η := lt_min one_half_pos (by positivity)
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff_ball.1 (hA.isLittleO.def hη)
  have hm : 0 < min r δ := lt_min hX.pos hδ
  set ρ : ℝ := min r δ / (2 * K)
  have hρ : 0 < ρ := by positivity
  have hρm : ∀ v, ‖L v‖ ≤ ρ → ‖v‖ < min r δ := fun v hv => by
    have h1 := (hLK' v).trans (mul_le_mul_of_nonneg_left hv hK.le)
    have h2 : K * ρ = min r δ / 2 := by
      simp only [ρ]
      field_simp
    linarith
  have hsymm : Tendsto (fun z => edist p (e.symm z)) (𝓝 (e p)) (𝓝 0) := by
    have h := (continuous_const.edist continuous_id : Continuous fun y : M => edist p y).tendsto p
    rw [edist_self] at h
    exact h.comp (e.tendsto_symm hp)
  filter_upwards [e.open_target.mem_nhds (e.map_source hp),
    hsymm.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hρ))] with z hz hzρ
  rw [hd] at hzρ
  nth_rw 1 [← e.left_inv hp] at hzρ
  obtain ⟨v, hv, hzv, hdv⟩ := hX.exists_eq_exp_of_edist_lt g he hc
    (fun v hv => mem_ball_zero_iff.2 ((hρm v (hN v ▸ hv)).trans_le (min_le_left _ _))) hzρ
  rw [hdv, hN, ENNReal.ofReal_lt_ofReal_iff hρ] at hzρ
  rw [hN, e.left_inv hp] at hdv
  have hzE : z = Ex (e p, v) := e.symm.injOn hz (hX.mem hc hv) hzv
  refine ⟨‖L v‖, norm_nonneg _, by rw [edist_comm, hd, hdv], ?_⟩
  have h1 := hδA v (mem_ball_zero_iff.2 ((hρm v hzρ.le).trans_le (min_le_right _ _)))
  rw [hX.map_zero _ hc, sub_zero, ← hzE, ContinuousLinearMap.id_apply] at h1
  have h2 : ‖v‖ ≤ 2 * ‖z - e p‖ := by
    have h3 : ‖v‖ - ‖z - e p‖ ≤ ‖z - e p - v‖ :=
      (norm_sub_norm_le v (z - e p)).trans_eq (norm_sub_rev _ _)
    have h4 : η * ‖v‖ ≤ 1 / 2 * ‖v‖ := by gcongr; exact min_le_left _ _
    linarith
  rw [hN]
  calc |‖L v‖ - ‖L (z - e p)‖| ≤ ‖L (z - e p - v)‖ := by
        rw [map_sub L (z - e p) v, norm_sub_rev]
        exact abs_norm_sub_norm_le (L v) (L (z - e p))
    _ ≤ K * (η * ‖v‖) := (hLK _).trans (by gcongr)
    _ ≤ K * (ε / (2 * K) * (2 * ‖z - e p‖)) := by gcongr; exact min_le_right _ _
    _ = ε * ‖z - e p‖ := by field_simp

/-- **Slope at most one.** A function on a Riemannian manifold has slope at most one at a point in
the sense of the proofs exactly when its local Lipschitz constant for the Riemannian distance is at
most one there. -/
theorem hasSlopeLE_iff
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, edist x y = Manifold.riemannianEDist (𝓡 n) x y) {f : M → ℝ} :
    HasSlopeLE g f p ↔ localLipschitz f p ≤ 1 := by
  rw [localLipschitz, limsup_le_iff]
  constructor
  · intro h κ hκ
    obtain ⟨a, ha, haκ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hκ
    have ha1 : (1 : ℝ) < a := by exact_mod_cast ha
    set e := chartAt (Space n) p
    have he : e ∈ atlas (Space n) M := chart_mem_atlas _ p
    have hp : p ∈ e.source := mem_chart_source _ p
    obtain ⟨L, K, hK, hN, -, hKN⟩ := exists_sqrt_chartMetric_eq (g := g) he hp
    set δ : ℝ := min (1 / (2 * K)) ((a - 1) / (4 * K))
    have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.2 ha1) (by positivity))
    have h3 : δ * K ≤ 1 / 2 := by
      calc δ * K ≤ 1 / (2 * K) * K := by gcongr; exact min_le_left _ _
        _ = 1 / 2 := by field_simp
    have h4 : δ * K ≤ (a - 1) / 4 := by
      calc δ * K ≤ (a - 1) / (4 * K) * K := by gcongr; exact min_le_right _ _
        _ = (a - 1) / 4 := by field_simp
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [e.open_source.mem_nhds hp, (e.continuousAt hp).eventually
      ((eventually_edist_eq hd he hp hδ).and (h e he hp δ hδ))] with y hy ⟨⟨d, hd0, hyd, hdN⟩, hf⟩
    rw [e.left_inv hy] at hyd hf
    rw [hN] at hdN hf
    refine lt_of_le_of_lt (ENNReal.div_le_of_le_mul ?_) haκ
    rw [edist_dist, Real.dist_eq, hyd, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul a.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : δ * ‖e y - e p‖ ≤ δ * K * ‖L (e y - e p)‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hKN _) hδ.le
    have h5 := (abs_le.1 hdN).1
    have h6 := norm_nonneg (L (e y - e p))
    have h7 : ‖L (e y - e p)‖ ≤ 2 * d := by nlinarith
    nlinarith
  · intro h e he hp ε hε
    obtain ⟨L, K, hK, hN, hNK, -⟩ := exists_sqrt_chartMetric_eq (g := g) he hp
    set s : ℝ := min 1 (ε / (2 * K))
    have hs : 0 < s := lt_min one_pos (by positivity)
    filter_upwards [eventually_edist_eq hd he hp (ε := ε / 4) (by positivity),
      (e.tendsto_symm hp).eventually (eventually_nhdsWithin_iff.1
        (h (ENNReal.ofReal (1 + s)) (by simpa using hs)))] with z ⟨d, hd0, hzd, hdN⟩ hz
    rw [hN] at hdN ⊢
    rcases eq_or_ne (e.symm z) p with hzp | hzp
    · rw [hzp, sub_self, abs_zero]
      positivity
    · have h2 := (ENNReal.div_le_iff (by simpa using hzp)
        (by rw [hzd]; exact ENNReal.ofReal_ne_top)).1 (hz hzp).le
      rw [edist_dist, Real.dist_eq, hzd, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      have h3 : s * ‖L (z - e p)‖ ≤ ε / 2 * ‖z - e p‖ := by
        calc s * ‖L (z - e p)‖ ≤ ε / (2 * K) * (K * ‖z - e p‖) := by
              gcongr
              exacts [min_le_right _ _, hNK _]
          _ = ε / 2 * ‖z - e p‖ := by field_simp
      have h4 := (abs_le.1 hdN).2
      have h5 : s ≤ 1 := min_le_left _ _
      have h6 := mul_nonneg hε.le (norm_nonneg (z - e p))
      nlinarith

end Published3.Links.LocalSlope
