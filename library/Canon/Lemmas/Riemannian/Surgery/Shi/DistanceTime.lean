/-
The distance from a point along a Ricci flow with bounded curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.MetricBound
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Cutoff

/-!
# Distances at different times of a flow

* `Riemannian.riemannianEDist_le_mul_of_inner_le_ball`: a comparison of two metrics on a ball
  compares the distances from its centre.
* `Riemannian.Shi.inner_le_exp_mul`: where `|Rm|² ≤ B` the metrics at times `s`, `t` differ at most
  by the factor `exp (2 n √B |t - s|)`.
* `Riemannian.Shi.truncDist`: the distance from `p`, cut at `R`.
* `Riemannian.Shi.truncDist_le_exp_mul`, `Riemannian.Shi.continuousOn_truncDist`: if `|Rm|² ≤ B`
  on the balls of radius `R` about `p`, it changes at most by the factor `exp (n √B |t - s|)` and is
  continuous in time and point.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Metrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- If `g' ≤ c² g` on the `g`-ball of radius `R` about `p`, the `g'`-distance from `p` to a point
of this ball is at most `c` times the `g`-distance. -/
theorem riemannianEDist_le_mul_of_inner_le_ball {c : ℝ} (hc : 0 < c) {p : M} {R : ℝ}
    (h : ∀ y ∈ ball g p R, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      g'.inner y v v ≤ c ^ 2 * g.inner y v v) {x : M} (hx : x ∈ ball g p R) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) p x) ≤ ENNReal.ofReal c *
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) p x) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist 𝓘(ℝ, E) p x < ENNReal.ofReal R at hx
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  have hc0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hL' : Manifold.riemannianEDist 𝓘(ℝ, E) p x < L / ENNReal.ofReal c := by
    rwa [ENNReal.lt_div_iff_mul_lt (.inl hc0) (.inl ENNReal.ofReal_ne_top), mul_comm]
  obtain ⟨γ, hγ0, hγ1, hγ, hγlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt (lt_min hx hL')
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball g p R := fun t ht =>
    ((Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl
      ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt
      (hγlen.trans_le (min_le_left _ _))
  refine le_trans ?_ (ENNReal.mul_le_of_le_div' (hγlen.le.trans (min_le_right _ _)))
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  have key : (∫⁻ t in Icc (0 : ℝ) 1,
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ)) ≤
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal c * ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ₑ := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [enorm_tangentSpace_eq g', enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (h _ (hstay t ht) _)).trans_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  refine le_trans ?_ key
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  rw [← Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  exact Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one

end Metrics

namespace Shi

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {a b B R : ℝ}

/-- **The metrics at two times.** Where `|Rm|² ≤ B` they differ at most by the factor
`exp (2 n √B |t - s|)`. -/
theorem inner_le_exp_mul (hg : IsRicciFlowOn g (Icc a b)) {x : M}
    (hB : ∀ r ∈ Icc a b, Global.derivSq (g r) 0 x ≤ B) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (v : TangentSpace (𝓡 n) x) :
    (g t).inner x v v ≤ Real.exp (2 * (n * √B) * |t - s|) * (g s).inner x v v := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hG := hg.isFlowOn_chart he
  have hC : ∀ r ∈ Icc a b, Coord.compSq (chartMetric (g r).inner e)
      (Coord.ricComp (chartMetric (g r).inner e)) (e x) ≤ (n : ℝ) ^ 2 * B := fun r hr =>
    (Coord.compSq_covIter_ricComp_le (hG.isMetricOn r) (e.map_source hx) 0).trans
      (mul_le_mul_of_nonneg_left (hB r hr) (sq_nonneg _))
  have h := hG.apply_le_exp_mul subset_rfl (e.map_source hx) hC hs ht
    (mfderiv (𝓡 n) (𝓡 n) e x v)
  rw [chartMetric_apply_mfderiv (g t) he hx, chartMetric_apply_mfderiv (g s) he hx,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)] at h
  exact h

/-- The distance from `p`, cut at `R`. -/
noncomputable def truncDist (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (p : M) (R : ℝ) (x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  (min (Manifold.riemannianEDist (𝓡 n) p x) (ENNReal.ofReal R)).toReal

variable (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (p : M)

/-- The cut distance is at most the cut. -/
theorem truncDist_le (hR : 0 ≤ R) (x : M) : truncDist h p R x ≤ R :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
    (ENNReal.toReal_ofReal hR)

/-- A point at cut distance less than `R` lies in the ball of radius `R`. -/
theorem mem_ball_of_truncDist_lt (hR : 0 ≤ R) {x : M} (hx : truncDist h p R x < R) :
    x ∈ ball h p R := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) p x < ENNReal.ofReal R
  by_contra hle
  exact hx.ne (by rw [truncDist, min_eq_right (not_lt.1 hle), ENNReal.toReal_ofReal hR])

/-- The cut distance is continuous. -/
theorem continuous_truncDist (R : ℝ) : Continuous (truncDist h p R) :=
  continuous_of_lipschitz h (ofReal_abs_toReal_min_riemannianEDist_sub_le h p R)

variable {p}

/-- **The distances at two times.** If `|Rm|² ≤ B` on the balls of radius `R` about `p`, the cut
distances differ at most by the factor `exp (n √B |t - s|)`. -/
theorem truncDist_le_exp_mul (hg : IsRicciFlowOn g (Icc a b)) {K : Set M}
    (hball : ∀ r ∈ Icc a b, ball (g r) p R ⊆ K)
    (hB : ∀ r ∈ Icc a b, ∀ x ∈ K, Global.derivSq (g r) 0 x ≤ B) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (x : M) :
    truncDist (g t) p R x ≤ Real.exp (n * √B * |t - s|) * truncDist (g s) p R x := by
  set c := Real.exp (n * √B * |t - s|) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : 1 ≤ ENNReal.ofReal c :=
    ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  rw [← ENNReal.toReal_ofReal hc0.le, truncDist, truncDist, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))) ?_
  rw [mul_min]
  refine le_min ?_ ((min_le_right _ _).trans (le_mul_of_one_le_left (zero_le) hc1))
  by_cases hx : x ∈ ball (g s) p R
  · refine (min_le_left _ _).trans (riemannianEDist_le_mul_of_inner_le_ball (g s) (g t) hc0
      (fun y hy v => ?_) hx)
    refine (inner_le_exp_mul hg (fun r hr => hB r hr y (hball s hs hy)) hs ht v).trans_eq ?_
    rw [hc, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  · exact (min_le_right _ _).trans ((not_lt.1 hx).trans (le_mul_of_one_le_left (zero_le) hc1))

/-- If `|Rm|² ≤ B` on the balls of radius `R` about `p`, the cut distance is continuous in time
and point. -/
theorem continuousOn_truncDist (hR : 0 ≤ R) (hg : IsRicciFlowOn g (Icc a b)) {K : Set M}
    (hball : ∀ r ∈ Icc a b, ball (g r) p R ⊆ K)
    (hB : ∀ r ∈ Icc a b, ∀ x ∈ K, Global.derivSq (g r) 0 x ≤ B) :
    ContinuousOn (Function.uncurry fun r => truncDist (g r) p R) (Icc a b ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  set w : ℝ → ℝ := fun r => Real.exp (n * √B * |r - t|) - 1
  set f := truncDist (g t) p R
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : Tendsto (fun q : ℝ × M => w q.1 * R + |f q.2 - f x|)
      (𝓝[Icc a b ×ˢ univ] (t, x)) (𝓝 0) := by
    have hf : Continuous f := continuous_truncDist (g t) p R
    have : Continuous (fun q : ℝ × M => w q.1 * R + |f q.2 - f x|) := by fun_prop
    have := (this.continuousWithinAt (s := Icc a b ×ˢ univ) (x := (t, x))).tendsto
    simpa [w] using this
  filter_upwards [h1.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with ⟨r, y⟩ hq hr
  have e1 := truncDist_le_exp_mul hg hball hB ht hr.1 y
  have e2 := truncDist_le_exp_mul hg hball hB hr.1 ht y
  rw [abs_sub_comm t r] at e2
  have hw : 0 ≤ w r := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have b1 := mul_le_mul_of_nonneg_left (truncDist_le (g t) p hR y) hw
  have b2 := mul_le_mul_of_nonneg_left (truncDist_le (g r) p hR y) hw
  have b3 : |truncDist (g r) p R y - f y| ≤ w r * R := by
    simp only [w, f] at *
    rw [abs_le]
    constructor <;> nlinarith
  refine lt_of_le_of_lt ?_ hq
  exact (abs_sub_le _ (f y) _).trans (add_le_add b3 le_rfl)

end Shi

end Riemannian
