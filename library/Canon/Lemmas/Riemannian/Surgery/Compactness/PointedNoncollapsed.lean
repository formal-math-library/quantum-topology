/-
Non-collapsing along a pointed limit.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov

/-!
# What pointed limits inherit

Along a pointed limit through embeddings the norms of the covariant derivatives of the curvature
converge uniformly on compact sets. If, at every bounded distance from the base points and on
scales up to `r`, the balls with `|Rm| ≤ s⁻²` have volume at least `κ sⁿ`, then so has every
such ball of radius `r` of the limit, with the same constant.

* `Riemannian.IsPointedLimit.eventually_abs_derivSq_sub_lt`.
* `Riemannian.IsPointedLimit.eventually_curvatureNorm_le`: strict bounds pass to the sequence.
* `Riemannian.IsPointedLimit.noncollapsed_of_bounded`, `noncollapsed_of_isComplete`: non-collapsing
  at bounded distance and scale suffices.
* `Riemannian.IsPointedLimit.noncollapsed`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {ι : Type*}

section Curvature

variable {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **The norms of the derivatives of the curvature converge uniformly on compact sets.** -/
theorem IsPointedLimit.eventually_abs_derivSq_sub_lt (hF : IsPointedLimit l g x h p F) {K : Set H}
    (hK : IsCompact K) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ y ∈ K, |Global.derivSq (g i) k (F i y) - Global.derivSq h k y| < η := by
  refine hK.induction_on
    (p := fun S => ∀ᶠ i in l, ∀ y ∈ S, |Global.derivSq (g i) k (F i y) - Global.derivSq h k y| < η)
    (Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' y hy
      exact hy.elim (hi y) (hi' y)) fun y hy => ?_
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_chart y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  obtain ⟨V, hV, hyV, -, -, hd⟩ := Coord.tendstoNear_derivSq (hF.tendstoNear y)
    (hev.mono fun i hi => hi.1)
    (isMetricOn_of_subset (isMetricOn_chartMetric h hc) hWo hWt) hyW k
  refine ⟨c.source ∩ c ⁻¹' (W ∩ V), mem_nhdsWithin_of_mem_nhds
    ((c.isOpen_inter_preimage (hWo.inter hV)).mem_nhds ⟨mem_chart_source _ y, hyW, hyV⟩), ?_⟩
  filter_upwards [hev, (hd 0).eventually_norm_sub_lt hη] with i hi hi' u hu
  set c' := chartAt (Space n) (F i u)
  have hc' : c' ∈ atlas (Space n) (M i) := chart_mem_atlas _ _
  have hw : F i (c.symm (c u)) ∈ c'.source := by
    rw [c.left_inv hu.1]; exact mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := hi.2 (c u) hu.2.1 c' hc' hw
  have h1 := Coord.derivSq_pullback hi.1 (isMetricOn_chartMetric (g i) hc') hu.2.1
    (c'.map_source hw) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp k
  have h2 : (c' ∘ F i ∘ c.symm) (c u) = c' (F i u) :=
    congrArg (fun a => c' (F i a)) (c.left_inv hu.1)
  rw [h2] at h1
  rw [Global.derivSq_eq h hc hu.1, Global.derivSq_eq (g i) hc' (mem_chart_source _ (F i u)),
    ← h1]
  simpa [Real.norm_eq_abs] using hi' (c u) hu.2.2

/-- A strict bound for the norm of the curvature of the limit on a compact set passes to the
sequence. -/
theorem IsPointedLimit.eventually_curvatureNorm_le (hF : IsPointedLimit l g x h p F) {K : Set H}
    (hK : IsCompact K) {a : ℝ} (ha : ∀ y ∈ K, curvatureNorm h y < a) :
    ∀ᶠ i in l, ∀ y ∈ K, curvatureNorm (g i) (F i y) ≤ a := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y)
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne
    (Global.contMDiff_derivSq h 0).continuous.continuousOn
  have h1 := ha z hz
  rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
  have ha0 : 0 < a := (Real.sqrt_nonneg _).trans_lt h1
  have h2 : Global.derivSq h 0 z < a ^ 2 := (Real.sqrt_lt' ha0).1 h1
  filter_upwards [hF.eventually_abs_derivSq_sub_lt hK 0 (sub_pos.2 h2)] with i hi y hy
  rw [Global.curvatureNorm_eq_sqrt_derivSq_zero, Real.sqrt_le_left ha0.le]
  have h3 : Global.derivSq h 0 y ≤ Global.derivSq h 0 z := hmax hy
  linarith [(abs_lt.1 (hi y hy)).2]

end Curvature

section Metric

variable {H : Type*} [MetricSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H] [ProperSpace H] [MeasurableSpace H] [BorelSpace H]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {l : Filter ι} [l.NeBot]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **Non-collapsing is inherited** from bounded distances and scales, with the same constant. -/
theorem IsPointedLimit.noncollapsed_of_bounded (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b))
    {κ r : ℝ} (hnc : ∀ A : ℝ, ∀ᶠ i in l, ∀ z ∈ ball (g i) (x i) A, ∀ s, 0 < s → s ≤ r →
      (∀ w ∈ ball (g i) z s, curvatureNorm (g i) w ≤ (s ^ 2)⁻¹) →
      ENNReal.ofReal (κ * s ^ n) ≤ Riemannian.volumeMeasure (g i) (ball (g i) z s))
    (y : H) (hr : 0 < r) (hb : ∀ w ∈ ball h y r, curvatureNorm h w ≤ (r ^ 2)⁻¹) :
    ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure h (ball h y r) := by
  have hball := ball_eq_metricBall (g := h) hd
  have hnn : ∀ (w : H) (u : TangentSpace (𝓡 n) w), 0 ≤ h.inner w u u := fun w u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (h.pos w u hu).le
  -- the inequality up to a factor tending to one
  suffices key : ∀ θ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (θ ^ n * (κ * (θ * (θ * r)) ^ n)) ≤
        Riemannian.volumeMeasure h (ball h y r) by
    have hlim : Tendsto (fun θ : ℝ => ENNReal.ofReal (θ ^ n * (κ * (θ * (θ * r)) ^ n)))
        (𝓝[<] 1) (𝓝 (ENNReal.ofReal (κ * r ^ n))) := by
      have h1 : Continuous fun θ : ℝ => ENNReal.ofReal (θ ^ n * (κ * (θ * (θ * r)) ^ n)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) key)
  rintro θ ⟨hθ0, hθ1⟩
  set B : Set H := Metric.closedBall y (θ * r)
  obtain ⟨O, -, hKO, hOc, hev⟩ := hF.eventually_exists_openPartialHomeomorph
    ((isCompact_closedBall y (θ * r)).union (isCompact_closedBall p (dist p y + 1)))
  have hKc : ∀ w ∈ B, curvatureNorm h w < ((θ * r) ^ 2)⁻¹ := fun w hw => by
    refine (hb w ?_).trans_lt (inv_strictAnti₀ (by positivity) ?_)
    · rw [hball]
      exact Metric.closedBall_subset_ball (mul_lt_of_lt_one_left hr hθ1) hw
    · exact pow_lt_pow_left₀ (mul_lt_of_lt_one_left hr hθ1) (by positivity) two_ne_zero
  obtain ⟨i, hi, hbase, ⟨Φ, hΦs, hΦF, hΦ⟩, hcl, hcurv⟩ :=
    ((hnc ((dist p y + 1) / θ)).and (hF.base.and (hev.and
      ((hF.eventually_abs_comapForm_sub_le hOc
        (show 0 < 1 - θ ^ 2 by nlinarith)).and
      (hF.eventually_curvatureNorm_le (isCompact_closedBall y (θ * r)) hKc))))).exists
  have hb' : ∀ w ∈ Φ.source, ∀ u : TangentSpace (𝓡 n) w,
      θ ^ 2 * h.inner w u u ≤ Global.comapForm (g i) Φ w u u ∧
      Global.comapForm (g i) Φ w u u ≤ θ⁻¹ ^ 2 * h.inner w u u := fun w hw u => by
    have h0 : |Global.comapForm (g i) Φ w u u - h.inner w u u| ≤
        (1 - θ ^ 2) * h.inner w u u := by
      rw [hΦF]
      exact hcl w (subset_closure (hΦs ▸ hw)) u
    have h1 := abs_le.1 h0
    have h2 : (1 : ℝ) + (1 - θ ^ 2) ≤ θ⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - θ ^ 2)]
    have h3 := mul_le_mul_of_nonneg_right h2 (hnn w u)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hBs : B ⊆ Φ.source := fun w hw => hΦs ▸ hKO (Or.inl hw)
  -- the centre is at bounded distance from the base point
  have hmem : Φ y ∈ ball (g i) (x i) (((dist p y + 1) / θ)) := by
    let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun x : M i => TangentSpace (𝓡 n) x) :=
      ⟨(g i).toRiemannianMetric⟩
    have h1 := riemannianEDist_map_le (g := h) (h := g i) (Φ := Φ) (p := p)
      (R := ENNReal.ofReal (dist p y + 1)) (q := y) hΦ (inv_nonneg.2 hθ0.le)
      (fun w hw u => (hb' w hw u).2)
      (fun w hw => hΦs ▸ hKO (Or.inr (Metric.mem_closedBall'.2 (by
        rw [hd] at hw
        exact (ENNReal.ofReal_lt_ofReal_iff'.1 hw).1.le))))
      (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
    rw [hd, ← ENNReal.ofReal_mul (inv_nonneg.2 hθ0.le)] at h1
    rw [Riemannian.ball, mem_ofPred_eq, ← hbase, ← hΦF]
    refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (inv_pos.2 hθ0)
  have hsub : ball h y (θ * r) ⊆ B := by
    rw [hball]
    exact Metric.ball_subset_closedBall
  -- the curvature on the small ball about it
  have hcurv' : ∀ w ∈ ball (g i) (Φ y) (θ * (θ * r)),
      curvatureNorm (g i) w ≤ ((θ * (θ * r)) ^ 2)⁻¹ := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt (g := h) (h := g i) (Φ := Φ)
      (p := y) (R := ENNReal.ofReal (θ * r)) hΦ hθ0 (fun w hw u => (hb' w hw u).1)
      (isCompact_closedBall y (θ * r)) hBs (fun w hw => hsub hw) (z := w)
      (by rw [← ENNReal.ofReal_mul hθ0.le]; exact hw)
    rw [hΦF]
    refine (hcurv q (hsub hq)).trans (inv_anti₀ (by positivity) ?_)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) hθ1.le) 2
  -- the volumes
  have h4 := (hi (Φ y) hmem (θ * (θ * r)) (by positivity) (le_trans
    (mul_le_of_le_one_left (by positivity) hθ1.le)
    (mul_le_of_le_one_left hr.le hθ1.le)) hcurv').trans
    (volumeMeasure_ball_le_mul (g := h) (h := g i) (Φ := Φ) (p := y) hΦ hθ0
      (inv_nonneg.2 hθ0.le) (fun w hw u => (hb' w hw u).1) (fun w hw u => (hb' w hw u).2)
      (isCompact_closedBall y (θ * r)) hBs (r := θ * r) hsub)
  have h5 := mul_le_mul' (le_refl (ENNReal.ofReal θ ^ n)) h4
  have e : ENNReal.ofReal θ ^ n * ENNReal.ofReal θ⁻¹ ^ n = 1 := by
    rw [← mul_pow, ← ENNReal.ofReal_mul hθ0.le, mul_inv_cancel₀ hθ0.ne', ENNReal.ofReal_one,
      one_pow]
  rw [← mul_assoc (ENNReal.ofReal θ ^ n) (ENNReal.ofReal θ⁻¹ ^ n), e, one_mul,
    ← ENNReal.ofReal_pow hθ0.le, ← ENNReal.ofReal_mul (pow_nonneg hθ0.le n)] at h5
  refine h5.trans (measure_mono fun w hw => ?_)
  rw [hball]
  exact Metric.closedBall_subset_ball (mul_lt_of_lt_one_left hr hθ1) hw

/-- **Non-collapsing is inherited**, with the same constant: if the balls of the approximants on
which `|Rm| ≤ r⁻²` have volume at least `κ rⁿ`, so have those of the limit. -/
theorem IsPointedLimit.noncollapsed (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b))
    {κ r : ℝ} (hnc : ∀ᶠ i in l, ∀ (a : M i) (s : ℝ), 0 < s → s ≤ r →
      (∀ y ∈ ball (g i) a s, curvatureNorm (g i) y ≤ (s ^ 2)⁻¹) →
      ENNReal.ofReal (κ * s ^ n) ≤ Riemannian.volumeMeasure (g i) (ball (g i) a s))
    (a : H) (hr : 0 < r) (hb : ∀ y ∈ ball h a r, curvatureNorm h y ≤ (r ^ 2)⁻¹) :
    ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure h (ball h a r) :=
  hF.noncollapsed_of_bounded hd (fun _ => hnc.mono fun _ hi z _ => hi z) a hr hb

end Metric

variable {H : Type*} [TopologicalSpace H] [T2Space H] [PreconnectedSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] [MeasurableSpace H]
  [BorelSpace H] {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {l : Filter ι} [l.NeBot]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **A complete limit is non-collapsed on all scales**, if the sequence is at bounded distances
and scales. -/
theorem IsPointedLimit.noncollapsed_of_isComplete (hF : IsPointedLimit l g x h p F)
    (hc : IsComplete h) {κ r : ℝ}
    (hnc : ∀ A : ℝ, ∀ᶠ i in l, ∀ z ∈ ball (g i) (x i) A, ∀ s, 0 < s → s ≤ r →
      (∀ w ∈ ball (g i) z s, curvatureNorm (g i) w ≤ (s ^ 2)⁻¹) →
      ENNReal.ofReal (κ * s ^ n) ≤ Riemannian.volumeMeasure (g i) (ball (g i) z s))
    (y : H) (hr : 0 < r) (hb : ∀ w ∈ ball h y r, curvatureNorm h w ≤ (r ^ 2)⁻¹) :
    ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure h (ball h y r) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace h
  let _ : MetricSpace H := m.replaceTopology hm.symm
  have : ProperSpace H := properSpace_of_isComplete h hc hd
  exact hF.noncollapsed_of_bounded hd hnc y hr hb

end Riemannian
