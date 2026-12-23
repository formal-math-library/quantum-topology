/-
Distances along a pointed limit.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Distances along a pointed limit

Along a pointed limit through embeddings with proper limit space the distances of images converge,
bounded sequences have points of the limit space that follow them, and distances from the base
point are controlled on compact sets.

* `Riemannian.edist_scaleMetric`: distances of a multiple of a metric.
* `Riemannian.IsPointedLimit.eventually_dist_map_le`, `eventually_le_dist_map`, `tendsto_dist`.
* `Riemannian.IsPointedLimit.exists_tendsto_dist_zero`: the limit space is everything near the base
  point.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ}

section Scale

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- A finite distance of `g` gives that of `c g`. -/
theorem edist_scaleMetric {c : ℝ} (hc : 0 < c) {a b : M} {d : ℝ} (hd : 0 ≤ d)
    (h : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal d) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(scaleMetric g c).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (√c * d) := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hball : ∀ r, b ∈ Riemannian.ball (scaleMetric g c) a (√c * r) ↔ d < r := fun r => by
    rw [ball_scaleMetric hc, Riemannian.ball, mem_ofPred_eq, h, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => h.1, fun h => ⟨h, hd.trans_lt h⟩⟩
  set E := (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(scaleMetric g c).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) a b)
  have hmem : ∀ r, E < ENNReal.ofReal (√c * r) ↔ d < r := hball
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
    obtain ⟨u, -, hu₁, hu₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hL
    have h1 : d < u / √c := by
      rw [lt_div_iff₀ hs, mul_comm]
      exact ((ENNReal.ofReal_lt_ofReal_iff').1 hu₁).1
    have h2 := (hmem (u / √c)).2 h1
    rw [mul_div_cancel₀ u hs.ne'] at h2
    exact (h2.trans hu₂).le
  · exact le_of_not_gt fun hlt => lt_irrefl d ((hmem d).1 hlt)

end Scale

variable {ι : Type*} {H : Type*} [MetricSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] [ProperSpace H]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i} {D : ∀ i, M i → M i → ℝ}

namespace IsPointedLimit

variable (hF : IsPointedLimit l g x h p F)
  (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b))
  (hD : ∀ i, letI : RiemannianBundle (fun x : M i => TangentSpace (𝓡 n) x) :=
      ⟨(g i).toRiemannianMetric⟩
    ∀ a b : M i, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (D i a b))

include hF hd hD

omit [∀ i, T2Space (M i)] in
/-- **Images are not further apart**, uniformly on compact balls. -/
theorem eventually_dist_map_le (y : H) (R : ℝ) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ i in l, ∀ z, dist y z < R → D i (F i y) (F i z) ≤ C * dist y z := by
  obtain ⟨O, -, hKO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_closedBall y R)
  filter_upwards [hev, hF.eventually_abs_comapForm_sub_le hOc
    (sub_pos.2 (show (1 : ℝ) < C ^ 2 by nlinarith))] with i ⟨Φ, hΦs, hΦF, hΦ⟩ hi z hz
  have hC0 : 0 ≤ C := zero_le_one.trans hC.le
  have hRR : ∀ w, (ENNReal.ofReal (dist y w) < ENNReal.ofReal R) → w ∈ Φ.source := fun w hw =>
    hΦs ▸ hKO (mem_closedBall'.2 ((ENNReal.ofReal_lt_ofReal_iff'.1 hw).1.le))
  have h1 := riemannianEDist_map_le (g := h) (h := g i) (Φ := Φ) (p := y)
    (R := ENNReal.ofReal R) (q := z) hΦ hC0
    (fun w hw v => by
      have h2 := (abs_le.1 (hi w (subset_closure (hΦs ▸ hw)) v)).2
      show comapForm (Φ : H → M i) (g i) w v v ≤ C ^ 2 * h.inner w v v
      rw [hΦF]
      linarith)
    (fun w hw => hRR w (by rw [← hd]; exact hw))
    (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hz)).2 hz)
  rw [hd, hD, hΦF, ← ENNReal.ofReal_mul hC0] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 dist_nonneg)).1 h1

/-- **Images are not closer**. -/
theorem eventually_le_dist_map (y z : H) {c : ℝ} (hc0 : 0 < c) (hc : c < 1) :
    ∀ᶠ i in l, c * dist y z ≤ D i (F i y) (F i z) ∨ y = z := by
  obtain ⟨O, -, hKO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_closedBall y (dist y z))
  filter_upwards [hev, hF.eventually_abs_comapForm_sub_le hOc
    (sub_pos.2 (show c ^ 2 < 1 by nlinarith))] with i ⟨Φ, hΦs, hΦF, hΦ⟩ hi
  by_contra hcon
  push Not at hcon
  obtain ⟨hlt, hne⟩ := hcon
  have hz : z ∈ Φ.source := hΦs ▸ hKO (mem_closedBall'.2 le_rfl)
  obtain ⟨q, hq, hqz⟩ := exists_preimage_of_riemannianEDist_lt (g := h) (h := g i) (Φ := Φ)
    (p := y) (R := ENNReal.ofReal (dist y z)) hΦ hc0
    (fun w hw v => by
      have h2 := (abs_le.1 (hi w (subset_closure (hΦs ▸ hw)) v)).1
      show c ^ 2 * h.inner w v v ≤ comapForm (Φ : H → M i) (g i) w v v
      rw [hΦF]
      linarith)
    (isCompact_closedBall y (dist y z)) (hΦs ▸ hKO)
    (fun w hw => mem_closedBall'.2 (by
      rw [hd] at hw
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hw).1.le))
    (z := Φ z) (by
      rw [hΦF, hD, ← ENNReal.ofReal_mul hc0.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc0 (dist_pos.2 hne))).2 hlt)
  rw [hd] at hq
  have hq' := (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1
  have := Φ.injOn (hΦs ▸ hKO (mem_closedBall'.2 hq'.le)) hz hqz
  rw [this] at hq'
  exact lt_irrefl _ hq'

/-- **The distances of images converge.** -/
theorem tendsto_dist (hD0 : ∀ i a b, 0 ≤ D i a b) (y z : H) :
    Tendsto (fun i => D i (F i y) (F i z)) l (𝓝 (dist y z)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with hneg | hpos
    · exact Eventually.of_forall fun i => hneg.trans_le (hD0 i _ _)
    have hyz : 0 < dist y z := hpos.trans_lt ha
    obtain ⟨c, hc1, hc2⟩ := exists_between ((div_lt_one hyz).2 ha)
    filter_upwards [hF.eventually_le_dist_map hd hD y z
      ((div_nonneg hpos hyz.le).trans_lt hc1) hc2] with i hi
    exact ((div_lt_iff₀ hyz).1 hc1).trans_le (hi.resolve_right (dist_pos.1 hyz))
  · have hne : 0 < dist y z + 1 := by positivity
    set C := 1 + (a - dist y z) / (dist y z + 1) / 2
    have hq : 0 < (a - dist y z) / (dist y z + 1) := div_pos (sub_pos.2 ha) hne
    filter_upwards [hF.eventually_dist_map_le hd hD y (dist y z + 1)
      (show 1 < C by simp only [C]; linarith)] with i hi
    refine (hi z (lt_add_one _)).trans_lt ?_
    have h2 : (a - dist y z) / (dist y z + 1) * (dist y z + 1) = a - dist y z :=
      div_mul_cancel₀ _ hne.ne'
    simp only [C]
    nlinarith [dist_nonneg (x := y) (y := z)]

omit [∀ i, T2Space (M i)] in
/-- **Bounded sequences are followed**: along an ultrafilter, points at bounded distance from the
base points are at distance tending to zero from the images of one point. -/
theorem exists_tendsto_dist_zero (hD0 : ∀ i a b, 0 ≤ D i a b) {U : Ultrafilter ι}
    (hU : (U : Filter ι) ≤ l) (a : ∀ i, M i) {R : ℝ}
    (ha : ∀ᶠ i in (U : Filter ι), D i (x i) (a i) ≤ R) :
    ∃ y, Tendsto (fun i => D i (F i y) (a i)) (U : Filter ι) (𝓝 0) := by
  obtain ⟨K, hK, hcov⟩ := hF.exhausts (|R| + 1)
  have hmem : ∀ᶠ i in (U : Filter ι), a i ∈ F i '' K := by
    filter_upwards [ha, hU hcov] with i hi hi'
    refine hi' ?_
    rw [Riemannian.ball, mem_ofPred_eq, hD]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (hi.trans_lt ((le_abs_self R).trans_lt (lt_add_one _)))
  classical
  set k : ι → H := fun i => if h : a i ∈ F i '' K then h.choose else p
  have hk : ∀ᶠ i in (U : Filter ι), k i ∈ K ∧ F i (k i) = a i := hmem.mono fun i hi => by
    simp only [k, dif_pos hi]
    exact hi.choose_spec
  obtain ⟨y, -, hy⟩ := hK.ultrafilter_le_nhds (U.map k)
    (Filter.le_principal_iff.2 (hk.mono fun i hi => hi.1))
  have hky : Tendsto k (U : Filter ι) (𝓝 y) := hy
  refine ⟨y, squeeze_zero' (Eventually.of_forall fun i => hD0 i _ _) ?_
    ((tendsto_iff_dist_tendsto_zero.1 hky).const_mul 2 |>.trans_eq (by rw [mul_zero]))⟩
  filter_upwards [hk, hU (hF.eventually_dist_map_le hd hD y 1 one_lt_two),
    Metric.tendsto_nhds.1 hky 1 one_pos] with i hi hi' hi''
  rw [← hi.2, dist_comm (k i) y]
  exact hi' (k i) (by rwa [dist_comm])

end IsPointedLimit

end Riemannian
