/-
Limits of non-collapsed flows with a long past.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitOrientation
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedNoncollapsed
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LongFlowVolume

/-!
# Limits of non-collapsed flows with a long past

Let flows of nonnegative curvature in dimension three live on longer and longer intervals
`[-b, 0]`, satisfy there the bound `(t + b) R ≤ b R(·, 0)` of the trace Harnack inequality and have
balls of one radius about their base points of volume bounded below. Then large volume bounds the
curvature at bounded distance, so a subsequence has an ancient limit. If the flows are
non-collapsed below scales that tend to infinity the limit is non-collapsed on all scales, and it
is a kappa solution as soon as its curvature is bounded at the time zero.

* `Riemannian.KappaSolutions.exists_longFlowLimit`: the limit.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

open Coord (Space)

/-- **The ancient limit of non-collapsed flows with a long past.** It is oriented if they are. -/
theorem exists_longFlowLimit (havr : ∀ κ : ℝ, 0 < κ → HasZeroVolumeRatio 3 κ) {κ r₀ v : ℝ}
    (hr₀ : 0 < r₀) (hv : 0 < v) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    [∀ i, ChartedSpace (Space 3) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : M i => TangentSpace (𝓡 3) x))
    (x : ∀ i, M i) {b L : ℕ → ℝ} (hb : Tendsto b atTop atTop) (hL : Tendsto L atTop atTop)
    (hflow : ∀ i, IsRicciFlowOn (g i) (Icc (-b i) 0)) (hc : ∀ i, IsComplete (g i 0))
    (hnn : ∀ i, ∀ t ∈ Icc (-b i) 0, HasNonnegSectionalCurvature (g i t))
    (hharn : ∀ i (y : M i), ∀ t ∈ Icc (-b i) 0,
      Global.scal (g i t) y * (t + b i) ≤ Global.scal (g i 0) y * b i)
    (hor : ∀ i, Manifold.IsOrientableB (𝓡 3) (M i))
    (hvol : ∀ i, ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i 0) (ball (g i 0) (x i) r₀))
    (hnc : ∀ i, ∀ t ∈ Icc (-b i) 0, ∀ (y : M i) (r : ℝ), 0 < r → r ≤ L i →
      (∀ z ∈ ball (g i t) y r, curvatureNorm (g i t) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g i t) (ball (g i t) y r)) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (Space 3) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun y : H => TangentSpace (𝓡 3) y)) (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧
      (letI : RiemannianBundle (fun y : H => TangentSpace (𝓡 3) y) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a c : H, Manifold.riemannianEDist (𝓡 3) a c = ENNReal.ofReal (dist a c)) ∧
      Manifold.IsOrientableB (𝓡 3) H ∧ IsRicciFlowOn h (Iic 0) ∧
      (∀ t ≤ 0, IsComplete (h t) ∧ HasNonnegSectionalCurvature (h t) ∧
        (∀ y, Global.scal (h t) y ≤ Global.scal (h 0) y) ∧
        ∀ (y : H) (r : ℝ), 0 < r →
          (∀ z ∈ ball (h t) y r, curvatureNorm (h t) z ≤ (r ^ 2)⁻¹) →
          ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (h t) (ball (h t) y r)) ∧
      ∀ t ≤ 0, IsPointedLimit atTop (fun i => g (φ i) t) (fun i => x (φ i)) (h t) p F := by
  have h0 : ∀ i, (0 : ℝ) ∈ Icc (-b i) 0 := fun i => by
    obtain ⟨t, ht⟩ := (hflow i).nontrivial.nonempty
    exact ⟨ht.1.trans ht.2, le_rfl⟩
  choose m hm hd using fun i => exists_metricSpace (g i 0)
  let _ : ∀ i, MetricSpace (M i) := fun i => (m i).replaceTopology (hm i).symm
  have _ : ∀ i, ProperSpace (M i) := fun i => properSpace_of_isComplete (g i 0) (hc i) (hd i)
  have hball : ∀ i (z : M i) (s : ℝ), ball (g i 0) z s = Metric.ball z s :=
    fun i => ball_eq_metricBall (g := g i 0) (hd i)
  -- large balls about the base points
  have hbig : ∀ i (r : ℝ), r₀ ≤ r →
      ENNReal.ofReal (v / r ^ 3 * r ^ 3) ≤
        Riemannian.volumeMeasure (g i 0) (ball (g i 0) (x i) r) := fun i r hr => by
    rw [div_mul_cancel₀ _ (pow_pos (hr₀.trans_le hr) 3).ne']
    refine (hvol i).trans (measure_mono ?_)
    rw [hball, hball]
    exact Metric.ball_subset_ball hr
  obtain ⟨φ, H, iH, iC, iM, gH, p, F, hφ, -, hconn, hgH, hlim⟩ :=
    exists_ancientLimit (g := g) (x := x) hb hflow hnn (fun i y z => (hd i y z).symm) hharn
      (fun k => by
        set r := (k : ℝ) + r₀
        have hr : 0 < r := by positivity
        obtain ⟨C, hC⟩ := exists_scal_mul_sq_le_of_longFlow_of_mem_ball.{u} havr
          (w := v / r ^ 3) (by positivity) (D := 1) zero_le_one (b₀ := 1) one_pos
        refine ⟨C / r ^ 2, (hb.eventually_ge_atTop (1 * r ^ 2)).mono fun i hi y hy => ?_⟩
        rw [le_div_iff₀ (by positivity)]
        refine hC (M i) (g i) (b i) (hflow i) (hc i) (hnn i) (hharn i) (x i) r hr hi
          (hbig i r (le_add_of_nonneg_left k.cast_nonneg)) y ?_
        rw [hball] at hy ⊢
        exact Metric.ball_subset_ball (by simp [r, hr₀.le]) hy)
      (fun k => by
        set r := (k : ℝ) + r₀ + 1
        have hr : 0 < r := by positivity
        refine ⟨1, one_pos, fun s hs => ⟨v / r ^ 3 / 2 ^ 3 * (s / 2) ^ 3,
          by have := hs.1; positivity, Eventually.of_forall fun i q hq => ?_⟩⟩
        have h1 := hbig i r (by linarith [k.cast_nonneg (α := ℝ)])
        rw [hball] at h1 hq
        have h2 := mul_pow_le_measure_closedBall
          (μ := Riemannian.volumeMeasure (g i 0)) (x := x i) (y := q) (s := s / 2)
          (fun o => (hnn i 0 (h0 i)).pow_mul_volumeMeasure_closedBall_le (hc i) (hd i) o)
          hr zero_le_one (h1.trans (measure_mono Metric.ball_subset_closedBall))
          (by linarith [Metric.mem_ball.1 hq]) (half_pos hs.1)
          (by linarith [hs.2, k.cast_nonneg (α := ℝ)])
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
        rw [hball]
        exact h2.trans (measure_mono (Metric.closedBall_subset_ball (half_lt_self hs.1))))
  obtain ⟨mH, hmH, hdH⟩ := exists_metricSpace (gH 0)
  let m' : MetricSpace H :=
    @MetricSpace.replaceTopology H iH.toUniformSpace.toTopologicalSpace mH hmH.symm
  have hproperH : ProperSpace H := properSpace_of_isComplete (gH 0) (hlim 0 le_rfl).1 hdH
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  refine ⟨φ, H, m', hconn, hproperH, iC, iM, inferInstance, inferInstance, gH, p, F, hφ, hdH,
    (hlim 0 le_rfl).2.2.1.isOrientableB fun i => hor (φ i), hgH,
    fun t ht => ⟨(hlim t ht).1, (hlim t ht).2.1, (hlim t ht).2.2.2, fun y r hr hball' => ?_⟩,
    fun t ht => (hlim t ht).2.2.1⟩
  obtain ⟨mt, hmt, hdt⟩ := exists_metricSpace (gH t)
  let _ : MetricSpace H :=
    @MetricSpace.replaceTopology H iH.toUniformSpace.toTopologicalSpace mt hmt.symm
  have := properSpace_of_isComplete (gH t) (hlim t ht).1 hdt
  exact (hlim t ht).2.2.1.noncollapsed hdt
    (((hφ.tendsto_atTop.eventually (hb.eventually_ge_atTop (-t))).and
      (hφ.tendsto_atTop.eventually (hL.eventually_ge_atTop r))).mono fun i hi a s hs hsr =>
        hnc (φ i) t ⟨by linarith [hi.1], ht⟩ a s hs (hsr.trans hi.2)) y hr hball'

end Riemannian.KappaSolutions
