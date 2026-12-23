/-
Volumes along a pointed limit.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Volumes along a pointed limit

* `Riemannian.IsPointedLimit.ofReal_le_volumeMeasure`: a lower bound for the volumes of the balls
  of radius `s` about the base points passes, up to the factor `2 ^ n`, to the ball of twice the
  radius in the limit.
* `Riemannian.IsPointedLimit.eventually_mul_volumeMeasure_le`: the volume of a closed ball of the
  limit is eventually nearly a lower bound for the volumes of slightly larger balls.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ} {ι : Type*} {H : Type*} [MetricSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] [ProperSpace H]
  [MeasurableSpace H] [BorelSpace H]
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

/-- **Lower volume bounds pass to the limit.** -/
theorem IsPointedLimit.ofReal_le_volumeMeasure (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b))
    {s v : ℝ} (hv : ∀ᶠ i in l,
      ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i) (ball (g i) (x i) s)) :
    ENNReal.ofReal v ≤
      ENNReal.ofReal 2 ^ n * Riemannian.volumeMeasure h (closedBall p (2 * s)) := by
  obtain ⟨O, -, hKO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_closedBall p (2 * s))
  obtain ⟨i, hi, hbase, ⟨Φ, hΦs, hΦF, hΦ⟩, hcl⟩ := (hv.and (hF.base.and (hev.and
    (hF.eventually_abs_comapForm_sub_le hOc (show (0 : ℝ) < 3 / 4 by norm_num))))).exists
  have hb : ∀ w ∈ Φ.source, ∀ u : TangentSpace (𝓡 n) w,
      |Global.comapForm (g i) Φ w u u - h.inner w u u| ≤ 3 / 4 * h.inner w u u := fun w hw u => by
    have h1 := hcl w (subset_closure (hΦs ▸ hw)) u
    rw [hΦF]
    exact h1
  have hnn : ∀ (w : H) (u : TangentSpace (𝓡 n) w), 0 ≤ h.inner w u u := fun w u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (h.pos w u hu).le
  have h2 := volumeMeasure_ball_le_mul (g := h) (h := g i) (Φ := Φ) (p := p) hΦ
    (c := 1 / 2) (C := 2) (by norm_num) (by norm_num)
    (fun w hw u => by linarith [(abs_le.1 (hb w hw u)).1, hnn w u])
    (fun w hw u => by linarith [(abs_le.1 (hb w hw u)).2, hnn w u])
    (isCompact_closedBall p (2 * s)) (hΦs ▸ hKO) (r := 2 * s) (fun y hy => by
      rw [Riemannian.ball, mem_ofPred_eq, hd] at hy
      exact mem_closedBall'.2 (ENNReal.ofReal_lt_ofReal_iff'.1 hy).1.le)
  rw [hΦF, hbase, show (1 / 2 : ℝ) * (2 * s) = s by ring] at h2
  exact hi.trans h2

omit [l.NeBot] [∀ i, T2Space (M i)] in
/-- **Balls of the approximants are eventually nearly as large as those of the limit.** -/
theorem IsPointedLimit.eventually_mul_volumeMeasure_le (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b))
    {c C r r' : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hC : 1 < C) (hr : r' < r) :
    ∀ᶠ i in l, ENNReal.ofReal c ^ n * Riemannian.volumeMeasure h (closedBall p r') ≤
      Riemannian.volumeMeasure (g i) (ball (g i) (x i) (C * r)) := by
  obtain ⟨O, -, hKO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_closedBall p r)
  filter_upwards [hF.base, hev, hF.eventually_abs_comapForm_sub_le hOc
    (lt_min (sub_pos.2 (show c ^ 2 < 1 by nlinarith))
      (sub_pos.2 (show (1 : ℝ) < C ^ 2 by nlinarith)))] with i hbase ⟨Φ, hΦs, hΦF, hΦ⟩ hcl
  have hb : ∀ w ∈ Φ.source, ∀ u : TangentSpace (𝓡 n) w,
      c ^ 2 * h.inner w u u ≤ Global.comapForm (g i) Φ w u u ∧
        Global.comapForm (g i) Φ w u u ≤ C ^ 2 * h.inner w u u := fun w hw u => by
    have h0 : 0 ≤ h.inner w u u := by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (h.pos w u hu).le
    rw [hΦF]
    obtain ⟨h1, h1'⟩ : -(min (1 - c ^ 2) (C ^ 2 - 1) * h.inner w u u) ≤
        Global.comapForm (g i) (F i) w u u - h.inner w u u ∧
        Global.comapForm (g i) (F i) w u u - h.inner w u u ≤
          min (1 - c ^ 2) (C ^ 2 - 1) * h.inner w u u :=
      abs_le.1 (hcl w (subset_closure (hΦs ▸ hw)) u)
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (1 - c ^ 2) (C ^ 2 - 1)) h0
    have h3 := mul_le_mul_of_nonneg_right (min_le_right (1 - c ^ 2) (C ^ 2 - 1)) h0
    constructor <;> linarith
  have hball : ∀ y, y ∈ Riemannian.ball h p r ↔ dist p y < r := fun y => by
    rw [Riemannian.ball, mem_ofPred_eq, hd, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨And.left, fun h => ⟨h, dist_nonneg.trans_lt h⟩⟩
  have h2 := mul_volumeMeasure_le_ball (g := h) (h := g i) (Φ := Φ) (p := p) hΦ hc
    (zero_lt_one.trans hC) (fun w hw u => (hb w hw u).1) (fun w hw u => (hb w hw u).2) (r := r)
    (fun y hy => hΦs ▸ hKO (mem_closedBall'.2 ((hball y).1 hy).le))
    (isCompact_closedBall p r') (fun y hy => (hball y).2 ((mem_closedBall'.1 hy).trans_lt hr))
  rwa [hΦF, hbase] at h2

end Riemannian
