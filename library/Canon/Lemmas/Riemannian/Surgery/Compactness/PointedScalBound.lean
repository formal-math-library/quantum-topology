/-
Bounds of the scalar curvature between a pointed limit and its sequence.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Bounds of the scalar curvature along a pointed limit

* `Riemannian.IsPointedLimit.eventually_scal_le`: a bound of the limit bounds the sequence, up to
  one, at bounded distance from the base points.
* `Riemannian.IsPointedLimit.scal_le_of_bounded_distance`: bounded curvature at bounded distance
  passes to a complete limit.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

namespace IsPointedLimit

/-- **A bound of the limit bounds the sequence** at bounded distance, up to one. -/
theorem eventually_scal_le (hF : IsPointedLimit l g x h p F) {B : ℝ}
    (hB : ∀ y, Global.scal h y ≤ B) (A : ℝ) :
    ∀ᶠ i in l, ∀ w ∈ ball (g i) (x i) A, Global.scal (g i) w ≤ B + 1 := by
  obtain ⟨K, hK, hev⟩ := hF.exhausts A
  filter_upwards [hev, hF.eventually_abs_scal_sub_lt hK one_pos] with i hi hi' w hw
  obtain ⟨y, hy, rfl⟩ := hi hw
  linarith [(abs_lt.1 (hi' y hy)).2, hB y]

/-- **Bounded curvature at bounded distance passes to a complete limit.** -/
theorem scal_le_of_bounded_distance [PreconnectedSpace H] [∀ i, T2Space (M i)] [l.NeBot]
    (hF : IsPointedLimit l g x h p F) (hc : IsComplete h) {K : ℝ → ℝ → ℝ}
    (hK : ∀ D A B' : ℝ, ∀ᶠ i in l, ∀ w ∈ ball (g i) (x i) D, Global.scal (g i) w ≤ B' →
      ∀ z ∈ ball (g i) w A, Global.scal (g i) z ≤ K B' A)
    (y : H) (A B' : ℝ) (hy : Global.scal h y ≤ B') :
    ∀ z ∈ ball h y A, Global.scal h z ≤ K (B' + 1) (2 * A) := by
  intro z hz
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨m, -, hd⟩ := exists_metricSpace h
  set D := @dist H m.toDist p y + 1
  have hD : 0 < D := by
    linarith [@dist_nonneg H m.toPseudoMetricSpace p y]
  have hA : 0 < A := by
    by_contra hA
    let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    have hz' : Manifold.riemannianEDist (𝓡 n) y z < ENNReal.ofReal A := hz
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hA)] at hz'
    exact ENNReal.not_lt_zero hz'
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have hpy : Manifold.riemannianEDist (𝓡 n) p y < ENNReal.ofReal D := by
    rw [hd]
    exact (ENNReal.ofReal_lt_ofReal_iff hD).2 (lt_add_one _)
  obtain ⟨O, -, hKO, hOc, hev⟩ := hF.eventually_exists_openPartialHomeomorph
    ((isCompact_setOf_riemannianEDist_le h hc p D).union
      (isCompact_setOf_riemannianEDist_le h hc y A))
  obtain ⟨i, hKi, hbase, ⟨Φ, hΦs, hΦF, hΦ⟩, hcl, hR⟩ :=
    ((hK (2 * D) (2 * A) (B' + 1)).and (hF.base.and (hev.and
      ((hF.eventually_abs_comapForm_sub_le hOc (show (0 : ℝ) < 1 by norm_num)).and
        (hF.eventually_abs_scal_sub_lt (isCompact_singleton.union (isCompact_singleton (x := z)))
          (lt_min one_pos hη) (K := {y} ∪ {z})))))).exists
  have hup : ∀ w ∈ Φ.source, ∀ v : TangentSpace (𝓡 n) w,
      Global.comapForm (g i) Φ w v v ≤ 2 ^ 2 * h.inner w v v := fun w hw v => by
    have h0 : |Global.comapForm (g i) Φ w v v - h.inner w v v| ≤ 1 * h.inner w v v := by
      rw [hΦF]
      exact hcl w (subset_closure (hΦs ▸ hw)) v
    linarith [(abs_le.1 h0).2, (Global.inner_apply_self_nonneg w v : 0 ≤ h.inner w v v)]
  have hmap : ∀ (a b : H) (r : ℝ),
      (∀ w, Manifold.riemannianEDist (𝓡 n) a w < ENNReal.ofReal r → w ∈ Φ.source) →
      Manifold.riemannianEDist (𝓡 n) a b < ENNReal.ofReal r →
      Φ b ∈ ball (g i) (Φ a) (2 * r) := fun a b r hs hb => by
    refine (riemannianEDist_map_le (g := h) (h := g i) (Φ := Φ) hΦ zero_le_two hup hs hb).trans_lt
      ?_
    rw [ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 two_pos).ne' ENNReal.ofReal_ne_top hb
  have hwy := hmap p y D (fun w hw => hΦs ▸ hKO (Or.inl hw.le)) hpy
  have hzy := hmap y z A (fun w hw => hΦs ▸ hKO (Or.inr hw.le)) hz
  rw [hΦF] at hwy hzy
  rw [hbase] at hwy
  have h1 := abs_lt.1 (hR y (Or.inl rfl))
  have h2 := abs_lt.1 (hR z (Or.inr rfl))
  have h3 := hKi _ hwy (by linarith [h1.2, min_le_left 1 η]) _ hzy
  linarith [h2.1, min_le_right 1 η]

end IsPointedLimit

end Riemannian
