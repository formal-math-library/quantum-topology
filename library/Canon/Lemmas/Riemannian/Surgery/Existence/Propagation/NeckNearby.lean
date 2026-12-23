/-
Necks near the images of points of a non-compact limit.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.RescaledFlow
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature

/-!
# Necks from canonical neighbourhoods along a non-compact limit

Let pointed manifolds tend to a non-compact one and let the images of a point of positive scalar
curvature have canonical neighbourhoods. A component of positive curvature has bounded diameter, so
eventually it does not occur; what remains are necks through the images and caps, and the middle
sphere of the neck that closes a cap lies within a multiple of its width of each point of the cap.

* `Riemannian.Surgery.exists_neck_nearby_of_isCanonicalAt`: the necks.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u v w

/-- **Necks nearby.** Along a limit to a non-compact manifold the images of a point with `R > 0`
that have canonical neighbourhoods with constants `ε`, `C` eventually have necks of quality `ε`
within `(|C| + 2) / √Q`, with `R ≤ (|C| + 2) Q`. -/
theorem exists_neck_nearby_of_isCanonicalAt :
    ∃ ε₀ > (0 : ℝ), ∀ {ι : Type v} {l : Filter ι} {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)} {x : ∀ i, M i}
      {H : Type w} [MetricSpace H] [ProperSpace H] [NoncompactSpace H] [ChartedSpace (Space 3) H]
      [IsManifold (𝓡 3) ∞ H]
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {p : H} {F : ∀ i, H → M i}, IsPointedLimit l g x h p F →
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) →
      ∀ {ε C : ℝ}, ε ≤ ε₀ → ∀ (y : H), 0 < Global.scal h y →
        (∀ᶠ i in l, IsCanonicalAt (g i) ε C (F i y)) →
        ∀ᶠ i in l, ∃ (Q : ℝ) (φ : Space 3 → M i) (a : Space 3), IsNeck (g i) ε Q φ ∧ ‖a‖ = 1 ∧
          φ a ∈ Riemannian.ball (g i) (F i y) ((|C| + 2) / √Q) ∧
          Global.scal (g i) (F i y) ≤ (|C| + 2) * Q := by
  obtain ⟨ε₁, hε₁, hnear⟩ := exists_scal_near_neck.{u} (η := 1 / 2) (by norm_num)
  refine ⟨ε₁, hε₁, ?_⟩
  intro ι l M _ _ _ _ g x H _ _ _ _ _ h p F hF hd ε C hε y hR hcan
  set R := Global.scal h y
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
  let _ : ∀ i, RiemannianBundle (fun x : M i => TangentSpace (𝓡 3) x) := fun i =>
    ⟨(g i).toRiemannianMetric⟩
  -- a point far from `y`
  set ρ := 2 * (|C| / √(R / 2)) + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨u, hu⟩ : ∃ u, ρ < dist y u := by
    by_contra! hall
    exact noncompact_univ H ((isCompact_closedBall y ρ).of_isClosed_subset isClosed_univ
      fun u _ => mem_closedBall'.2 (hall u))
  obtain ⟨O, -, hKO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_closedBall y (dist y u + 1))
  filter_upwards [hcan, hev, hF.eventually_abs_comapForm_sub_le hOc
      (show (0 : ℝ) < 1 / 2 by norm_num),
    hF.eventually_abs_scal_sub_lt (isCompact_singleton (x := y)) (half_pos hR)]
    with i hi ⟨Φ, hΦs, hΦF, hΦ⟩ hform hscal
  have hRi : R / 2 < Global.scal (g i) (F i y) := by linarith [(abs_lt.1 (hscal y rfl)).1]
  rcases hi.1 with ⟨Q, φ, hφ, a, ha, hφa⟩ | ⟨K, Q, φ, hφ, hyK, -, hin, -, hK⟩ | hpos
  · have hQ := hφ.scale_pos
    have h1 := abs_le.1 (hnear (g i) hφ (hε) a
      (mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) ha))
    rw [hφa] at h1
    refine ⟨Q, φ, a, hφ, ha, hφa ▸ mem_ball_self _ _ (by positivity), ?_⟩
    nlinarith [abs_nonneg C]
  · have hQ := hφ.scale_pos
    obtain ⟨a, ha⟩ : ∃ a : Space 3, ‖a‖ = 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have haK : φ a ∈ K :=
      hin ⟨a, ⟨mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) ha, ha.le⟩, rfl⟩
    obtain ⟨-, h2, -⟩ := hK _ (interior_subset hyK)
    refine ⟨Q, φ, a, hφ, ha, ball_subset_ball ?_ (hK _ haK).2.2,
      h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hQ.le)⟩
    exact div_le_div_of_nonneg_right ((le_abs_self C).trans (by linarith)) (Real.sqrt_nonneg _)
  · -- a component of positive curvature is small, but `u` is far
    exfalso
    have hball : closedBall y (dist y u + 1) ⊆ Φ.source := hΦs ▸ hKO
    have hy : y ∈ Φ.source := hball (mem_closedBall_self (by positivity))
    have huS : u ∈ Φ.source := hball (mem_closedBall'.2 (by linarith))
    have hle : ∀ z ∈ Φ.source, ∀ v : TangentSpace (𝓡 3) z,
        (1 / 2 : ℝ) ^ 2 * h.inner z v v ≤ comapForm (Φ : H → M i) (g i) z v v := fun z hz v => by
      have h1 := (abs_le.1 (hform z (subset_closure (hΦs ▸ hz)) v)).1
      rw [hΦF]
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      linarith [h.pos z v hv]
    have hconn : Φ u ∈ connectedComponent (Φ y) := by
      have hpre : IsPreconnected (Φ '' Riemannian.ball h y (dist y u + 1)) :=
        (isPreconnected_ball h y _).image Φ (Φ.continuousOn.mono fun z hz => hball (by
          rw [Riemannian.ball, mem_ofPred_eq, hd] at hz
          exact mem_closedBall'.2 (ENNReal.ofReal_lt_ofReal_iff'.1 hz).1.le))
      refine hpre.subset_connectedComponent (mem_image_of_mem Φ (mem_ball_self _ _ (by positivity)))
        (mem_image_of_mem Φ ?_)
      rw [Riemannian.ball, mem_ofPred_eq, hd]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
    rw [← hΦF] at hpos hRi
    have h3 := (hpos _ hconn).2.2.2
    have hrad : C / √(Global.scal (g i) (Φ y)) ≤ |C| / √(R / 2) := by
      refine (div_le_div_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg C) (Real.sqrt_pos.2 (half_pos hR))
        (Real.sqrt_le_sqrt hRi.le)
    obtain ⟨q, hq, hqu⟩ := exists_preimage_of_riemannianEDist_lt (g := h) (h := g i) (Φ := Φ)
      (p := y) (R := ENNReal.ofReal ρ) (K := closedBall y (dist y u + 1)) hΦ one_half_pos hle
      (isCompact_closedBall _ _) hball (fun z hz => by
        rw [hd] at hz
        exact mem_closedBall'.2 ((ENNReal.ofReal_lt_ofReal_iff'.1 hz).1.le.trans (by linarith)))
      (z := Φ u) (h3.trans_le (by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by simp only [ρ]; linarith)))
    rw [hd, ENNReal.ofReal_lt_ofReal_iff'] at hq
    rw [Φ.injOn (hball (mem_closedBall'.2 (by linarith [hq.1]))) huS hqu] at hq
    linarith [hq.1]

end Riemannian.Surgery

end
