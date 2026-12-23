/-
The factor of a kappa solution with a parallel potential.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.LevelFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.LevelGeometry

/-!
# The factor of a kappa solution

A `κ`-solution with a parallel potential is the product of its level with a line.  The level is
connected and carries a `κ / 2`-solution with the same curvatures, and a ball of the space has
at most the volume of the level times its diameter.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_factor`: the factor.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

open Coord (Space)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (Space (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (Space (n + 1))
    (fun x : M => TangentSpace (𝓡 (n + 1)) x)}
  {φ : M → ℝ}

/-- **The factor of a kappa solution.**  A level of a parallel potential is connected and carries
a `κ / 2`-solution, for which the inclusion is isometric, with the same curvatures; a ball of
radius `r` of the space has at most `2 r` times the volume of the level. -/
theorem IsKappaSolution.exists_factor (h : IsKappaSolution κ g) (hp : IsParallelPotential g φ)
    (c : ℝ) :
    ∃ (_ : ChartedSpace (Space n) {x // φ x = c}) (_ : IsManifold (𝓡 n) ∞ {x // φ x = c})
      (gS : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
        (fun x : {x // φ x = c} => TangentSpace (𝓡 n) x)),
      IsKappaSolution (κ / 2) gS ∧ ConnectedSpace {x // φ x = c} ∧
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (Subtype.val : {x // φ x = c} → M) ∧
      (∀ t ≤ 0, ∀ (x : {x // φ x = c}) (v w : TangentSpace (𝓡 n) x), (gS t).inner x v w =
        (g t).inner (x : M) (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x w)) ∧
      (∀ t ≤ 0, ∀ p : {x // φ x = c}, Global.scal (g t) p = Global.scal (gS t) p) ∧
      (∀ t ≤ 0, ∀ x, ∃ p, Global.scal (g t) x = Global.scal (gS t) p ∧
        curvatureNorm (g t) x = curvatureNorm (gS t) p) ∧
      ∀ t ≤ 0, ∀ x r, Riemannian.volumeMeasure (g t) (ball (g t) x r) ≤
        ENNReal.ofReal (2 * r) * Riemannian.volumeMeasure (gS t) univ := by
  obtain ⟨cs, hm, gS, hflow, hval, hiso, hbox⟩ := hp.exists_levelFlow h.flow c
  refine ⟨cs, hm, gS, ?_⟩
  have key : ∀ t ≤ 0, IsComplete (gS t) ∧ HasNonnegSectionalCurvature (gS t) ∧
      ∃ Q : M → {x // φ x = c}, Continuous Q ∧ (∀ p : {x // φ x = c}, Q p = p) ∧
        (∀ x r, ∀ z ∈ ball (g t) x r, Q z ∈ ball (gS t) (Q x) r) ∧
        (∀ x, Global.scal (g t) x = Global.scal (gS t) (Q x) ∧
          curvatureNorm (g t) x = curvatureNorm (gS t) (Q x)) ∧
        ∀ x r, Riemannian.volumeMeasure (g t) (ball (g t) x r) ≤
          ENNReal.ofReal (2 * r) * Riemannian.volumeMeasure (gS t) (ball (gS t) (Q x) r) := by
    intro t ht
    obtain ⟨m, hmt, hd⟩ := exists_metricSpace (g t)
    let _ : MetricSpace M := m.replaceTopology hmt.symm
    have : ProperSpace M := properSpace_of_isComplete (g t) (h.isComplete t ht) hd
    have hM : LocalModels.IsNonnegCurved M :=
      (h.nonneg t ht).isNonnegCurved (h.isComplete t ht) hd
    have hb : ∀ x : {x // φ x = c}, ∃ r > 0, ∃ B : OpenPartialHomeomorph (Space n × ℝ) M,
        ∃ e ∈ atlas (Space (n + 1)) M, ∃ es ∈ atlas (Space n) {x // φ x = c},
        Manifold.IsLevelBox φ c B ∧ B.source = Metric.ball 0 r ×ˢ Ioo (-r) r ∧
        B.target ⊆ e.source ∧ ContDiffOn ℝ ∞ (e ∘ B) B.source ∧ x ∈ es.source ∧
        es.target = Metric.ball 0 r ∧ es.source = Subtype.val ⁻¹' B.target ∧
        (∀ y, es y = (B.symm y).1) ∧ (∀ z ∈ Metric.ball 0 r, (es.symm z : M) = B (z, 0)) ∧
        ∀ p ∈ B.source,
          (∀ a b σ τ, chartMetric (g t).inner e (e (B p)) (fderiv ℝ (e ∘ B) p (a, σ))
              (fderiv ℝ (e ∘ B) p (b, τ)) = chartMetric (gS t).inner es p.1 a b + σ * τ) ∧
          Coord.scal (chartMetric (g t).inner e) (e (B p)) =
            Coord.scal (chartMetric (gS t).inner es) p.1 ∧
          curvatureNormSq (chartMetric (g t).inner e) (e (B p)) =
            curvatureNormSq (chartMetric (gS t).inner es) p.1 ∧
          ∀ u v, sectionalCurvature (chartMetric (gS t).inner es) p.1 u v =
            sectionalCurvature (chartMetric (g t).inner e) (e (B p))
              (fderiv ℝ (e ∘ B) p (u, 0)) (fderiv ℝ (e ∘ B) p (v, 0)) := fun x => by
      obtain ⟨r, hr, B, e, he, es, hes, hB, hsrc, hB0, hBe, hs, htgt, hsrcS, hesf, hsymm,
        hprop⟩ := hbox x
      refine ⟨r, hr, B, e, he, es, hes, hB, hsrc, hBe, hs, ?_, htgt, hsrcS, hesf, hsymm,
        hprop t ht⟩
      rw [hsrcS, mem_preimage, ← hB0]
      refine B.map_source ?_
      rw [hsrc]
      exact ⟨Metric.mem_ball_self hr, neg_lt_zero.2 hr, hr⟩
    obtain ⟨Q, hQ, hQle, hQc, hQv⟩ := exists_levelProjection hd hb hp h.flow ht hM
    have hball := ball_level hd hb hp ht hM hval (hiso t ht)
    refine ⟨isComplete_level hd hb hp ht hM hval (hiso t ht),
      hasNonnegSectionalCurvature_level hb (h.nonneg t ht), Q,
      Topology.IsInducing.subtypeVal.continuous_iff.2
        (LipschitzWith.of_dist_le_mul (K := 1)
          fun x y => by rw [NNReal.coe_one, one_mul]; exact hQle x y).continuous,
      hQ, fun x r z hz => ?_, hQc, fun x r => ?_⟩
    · rw [ball_eq_metricBall hd] at hz
      rw [hball]
      exact (hQle x z).trans_lt (dist_comm x z ▸ hz)
    · rw [ball_eq_metricBall hd, hball]
      exact hQv x r
  obtain ⟨-, -, Q₀, hQc₀, hQ₀, -⟩ := key 0 le_rfl
  have hscal : ∀ t ≤ 0, ∀ p : {x // φ x = c},
      Global.scal (g t) p = Global.scal (gS t) p ∧ curvatureNorm (g t) p = curvatureNorm (gS t) p :=
    fun t ht p => by
      obtain ⟨-, -, Q, -, hQ, -, hc, -⟩ := key t ht
      simpa only [hQ] using hc p
  refine ⟨?_, (Function.Surjective.connectedSpace (f := Q₀) (fun p => ⟨p, hQ₀ p⟩) hQc₀), hval, hiso,
    fun t ht p => (hscal t ht p).1, fun t ht x => ?_, fun t ht x r => ?_⟩
  · refine ⟨hflow, fun t ht => (key t ht).1, ?_, fun t ht => (key t ht).2.1, fun t ht => ?_,
      half_pos h.kappa_pos, fun t ht p r hr hb => ?_⟩
    · obtain ⟨K, hK⟩ := h.bounded
      exact ⟨K, fun t ht p => (hscal t ht p).2 ▸ hK t ht p⟩
    · obtain ⟨-, -, Q, -, -, -, hc, -⟩ := key t ht
      obtain ⟨x, hx⟩ := h.scal_pos t ht
      exact ⟨Q x, (hc x).1 ▸ hx⟩
    · obtain ⟨-, -, Q, -, hQ, hQb, hc, hv⟩ := key t ht
      have h1 := (h.noncollapsed t ht p r hr fun z hz =>
        (hc z).2 ▸ hb _ (hQ p ▸ hQb p r z hz)).trans (hv p r)
      rw [hQ] at h1
      refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (2 * r))
        (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_) h1)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  · obtain ⟨-, -, Q, -, -, -, hc, -⟩ := key t ht
    exact ⟨Q x, hc x⟩
  · obtain ⟨-, -, Q, -, -, -, -, hv⟩ := key t ht
    exact (hv x r).trans (mul_le_mul' le_rfl (measure_mono (subset_univ _)))

end Riemannian.KappaSolutions
