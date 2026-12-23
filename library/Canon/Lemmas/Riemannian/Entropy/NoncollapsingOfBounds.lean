/-
Non-collapsing from the three bounds on the entropy.
-/
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Riemannian.CurvatureNorm

/-!
# Non-collapsing from bounds on the entropy

Perelman's argument, with its three analytic inputs as hypotheses of a lemma: the entropy of the
initial metric is bounded below at bounded scales, the entropy at a later time of a density at a
scale dominates that of some density of the initial metric at the scale moved back, and a ball
with controlled curvature carries a density whose entropy is at most the logarithm of the volume
ratio.

* `Riemannian.exists_kappa_of_entropy_bounds`.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set MeasureTheory

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Non-collapsing from bounds on the entropy.** If the entropy of `G 0` is bounded below at
the scales up to `T + ρ²`, if entropies at the time `t` dominate entropies of `G 0` at scales
moved back by `t`, and if every ball with `|Rm| ≤ r⁻²` carries a density of entropy at most
`log (V / rⁿ) + C` at some scale at most `r²`, then the balls have volume at least `κ rⁿ`. -/
theorem exists_kappa_of_entropy_bounds
    (G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {T ρ : ℝ} {C₀ C : ℝ}
    (hlow : ∀ τ ∈ Ioc (0 : ℝ) (T + ρ ^ 2), ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
      (∀ x, 0 < u x) → ∫ x, u x ∂(Riemannian.volumeMeasure (G 0)) = 1 →
        -C₀ ≤ Global.entropy (G 0) τ u)
    (hmono : ∀ t ∈ Ico 0 T, ∀ τ > (0 : ℝ), ∀ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ →
      (∀ x, 0 < φ x) → ∫ x, φ x ∂(Riemannian.volumeMeasure (G t)) = 1 →
        ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
          ∫ x, u x ∂(Riemannian.volumeMeasure (G 0)) = 1 ∧
          Global.entropy (G 0) (τ + t) u ≤ Global.entropy (G t) τ φ)
    (hup : ∀ t ∈ Ico 0 T, ∀ (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ Riemannian.ball (G t) x r, curvatureNorm (G t) y ≤ (r ^ 2)⁻¹) →
        ∃ τ ∈ Ioc (0 : ℝ) (r ^ 2), ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧
          (∀ x, 0 < φ x) ∧ ∫ x, φ x ∂(Riemannian.volumeMeasure (G t)) = 1 ∧
          Global.entropy (G t) τ φ ≤
            Real.log ((Riemannian.volumeMeasure (G t) (Riemannian.ball (G t) x r)).toReal /
              r ^ n) + C) :
    ∃ κ > (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (x : M) (r : ℝ), 0 < r → r < ρ →
      (∀ y ∈ Riemannian.ball (G t) x r, curvatureNorm (G t) y ≤ (r ^ 2)⁻¹) →
        ENNReal.ofReal (κ * r ^ n) ≤
          Riemannian.volumeMeasure (G t) (Riemannian.ball (G t) x r) := by
  refine ⟨Real.exp (-C₀ - C), Real.exp_pos _, fun t ht x r hr hrρ hRm => ?_⟩
  obtain ⟨τ, hτ, φ, hφ, hφpos, hφ1, hW⟩ := hup t ht x r hr hRm
  obtain ⟨u, hu, hupos, hu1, hle⟩ := hmono t ht τ hτ.1 φ hφ hφpos hφ1
  have hscale : τ + t ∈ Ioc (0 : ℝ) (T + ρ ^ 2) :=
    ⟨by linarith [hτ.1, ht.1], by
      linarith [hτ.2, ht.2.le, pow_le_pow_left₀ hr.le hrρ.le 2]⟩
  have hlog := ((hlow _ hscale u hu hupos hu1).trans hle).trans hW
  set μ := Riemannian.volumeMeasure (G t)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure (G t)
  have hpos : 0 < (μ (Riemannian.ball (G t) x r)).toReal :=
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen (G t) (isOpen_ball (G t) x r)
      ⟨x, mem_ball_self (G t) x hr⟩).ne' (measure_ne_top μ _)
  have hrn : (0 : ℝ) < r ^ n := pow_pos hr n
  have h2 : Real.exp (-C₀ - C) ≤ (μ (Riemannian.ball (G t) x r)).toReal / r ^ n := by
    refine (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_log (div_pos hpos hrn)).le
  rw [le_div_iff₀ hrn] at h2
  exact (ENNReal.ofReal_le_ofReal h2).trans ENNReal.ofReal_toReal_le

/-- In dimension zero every ball of positive radius has volume at least one. -/
theorem exists_kappa_of_dim_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M]
    (G : ℝ → ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : M => TangentSpace (𝓡 0) x)) :
    ∃ κ > (0 : ℝ), ∀ (t : ℝ) (x : M) (r : ℝ), 0 < r →
      ENNReal.ofReal (κ * r ^ 0) ≤
        Riemannian.volumeMeasure (G t) (Riemannian.ball (G t) x r) :=
  ⟨1, one_pos, fun t x r hr => by
    simpa using one_le_volumeMeasure_ball_of_dim_zero (G t) x hr⟩

end Riemannian
