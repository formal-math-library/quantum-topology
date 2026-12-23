/-
Positive asymptotic volume ratio bounds the curvature at infinity quadratically.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.LevelVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Limit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Splitting
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.BlowUpLimits
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.RoundFactor

/-!
# Blow-ups at infinity of three-dimensional kappa solutions

If the volume ratios of a three-dimensional kappa solution at the time zero are bounded below and
`R d(o, ·)²` is not bounded, the blow-up at infinity is a kappa solution that splits off a line,
so has a parallel potential, and has volume ratios bounded below, so no compact level.  But the
levels of parallel potentials are kappa solutions of dimension two, so compact.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_scal_mul_sq_le_of_volume_ratio`: the bound
  `R ≤ A / d²`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian.KappaSolutions

variable {κ θ : ℝ} {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **Positive volume ratio gives `R ≤ A / d²`.** -/
theorem IsKappaSolution.exists_scal_mul_sq_le_of_volume_ratio (h : IsKappaSolution κ g)
    {o : M} (hθ : 0 < θ)
    (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (θ * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) o r)) :
    ∃ A, ∀ x r, 0 ≤ r →
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g 0).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) o x = ENNReal.ofReal r) →
        Global.scal (g 0) x * r ^ 2 ≤ A := by
  by_contra hunb
  obtain ⟨H, _, _, _, _, _, _, _, hH, p, θ', hsol, hd, ⟨σ, hσ⟩, hθ', hv⟩ :=
    h.exists_line_limit hasBlowUpLimits_three hθ hvol hunb
  obtain ⟨φ, hφ⟩ := hsol.exists_isParallelPotential hd hσ
  obtain ⟨r, hr, hlt⟩ := (hsol.nonneg 0 le_rfl).exists_volumeMeasure_lt_of_isCompact
    (hsol.isComplete 0 le_rfl) hd (by norm_num) hφ.smooth (hφ.unit 0 le_rfl)
    (hsol.isCompact_level hφ 0) p hθ'
  exact hlt.not_ge (hv r hr)

end Riemannian.KappaSolutions
