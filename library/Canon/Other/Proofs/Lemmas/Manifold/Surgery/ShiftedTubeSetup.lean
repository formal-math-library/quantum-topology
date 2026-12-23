import Canon.Other.Proofs.Lemmas.Analysis.SectionProfile
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTube

/-!
# The shifted tubes of section profiles

A tube with a small Lipschitz section and a profile of it is a shifted tube.

## Main definitions

* `Canon.ShiftedTube.ofProfile`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff NNReal

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The shifted tube of a tube, a small Lipschitz section and a profile of it. -/
def ShiftedTube.ofProfile (σ : ℝ × ℂ → M) (f : ℝ → ℂ) (c : ℝ × ℝ → ℂ)
    (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σ p)
    (hσp : ∀ t z, σ (t + 1, z) = σ (t, z))
    (hσ : ∀ p q, σ p = σ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hc : IsSectionProfile f c) (hK : ∃ K, LipschitzWith K f) (hf : ∀ t, ‖f t‖ ≤ 1 / 4) :
    ShiftedTube M where
  tube := σ
  curve := f
  family := c
  tube_periodic := hσp
  tube_localDiffeomorph := hσd
  tube_eq_imp p q _ _ := hσ p q
  exists_lipschitz := hK
  norm_curve_le := hf
  continuous_family := hc.continuous
  family_periodic := hc.periodic
  family_zero := hc.apply_zero
  family_lipschitz r _ r' _ t := by
    simpa [dist_eq_norm] using (hc.lipschitz t).dist_le_mul r r'
  contDiffOn_family := hc.contDiffOn.mono fun _ hp => ⟨hp, trivial⟩

end Canon

end
