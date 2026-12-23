/-
Three-dimensional kappa solutions have zero asymptotic volume ratio.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.Decay
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.BlowUpLimits

/-!
# The asymptotic volume ratio vanishes

At positive asymptotic volume ratio blow-ups at infinity bound `R d²`, and blow-downs exclude a
bounded `R d²`.

* `Riemannian.KappaSolutions.hasZeroVolumeRatio_three`: the conclusion.
-/

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.KappaSolutions

/-- **No kappa solution of dimension three has positive asymptotic volume ratio.** -/
theorem hasZeroVolumeRatio_three {κ : ℝ} :
    HasZeroVolumeRatio 3 κ := by
  intro H _ _ _ _ _ _ _ h hh p θ hθ
  by_contra! hvol
  obtain ⟨A, hA⟩ :=
    hh.exists_scal_mul_sq_le_of_volume_ratio hθ fun r hr => hvol r hr
  exact hh.false_of_quadratic_decay hθ (fun r hr => hvol r hr) hA

end Riemannian.KappaSolutions
