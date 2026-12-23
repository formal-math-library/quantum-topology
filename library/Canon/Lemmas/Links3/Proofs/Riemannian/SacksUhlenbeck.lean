/-
The normalised perturbed energy of the proofs and the perturbed energy of Sacks and Uhlenbeck.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.EntropyPoincare
import Canon.Lemmas.Riemannian.Surgery.Width.PerturbedDensity
import Canon.Published3.HarmonicMap.SacksUhlenbeck

/-!
# The normalised perturbed energy of maps of the round sphere

The proofs read the round sphere on the plane with the metric `σ |dz|²`, `σ` the round density, and
use the density `((1 + |du|²) ^ α - 1) / (2 α)`, which at `α = 1` is the energy density.

## Main results

* `Published3.Links.SacksUhlenbeck.roundEnergyDensity_eq`: the energy density.
* `Published3.Links.SacksUhlenbeck.perturb_eq`,
  `Published3.Links.SacksUhlenbeck.perturbedDensity_eq`: the normalised densities.
* `Published3.Links.SacksUhlenbeck.perturbedEnergy_eq`: the normalised energy.
-/

open MeasureTheory Real

namespace Published3.Links.SacksUhlenbeck

open HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The energy density of the proofs is the official one of the round sphere. -/
theorem roundEnergyDensity_eq (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : ℂ → E) (z : ℂ) :
    Riemannian.Width.roundEnergyDensity G u z =
      surfaceEnergyDensity Riemannian.Width.roundDensity G u z :=
  rfl

/-- The perturbation of the energy density `e` of a map is `(d - 1) / (2 α)`, where
`d = (1 + |du|²) ^ α` is the official perturbed density. -/
theorem perturb_eq (σ : ℂ → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (α : ℝ) (u : ℂ → E) (z : ℂ) :
    Riemannian.Width.perturb α (surfaceEnergyDensity σ G u z) =
      (HarmonicMap.perturbedDensity σ G α u z - 1) / (2 * α) :=
  rfl

/-- The perturbed density of the proofs at the squared length `|u_x|² + |u_y|²` of the derivative of
a map is `σ (d - 1) / (2 (1 + ε))`, where `d` is the official perturbed density with the exponent
`1 + ε`. -/
theorem perturbedDensity_eq (σ : ℂ → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (u : ℂ → E) (z : ℂ) :
    Riemannian.Width.perturbedDensity (σ z) ε (2 * energyDensity G u z) =
      σ z * ((HarmonicMap.perturbedDensity σ G (1 + ε) u z - 1) / (2 * (1 + ε))) := by
  rw [Riemannian.Width.perturbedDensity, mul_div_cancel_left₀ _ two_ne_zero]
  rfl

/-- **The perturbed energy of the proofs** is `(E_α - 4 π) / (2 α)`, where `E_α` is the perturbed
energy of Sacks and Uhlenbeck of a map of the round sphere and finite. -/
theorem perturbedEnergy_eq {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hG : ∀ x v, 0 ≤ G x v v) {α : ℝ}
    {u : ℂ → E} (hu : Integrable fun z =>
      HarmonicMap.perturbedDensity Riemannian.Width.roundDensity G α u z *
        Riemannian.Width.roundDensity z) :
    Riemannian.Width.perturbedEnergy G α u =
      ((HarmonicMap.perturbedEnergy Riemannian.Width.roundDensity G α Set.univ u).toReal - 4 * π) /
        (2 * α) := by
  have h0 (z : ℂ) : 0 ≤ HarmonicMap.perturbedDensity Riemannian.Width.roundDensity G α u z *
      Riemannian.Width.roundDensity z := by
    have h := Riemannian.Width.roundDensity_pos z
    have h' : 0 ≤ surfaceEnergyDensity Riemannian.Width.roundDensity G u z :=
      div_nonneg (div_nonneg (add_nonneg (hG _ _) (hG _ _)) zero_le_two) h.le
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) h.le
  rw [HarmonicMap.perturbedEnergy, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hu.1,
    ← Riemannian.Width.integral_roundDensity,
    ← integral_sub hu Riemannian.Width.integrable_roundDensity, ← integral_div]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change Riemannian.Width.roundDensity z *
      ((HarmonicMap.perturbedDensity Riemannian.Width.roundDensity G α u z - 1) / (2 * α)) =
    (HarmonicMap.perturbedDensity Riemannian.Width.roundDensity G α u z *
      Riemannian.Width.roundDensity z - Riemannian.Width.roundDensity z) / (2 * α)
  ring

end Published3.Links.SacksUhlenbeck
