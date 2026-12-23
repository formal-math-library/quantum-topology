/-
The coordinates along horns that the local entropy bound takes.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.History
import Canon.Lemmas.Riemannian.Surgery.Entropy.HornData

/-!
# The supply of coordinates along horns

* `Riemannian.Surgery.exists_hasHornCoordinates`: at fine parameters every surgery has the
  coordinate along its horns at every scale, with a constant of the gain that depends on `ε` only.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Riemannian.Surgery

universe u

open Coord (Space)

/-- **Coordinates along horns at every scale.** -/
theorem exists_hasHornCoordinates :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ Cg : ℝ, ∀ C : ℝ, ∀ r > (0 : ℝ),
      ∃ Λ ρ R₀ δ₀ h₀ : ℝ, 1 ≤ ρ ∧ ρ ^ 3 ≤ 2 ∧ 0 ≤ R₀ ∧ 0 < δ₀ ∧ 0 < h₀ ∧
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → 0 < P.δ → P.δ ≤ δ₀ →
        0 < P.h → P.h ≤ h₀ → ∀ b : ℝ, HasHornCoordinates.{u} P Cg Λ ρ R₀ b := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_hornData_caps.{u}
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨Cg, h⟩ := h ε hε
  refine ⟨Cg, fun C r hr => ?_⟩
  obtain ⟨Λ, ρ, R₀, δ₀, h₀, hρ, hρ3, hR₀, hδ₀, hh₀, hP⟩ := h C r hr
  have hc : 0 < capRadius := by
    simp only [capRadius]
    positivity
  refine ⟨Λ, ρ, R₀, min δ₀ capRadius⁻¹, h₀, hρ, hρ3, hR₀, lt_min hδ₀ (inv_pos.2 hc), hh₀,
    fun P hPε hPC hPr hδ hδle hh hhle b A B old hs _ _ _ hCN τ hτ => ?_⟩
  obtain ⟨N, s, hsm, hsub, htop, hgrad, hlow, hcap, hgain⟩ :=
    hP P hPε hPC hPr hδ (hδle.trans (min_le_left _ _)) hh hhle A B old hs hCN
  have hsmall : capRadius < Real.exp P.δ⁻¹ := by
    linarith [Real.add_one_le_exp P.δ⁻¹, (le_inv_comm₀ hc hδ).2 (hδle.trans (min_le_right _ _))]
  exact ⟨N, s, hsm, hsub, htop, hgrad, fun {_} _ j hj v hv hv0 => hgain τ hτ.1 j hj v hv hv0,
    fun x _ hx => hlow x hx, fun Q ψ hQ hψ z hz =>
      hcap Q ψ hQ hψ z (Metric.closedBall_subset_ball hsmall hz)⟩

end Riemannian.Surgery
