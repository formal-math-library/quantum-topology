/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Parallel

/-!
# Covariantly constant families of vacua

Along every smooth path of pointed curves a vacuum extends to exactly one covariantly constant
family of vacua.

## Main result

* `FarTopology.ConformalBlocks.existsUnique_isHorizontal`
-/

open BordismB

namespace FarTopology.ConformalBlocks

/-- **Parallel transport of vacua**: along a smooth path of pointed curves every vacuum of one curve
extends to exactly one covariantly constant family of vacua. -/
theorem existsUnique_isHorizontal {N K m : ℕ} {S : MarkedSurface} (hN : 2 ≤ N)
    (l : S.points → Weight N K) {c : ℝ → PointedCurve S m} (hc : PointedCurve.IsSmoothPath c)
    (t₀ : ℝ) {Φ₀ : Module.Dual ℂ (StateSpace hN l m)} (hΦ₀ : Φ₀ ∈ vacua hN (c t₀) l) :
    ∃! Φ : ℝ → Module.Dual ℂ (StateSpace hN l m),
      Φ t₀ = Φ₀ ∧ (∀ t, Φ t ∈ vacua hN (c t) l) ∧ IsHorizontal hN c l Φ := by
  obtain ⟨Φ, h₀, hv, hΦ⟩ := (hasParallelTransport hN l).exists_horizontal hc t₀ _ hΦ₀
  exact ⟨Φ, ⟨h₀, hv, hΦ⟩, fun Ψ h => funext <|
    (hasParallelTransport hN l).eq_of_horizontal hc h.2.1 h.2.2 hv hΦ (h.1.trans h₀.symm)⟩

end FarTopology.ConformalBlocks
