/-
Transport charts of smooth families of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyBridge
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Horizontal

/-!
# Transport charts of smooth families

Round every parameter of a smooth family of pointed curves a ball carries the moving spaces of
functions, the fields of motions in all directions and the normalised projective connection,
whose coefficients are smooth in the parameter.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.hasTransportCharts`.
-/

noncomputable section

open BordismB Metric
open scoped ContDiff

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [DecidableEq (PointIndex S m)] {c : P → PointedCurve S m}

/-- **A smooth family has transport charts.** -/
theorem PointedCurve.IsSmoothFamily.hasTransportCharts (hc : PointedCurve.IsSmoothFamily c) :
    HasTransportCharts c := by
  intro p₀
  obtain ⟨J, ℓ, hJ, hp₀, hm, -, h⟩ := hc.exists_familyBridge p₀
  choose σ hσ using fun p => exists_isNormalisedConnectionAt (c p)
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ p₀ hp₀
  obtain ⟨h₁, h₂⟩ := h (ball p₀ r) hrJ isOpen_ball
  refine ⟨ball p₀ r, ℓ, σ, mem_ball_self hr, isOpen_ball, (convex_ball p₀ r).isPreconnected, h₁,
    h₂, fun p hp => hm p (hrJ hp),
    fun i => ⟨fun k => (hc.contDiff_connection_coeff hσ i k).contDiffOn, 0, fun p k hk => ?_⟩,
    fun p _ => hσ p⟩
  obtain ⟨-, η, d, -, hd, -⟩ := hσ p i
  exact hd k hk

end FarTopology.ConformalBlocks

end
