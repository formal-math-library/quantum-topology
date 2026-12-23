/-
The series of the normalised projective connection at the points of a curve exist and are unique.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Extension

/-!
# The normalised projective connection of a curve

The Riemann relations supply the two facts on periods from which the normalised differentials of
the second kind come, for every Lagrangian subgroup of the first cohomology.  So each coordinate
has exactly one series of the projective connection.

## Main results

* `FarTopology.ConformalBlocks.exists_isNormalisedConnectionAt`: the series exist.
* `FarTopology.ConformalBlocks.IsNormalisedConnectionAt.unique`: they are unique.
-/

open Set AlgebraicTopology BordismB
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}

/-- Every coordinate has a series of the projective connection normalised on a Lagrangian
subgroup. -/
theorem exists_isProjectiveConnectionSeries (hL : S.IsCupLagrangian L) {x : S.carrier}
    {ξ : OpenPartialHomeomorph S.carrier ℂ}
    (hξ : letI := C.chartedSpace; ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier)
    (hx : x ∈ ξ.source) (hξx : ξ x = 0) :
    letI := C.chartedSpace
    ∃ s, IsProjectiveConnectionSeries S L x ξ s := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  obtain ⟨N, -, hN⟩ := exists_reflection_hasZeroPeriods C hL
  exact exists_isProjectiveConnectionSeries_of_periods C.hasRegularCharts C.contMDiffOn_chart
    (fun k hk => ⟨_, (N ⟨k, hk⟩).2, (hN _ ⟨k, hk⟩).1 rfl⟩) hξ hx hξx

/-- Coordinates which agree near the point have one series of the projective connection. -/
theorem isProjectiveConnectionSeries_unique (hL : S.IsCupLagrangian L) {x : S.carrier}
    {ξ ξ' : OpenPartialHomeomorph S.carrier ℂ} {s s' : LaurentSeries ℂ}
    (heq : (ξ : S.carrier → ℂ) =ᶠ[nhds x] ξ')
    (h : letI := C.chartedSpace; IsProjectiveConnectionSeries S L x ξ s)
    (h' : letI := C.chartedSpace; IsProjectiveConnectionSeries S L x ξ' s') : s = s' := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  exact h.eq_of_eventuallyEq C.hasRegularCharts C.contMDiffOn_chart
    (fun θ hθ h0 => eq_zero_of_hasZeroPeriods_compl C hL (finite_singleton x) hθ h0) heq h'

variable {T : MarkedSurface} {m m' : ℕ} {c : PointedCurve T m}

/-- **The normalised projective connection exists** at the points of every pointed curve. -/
theorem exists_isNormalisedConnectionAt (c : PointedCurve T m) :
    ∃ σ, IsNormalisedConnectionAt c σ := by
  choose σ hσ using fun i => exists_isProjectiveConnectionSeries c.complexStructure
    T.isIntegralLagrangian (x := c.point i) (ξ := c.insertion.coord i) (c.insertion.2 i).1
    (c.insertion.2 i).2.1 (c.insertion.2 i).2.2
  exact ⟨σ, hσ⟩

/-- **The normalised projective connection is unique.** -/
theorem IsNormalisedConnectionAt.unique {σ σ' : PointIndex T m → LaurentSeries ℂ}
    (h : IsNormalisedConnectionAt c σ) (h' : IsNormalisedConnectionAt c σ') : σ = σ' :=
  funext fun i => isProjectiveConnectionSeries_unique c.complexStructure T.isIntegralLagrangian
    Filter.EventuallyEq.rfl (h i) (h' i)

end FarTopology.ConformalBlocks

end
