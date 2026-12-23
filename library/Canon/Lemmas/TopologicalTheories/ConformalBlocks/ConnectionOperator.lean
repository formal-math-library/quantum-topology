/-
The operator of the twisted connection along a motion, with the projective connection normalised on
a Lagrangian subgroup.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.TopologicalTheories.ConformalBlocks.Vacua

/-!
# The operator of the twisted connection

Along a motion with expansions `ℓ` the vacua twisted by the power `c / 2` of the ghost vacua move by
Sugawara's operator of `ℓ` and by the number `(c / 12) ∑ Res (S_L ℓ)`, where `S_L` is the projective
connection normalised on the Lagrangian subgroup `L`.

## Main definitions

* `FarTopology.ConformalBlocks.IsNormalisedConnectionAt`: the series of `S_L` at the points.
* `FarTopology.ConformalBlocks.connectionOperator`: the operator of a motion.
-/

noncomputable section

open BordismB

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface}

/-- The family `σ` gives, at each point of the pointed curve, the series of the projective
connection normalised on the Lagrangian subgroup `L`, by default that of the surface, in the
coordinate there. -/
def IsNormalisedConnectionAt {m : ℕ} (c : PointedCurve S m)
    (σ : PointIndex S m → LaurentSeries ℂ)
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
      S.lagrangian) : Prop :=
  ∀ i,
    letI := c.complexStructure.chartedSpace
    IsProjectiveConnectionSeries S.surface L (c.point i) (c.insertion.coord i) (σ i)

/-- The operator of the twisted connection on a tensor: the operator of the expansions `ℓ` of a
motion, plus `c / 12` times the sum of the residues of `σ ℓ`. -/
def connectionOperator {m : ℕ} (l : S.points → Weight N K)
    (ℓ σ : PointIndex S m → LaurentSeries ℂ) : Module.End ℂ (StateSpace hN l m) :=
  motionOperator hN l ℓ + (centralCharge N K / 12 * ∑ i, (σ i * ℓ i).coeff (-1)) • LinearMap.id

end FarTopology.ConformalBlocks

end
