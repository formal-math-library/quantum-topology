/-
The vacua of pointed curves of a marked surface are finite-dimensional.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Finite

/-!
# Vacua of pointed curves

The Laurent tails of functions have finite codimension on every compact Riemann surface, connected
or not, with any number of marked points.  So the vacua of a pointed curve are finite-dimensional.

## Main results

* `FarTopology.ConformalBlocks.finiteDimensional_vacua`: finite-dimensional vacua.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent
  QuantumGroup

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- **The vacua of a pointed curve are finite-dimensional.** -/
theorem finiteDimensional_vacua {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (l : S.points → Weight N K) : FiniteDimensional ℂ (vacua hN c l) := by
  unfold vacua
  let := Classical.decEq (PointIndex S m)
  have : Module.Finite ℂ ((⨂[ℂ] i, slModule hN (pointWeight hN l i)) ⧸
      conformalRelations c.insertion fun i => slRep hN (pointWeight hN l i)) :=
    finite_quotient_conformalRelations_sl hN c.insertion (pointWeight hN l)
  exact Module.Finite.equiv (Submodule.dualQuotEquivDualAnnihilator
    (conformalRelations c.insertion fun i => slRep hN (pointWeight hN l i)))

/-- On a connected curve with at least one point the vacua of a pointed curve are the vacua of
the insertion of its points. -/
theorem vacua_eq_slVacua {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    [ConnectedSpace c.complexStructure.Curve] [Nonempty (PointIndex S m)]
    (l : S.points → Weight N K) :
    haveI := Classical.decEq (PointIndex S m)
    vacua hN c l = slVacua hN c.insertion (pointWeight hN l) := rfl

end FarTopology.ConformalBlocks

end
