import Canon.Lemmas.Port.Manifold.FundamentalCycle.Existence
import Canon.Lemmas.Port.Topology.CupCochain
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.RealFirstCohomology
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The cup product form of a closed oriented surface

On a closed oriented surface the cup product of two classes of the first real cohomology,
evaluated on the fundamental class, is a bilinear form.

## Main definitions

* `Port.ClosedOrientedManifold.cupForm X`: the form of a closed oriented surface.
-/

noncomputable section

open scoped Manifold

namespace Port

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The real one-cochain `a` represents the class `u`: on every cycle it takes the value of `u` on
the homology class of the cycle. -/
def RealFirstCohomology.IsRepresentedBy (u : RealFirstCohomology X)
    (a : SingularSimplex X 1 → ℝ) : Prop :=
  ∀ z : singularCycles X 0, evalChain a z.1 = u (cycleClass X 0 z)

end Port

end
