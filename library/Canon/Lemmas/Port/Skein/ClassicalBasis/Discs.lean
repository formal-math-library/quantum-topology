import Canon.Lemmas.Port.Manifold.InvarianceOfDomain
import Canon.Lemmas.Port.Manifold.Recharting
import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Lemmas.Port.Skein.MarkedOrderCharacter
import Canon.Lemmas.Port.Notions.Manifold.Surface.Marked
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Embedded discs in marked surfaces

The open part of an embedded closed disc in a marked surface is open and consists of interior
points, and the edge consists of limit points of it at which the closed disc is no neighbourhood.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Port.MarkedSurface

variable {S : MarkedSurface}

/-- A marked surface is a topological manifold with boundary. -/
lemma isTopologicalManifold : IsTopologicalManifoldWithBoundary 2 S.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  isTopologicalManifoldWithBoundary_of_chartedSpace

end Port.MarkedSurface

end
