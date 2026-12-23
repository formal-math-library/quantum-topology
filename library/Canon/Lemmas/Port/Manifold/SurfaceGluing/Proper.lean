import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.Lemmas.Port.Manifold.InverseWithin
import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Data.Fintype.Pi
import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The projection of a cut surface is proper

The interior of the pieces lies over no cut and is dense, so a sequence of points of the pieces
whose images converge accumulates over the limit: the projection is closed with finite fibres.

## Main results

* `Port.SurfaceGluing.isProperMap_proj`: the projection of all pieces is proper.
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology

namespace Port

/-- A marked surface, being compact, is second countable. -/
theorem MarkedSurface.secondCountableTopology_carrier (S : MarkedSurface) :
    SecondCountableTopology S.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier

end Port

end
