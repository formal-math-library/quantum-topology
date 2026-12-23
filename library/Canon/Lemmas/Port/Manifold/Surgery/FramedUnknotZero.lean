import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Port.Manifold.Descent
import Canon.Lemmas.Port.Manifold.OpensVal
import Canon.Lemmas.Port.Manifold.Sphere.ChartOrientation
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Knot.HopfPair
import Canon.Lemmas.Port.Knot.LinkingNumber
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Manifold.DehnSurgery
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.Port.Knot.SphereThree
import Canon.Lemmas.Port.Notions.Manifold.DehnFilling
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Knot.FramingNumber
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Analysis.SmoothLog
import Canon.Lemmas.Port.Topology.LoopWinding
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Manifold.Unknot.SeifertTube
import Canon.Lemmas.Port.Knot.SphereChart
import Canon.Lemmas.Port.Manifold.Unknot.Tube

/-!
# Zero surgery on the unknot as surgery on a framed link

The round tube about the unit circle of the sphere is the tube of the untwisted coordinates. Surgery
on it in the sense of framed links is integral surgery with framing zero, so it gives the product of
the circle and the two-sphere and does not give a simply connected manifold.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology Real Port.SphereThree

namespace Port.CircleSurgery

open UnknotTube (tube)

/-- Stereographic coordinates are a local diffeomorphism into the sphere. -/
lemma isLocalDiffeomorphAt_toSphereThree (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn (fun y _ => (preservesOrientationAt_toSphereThree y).bijective)
    (mem_univ x)

end Port.CircleSurgery
