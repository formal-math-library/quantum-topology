import Canon.Lemmas.Port.Notions.Knot.Framed.FramingNumber
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Canon.Lemmas.Port.Notions.Manifold.OrientedHomeomorph
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Surgery presentations of oriented three-manifolds

A framed link in `ℝ³ ⊆ S³` presents the oriented manifold obtained by surgery with its framing
numbers. Presented manifolds are compared by orientation-preserving homeomorphisms, and the
linking matrix gives the two counts that normalise surgery invariants.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Port

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Two oriented three-manifolds are orientation-preservingly homeomorphic: some homeomorphism
between them preserves orientation.
-/
def AreOrientedHomeomorphic (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) N) : Prop :=
  ∃ h : M ≃ₜ N, IsTopologicallyOrientationPreserving o o' h

end Port
