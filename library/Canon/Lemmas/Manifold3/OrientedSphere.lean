/-
The 3-sphere as an oriented 3-manifold.
-/
import Canon.Manifold.OrientedManifold
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The 3-sphere as an oriented 3-manifold

The unit sphere of `ℝ⁴` with its standard orientation is an oriented 3-manifold in the sense of
`Manifold.OrientedManifold`, and it is connected.  Tests and counter-proofs of notions about
oriented 3-manifolds use it as their first example.

## Main declarations

* `Manifold3.orientedSphere`: the 3-sphere with its standard orientation.
* `Manifold3.connectedSpace_orientedSphere`: it is connected.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- The 3-sphere with its standard orientation, as an oriented 3-manifold. -/
noncomputable def orientedSphere : Manifold.OrientedManifold.{0} (𝓡 3) where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The 3-sphere is connected. -/
theorem connectedSpace_orientedSphere : ConnectedSpace orientedSphere.carrier :=
  Manifold.connectedSpace_sphere 3

end Manifold3
