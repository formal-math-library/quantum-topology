import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Canon.Published3.Seifert.CircleAction

/-!
# The orbits of the weighted circle action on the 3-sphere

The relation `Manifold3.WeightedAction.IsOrbit a b` on the points of the 3-sphere is the official
partition `Published3.Seifert.sphereFibres a b` into the orbits of the circle action
`θ • (u, v) = (θ ^ a * u, θ ^ b * v)`.
-/

namespace Published3.Links

/-- **The orbits.**  Two points lie in one orbit of the weighted circle action exactly when they lie
on one fibre of type `(a, b)`. -/
theorem isOrbit_iff_sphereFibres (a b : ℤ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold3.WeightedAction.IsOrbit a b x y ↔ Seifert.sphereFibres a b x y :=
  Iff.rfl

end Published3.Links
