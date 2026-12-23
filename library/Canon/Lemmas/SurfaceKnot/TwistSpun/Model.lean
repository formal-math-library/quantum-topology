/-
The model surface of the twist-spun trefoil.
-/
import Canon.SurfaceKnot.Projection
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.SurfaceKnot.TwistSpun.Height
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The model of the twist-spun trefoil

The turning long trefoil is spun about a plane while it makes two turns.  The point of the sphere
with the angle `φ / 2` about the first axis and the parameter `t` on the arc goes to the point
`sheetValue (φ, t)`, whose last coordinate is the height.  A surface-knot is a model when it is
given by this formula for `|t| ≤ 7` and has no other crossings or branch points.

## Main definitions

* `SurfaceKnot.TwistSpun.spherePoint`: the polar coordinates of the sphere, positively oriented.
* `SurfaceKnot.TwistSpun.sheetPoint`, `SurfaceKnot.TwistSpun.sheetValue`: the parameters.
* `SurfaceKnot.TwistSpun.IsModel`: the models, with the sign of their orientation.
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace SurfaceKnot.TwistSpun

/-- The point of the unit sphere with the angle `θ` about the first axis and the polar angle `v`
from the negative first axis. -/
def spherePoint (θ v : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[-cos v, sin v * cos θ, sin v * sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [Fin.sum_univ_three]
    linear_combination sin v ^ 2 * sin_sq_add_cos_sq θ + sin_sq_add_cos_sq v⟩

/-- The polar angle of the parameter `t` of the arc; the interval `|t| ≤ 64 / 9` goes to the
middle third of `[0, π]`. -/
def polarAngle (t : ℝ) : ℝ := (9 * t / 64 + 3) * π / 6

/-- The point of the sphere with the angle `φ / 2` and the parameter `t`. -/
def sheetPoint (q : ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  spherePoint (q.1 / 2) (polarAngle q.2)

/-- The distance of the point at `(φ, t)` from the plane of spinning. -/
def spinRadius (q : ℝ × ℝ) : ℝ := 2 + turnedY q.1 q.2 / 1024

/-- The point of four-space over the parameters `(φ, t)`. -/
def sheetValue (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[trefoilX q.2 / 64, spinRadius q * cos (q.1 / 2), spinRadius q * sin (q.1 / 2),
    turnedZ q.1 q.2 / 1024]

/-- The orientation of the sphere with the given sign: the standard one for `1`, the other one
for `-1`. -/
def signedOrientation (ε : ℝ) :
    Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  if 0 < ε then Manifold.sphereOrientation 2 else -Manifold.sphereOrientation 2

/-- A model of the twist-spun trefoil with the orientation of sign `ε`. -/
structure IsModel (L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (ε : ℝ) :
    Prop where
  /-- The sign is one or minus one. -/
  sign : ε = 1 ∨ ε = -1
  /-- The orientation has the sign. -/
  orientation : L.orientation = signedOrientation ε
  /-- The formula near the knotted part. -/
  toFun_sheetPoint : ∀ q : ℝ × ℝ, |q.2| ≤ 7 → L.toFun (sheetPoint q) = sheetValue q
  /-- Away from the knotted part the projection is an embedding and misses the rest. -/
  outer : ∀ a, (∀ q : ℝ × ℝ, |q.2| < 7 → sheetPoint q ≠ a) →
    Function.Injective (L.shadowDeriv a) ∧ ∀ b, L.shadow b = L.shadow a → b = a

end SurfaceKnot.TwistSpun
