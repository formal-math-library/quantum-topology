/-
The rotations at the corners of the square of the Fermat surface.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.SquareCorners
import Canon.Published3.Manifold3.LensRotation

/-!
# Rotations at the corners of the square of the Fermat surface

At a corner of the square of the Fermat surface the group `ℤ/N` acts by rotations of `ℝ⁴`.  In the
complex coordinates these are the rotations of `ℂ²` whose quotient of the sphere is a lens space.

## Main results

* `Published3.Links.RationalSurgery.cornerRot_eq`
-/

namespace Published3.Links.RationalSurgery

open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.Manifold3
  FurtherProofs.RationalSurgery.Knot.CassonGordon

/-- The rotation at a corner of an element of `ℤ/N`, with the weights `1` and `q`, is its rotation
of `ℂ²` for the lens space `L(N, q)`, in real coordinates. -/
theorem cornerRot_eq (N : ℕ) [NeZero N] (q : ℤ) (h : Multiplicative (ZMod N)) :
    SquareSurface.cornerRot N q h =
      coordIsometry.symm.trans ((lensRotation N q h).trans coordIsometry) := by
  have key : lensRotation N q h = Manifold3.ComplexSphere.rotLinear (ZMod.toCircle h.toAdd)
      (ZMod.toCircle ((q : ZMod N) * h.toAdd)) := by
    ext x i
    fin_cases i <;> simp [lensRotation, Manifold3.ComplexSphere.rotLinear]
  rw [key]
  rfl

end Published3.Links.RationalSurgery
