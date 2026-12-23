/-
The solid torus of the spanning disc of the unknot is the exterior of its standard tube.
-/
import Canon.Lemmas.Knot.UnknotSpanningDisc

/-!
# The exterior of the unknot, two definitions

`Manifold3.UnknotExterior` writes the exterior of the unknot of `S³` and its boundary torus by
equations in the coordinates of `ℝ⁴`.  They are the exterior and the boundary torus, in the sense
of `Knot.Tube`, of the standard tube of the great circle `x₂ = x₃ = 0`.

## Main results

* `Published3.Links.UnknotExterior.carrier_eq_exterior`: the exteriors agree.
* `Published3.Links.UnknotExterior.image_boundary_eq_boundaryTorus`: the boundary tori agree.
-/

namespace Published3.Links.UnknotExterior

/-- The solid torus `x₂² + x₃² ≥ 1/2` of `S³` is the exterior of the standard tube of the great
circle `x₂ = x₃ = 0`. -/
theorem carrier_eq_exterior :
    Manifold3.UnknotExterior.carrier = (Knot.SphereTube.tube 0).exterior :=
  Surgery.Unknot.exterior_tube_zero.symm

/-- The torus `x₂² + x₃² = 1/2` of `S³` is the boundary torus of the standard tube of the great
circle `x₂ = x₃ = 0`. -/
theorem image_boundary_eq_boundaryTorus :
    Subtype.val '' Manifold3.UnknotExterior.boundary =
      (Knot.SphereTube.tube 0).boundaryTorus 0 := by
  rw [Surgery.Unknot.boundaryTorus_tube_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have h : y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2 := hy
    exact ⟨⟨y, h.ge⟩, h, rfl⟩

end Published3.Links.UnknotExterior
