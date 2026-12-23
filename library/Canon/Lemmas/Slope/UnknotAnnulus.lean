/-
The spanning disc and a meridional annulus of the exterior of the unknot: connectedness and
injectivity on fundamental groups.
-/
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Slope.UnknotSlope

/-!
# Two surfaces of the exterior of the unknot

The exterior of the standard tube of the great circle of the 3-sphere is a solid torus
`D² × S¹`.  The spanning disc of the unknot is the disc `D² × {1}`, and the great 2-sphere
`x₀ = 0` cuts out of the exterior the annulus `{re z = 0}`, the product of a diameter of the disc
with the circle.  Both surfaces are connected, and the annulus is injective on fundamental
groups, being a retract of the solid torus.
-/

open scoped Manifold ContDiff
open Set Metric Topology

namespace Manifold3

namespace SolidTorus

/-- The spanning disc `D² × {1}` of the solid torus is connected. -/
theorem isConnected_spanningDisc : IsConnected spanningDisc := by
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  rw [← range_discMap]
  exact isConnected_range discMap.continuous

end SolidTorus

namespace BoundaryArcs

/-- The annulus `{re z = 0}` of the solid torus is connected. -/
theorem isConnected_diameterAnnulus : IsConnected diameterAnnulus := by
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  have : ConnectedSpace diameterAnnulus := diameterAnnulusHomeomorph.symm.surjective.connectedSpace
    diameterAnnulusHomeomorph.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- The annulus `{re z = 0}` of the solid torus is injective on fundamental groups: the solid
torus retracts onto it. -/
theorem isPi1Injective_diameterAnnulus : IsPi1Injective diameterAnnulus :=
  isPi1Injective_of_retraction diameterRetract continuous_diameterRetract diameterRetract_mem
    fun _ hx => diameterRetract_of_mem hx

end BoundaryArcs

end Manifold3

namespace Knot.SphereTube

/-- The spanning disc of the unknot is connected. -/
theorem isConnected_spanningDisc : IsConnected spanningDisc := by
  have h := Manifold3.SolidTorus.isConnected_spanningDisc
  rw [← Manifold3.UnknotExterior.homeomorph_image_spanningDisc,
    ← exteriorHomeomorph_image_spanningDisc, Homeomorph.isConnected_image,
    Homeomorph.isConnected_image] at h
  exact h

/-- The annulus cut out of the exterior of the unknot by the great 2-sphere `x₀ = 0` is
connected. -/
theorem isConnected_preimage_crossSphere :
    IsConnected (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  have h := Manifold3.BoundaryArcs.isConnected_diameterAnnulus
  rwa [← exteriorSolidTorus_image_crossSphere, Homeomorph.isConnected_image] at h

/-- The annulus cut out of the exterior of the unknot by the great 2-sphere `x₀ = 0` is
injective on fundamental groups. -/
theorem isPi1Injective_preimage_crossSphere :
    Manifold3.IsPi1Injective (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  rw [← Manifold3.isPi1Injective_image_iff exteriorSolidTorus,
    exteriorSolidTorus_image_crossSphere]
  exact Manifold3.BoundaryArcs.isPi1Injective_diameterAnnulus

end Knot.SphereTube
