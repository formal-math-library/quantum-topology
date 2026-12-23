/-
The cabling annulus of the trefoil is an essential surface, and 6 is a boundary slope.
-/
import Canon.Lemmas.Knot.TrefoilCliffordCollar
import Canon.Lemmas.Knot.TrefoilSpanningArc
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Manifold3.AnnulusEssential
import Canon.Lemmas.Slope.CablingAnnulus

/-!
# The cabling annulus of the trefoil

The trefoil `T(2, 3)` lies on the Clifford torus of the 3-sphere, and the Clifford torus meets
the exterior of a tube of the trefoil in an annulus, the *cabling annulus*.  This file proves
that the cabling annulus is an essential surface of the exterior, so that its boundary slope `6`
with respect to the zero-framed tube is a boundary slope of the trefoil.

The proof puts together four facts.

* The annulus has a product neighbourhood in the exterior
  (`Knot.TorusKnotTube.exists_cliffordCollar`), so it is a properly embedded two-sided surface.
* The direction of the function `z₁² - z₂³` maps the exterior to the circle, and winds six times
  along the core of the annulus (`Knot.TorusKnotTube.exists_windingMap_annulus`): the annulus is
  incompressible.
* The arc across the annulus is not homotopic, with fixed end points, to a path in the boundary
  torus (`Knot.TorusKnotTube.not_homotopic_of_forall_mem_boundaryTorus`, a computation in the
  group `⟨x, y | x² = y³⟩` of the trefoil): the annulus is boundary-incompressible.
* The boundary circles of the annulus have slope `6` on the boundary torus of the zero-framed
  tube (`Knot.TorusKnotTube.hasSlopeCurves_cablingAnnulus`).

## Main results

* `Knot.TorusKnotTube.isEssentialSurface_cliffordAnnulus_two_three`: the cabling annulus of the
  trefoil is an essential surface of the exterior of the trefoil.
* `Knot.TorusKnotTube.isSlopeSurface_cliffordAnnulus_two_three_iff`: it is an essential surface
  of boundary slope `6/1`, and of no other slope.
* `Knot.TorusKnotTube.isBoundarySlope_torusKnot_two_three`: `6` is a boundary slope of the
  trefoil.
-/

open scoped Manifold ContDiff
open Set Metric Topology unitInterval

namespace Knot.TorusKnotTube

/-- **The cabling annulus of the trefoil is essential.**  The part of the Clifford torus in the
exterior of the zero-framed tube of the trefoil `T(2, 3)` is an essential surface of the
exterior: a properly embedded, two-sided annulus that is incompressible and
boundary-incompressible. -/
theorem isEssentialSurface_cliffordAnnulus_two_three (h : Int.gcd 2 3 = 1) :
    Manifold3.IsEssentialSurface
      (Subtype.val ⁻¹' cliffordTorus : Set ↥(tube 2 3 h (-(2 * 3))).exterior) := by
  obtain ⟨c, hc, hval, hrange⟩ := exists_cliffordCollar h
  obtain ⟨ρ, g, hρ⟩ := exists_windingMap_annulus h (-(2 * 3))
  rw [← hrange]
  have hcl : IsClosed (range fun y : Circle × I => c (y, 0)) := by
    rw [hrange]
    have h1 : IsClosed (cliffordTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      have hc' : ∀ i : Fin 4, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          x.1 i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
      exact isClosed_eq (((hc' 0).pow 2).add ((hc' 1).pow 2)) (((hc' 2).pow 2).add ((hc' 3).pow 2))
    exact h1.preimage continuous_subtype_val
  refine Manifold3.isEssentialSurface_range_annulus
    (tube 2 3 h (-(2 * 3))).isTopologicalManifold_exterior hc hcl ρ (n := 6) (by norm_num) g
    (fun z u => ?_) 1 (fun β hβ => ?_)
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact hρ _ t u (hval t u)
  · refine not_homotopic_of_forall_mem_boundaryTorus h _ β (fun s => ?_) (fun s => ?_)
    · have := hval 0 s
      rw [Circle.exp_zero] at this
      exact this
    · have h2 := hβ (mem_range_self s)
      rw [(tube 2 3 h (-(2 * 3))).boundary_exterior_knot] at h2
      exact h2

/-- The cabling annulus of the trefoil is an essential surface of boundary slope `6/1` with
respect to the zero-framed tube, and of no other slope. -/
theorem isSlopeSurface_cliffordAnnulus_two_three_iff (h : Int.gcd 2 3 = 1) (a b : ℤ) :
    (tube 2 3 h (-(2 * 3))).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) a b ↔ (a = 6 ∧ b = 1) ∨ (a = -6 ∧ b = -1) := by
  rw [isSlopeSurface_cablingAnnulus_iff 2 3 h a b]
  simp only [isEssentialSurface_cliffordAnnulus_two_three h, true_and]
  norm_num

/-- **`6` is a boundary slope of the trefoil.**  The cabling annulus of the trefoil `T(2, 3)` is
an essential surface in its exterior whose boundary circles have slope `6`. -/
theorem isBoundarySlope_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    IsBoundarySlope (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 6 1 := by
  have h6 := isBoundarySlope_torusKnot_of_isEssentialSurface 2 3 h
    (isEssentialSurface_cliffordAnnulus_two_three h)
  norm_num at h6
  exact h6

end Knot.TorusKnotTube
