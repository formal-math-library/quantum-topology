/-
An oriented coordinate cube of the 3-sphere.
-/
import Canon.Lemmas.Skein.RibbonSkein.Space
import Canon.Lemmas.RibbonGraph.SpaceChart

/-!
# An oriented coordinate cube of the 3-sphere

The inverse stereographic projection, read on `ℝ × ℝ × ℝ`, is smooth, injective and carries the
standard orientation of space to the standard orientation of the 3-sphere.  So it parametrises
an oriented coordinate cube of the 3-sphere, in which closed diagrams draw ribbon graphs and
instances of the skein relation.

## Main results

* `RibbonSkein.isOrientedCube_stereoInv`: the inverse stereographic projection parametrises an
  oriented coordinate cube of the 3-sphere.
-/

open scoped Manifold ContDiff

namespace RibbonSkein

open RibbonGraphB

/-- The inverse stereographic projection, read on `ℝ × ℝ × ℝ`, parametrises an oriented
coordinate cube of the 3-sphere with its standard orientation. -/
theorem isOrientedCube_stereoInv :
    IsOrientedCube (Manifold.sphereOrientation 3)
      (fun p : ℝ × ℝ × ℝ => Knot.stereoInv (Skein.ofCoords3 p)) :=
  ⟨contMDiff_stereoInv_ofCoords3, preserves_stereoInv_ofCoords3,
    injective_stereoInv_ofCoords3.injOn⟩

end RibbonSkein
