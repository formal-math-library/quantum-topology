/-
The round circle and the trefoil curve are different knots of 3-space.
-/
import Canon.Models.Trefoil.S3.Join
import Canon.Models.Trefoil.R3.Join

/-!
# The trefoil is knotted in 3-space

An isotopy in `ℝ³` from the trefoil curve to the round circle would give, by isotopy extension
and stereographic projection, a homeomorphism of the 3-sphere that carries one image to the
other; the complements of the two images are not homeomorphic.

## Main results

* `TrefoilR3.not_rawIsotopic_trefoil_circle`: the two parametrised curves are not isotopic.
-/

namespace TrefoilR3

/-- No smooth family of knots joins the trefoil curve to the round circle. -/
theorem not_rawIsotopic_trefoil_circle : ¬ RawIsotopic trefoilR3 circleR3 := fun hiso =>
  Join.not_rawIsotopic_of_sphere
    (fun hsphere => TrefoilComplement.Join.not_exists_homeomorph hsphere) hiso

end TrefoilR3
