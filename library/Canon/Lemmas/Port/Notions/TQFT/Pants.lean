import Canon.Lemmas.Port.Manifold.Pants.Orientation
import Canon.Lemmas.Port.Notions.TQFT.Bordism
import Canon.Lemmas.Port.Notions.TQFT.Circle

/-!
# The two pairs of pants as bordisms

The band `e⁻¹ ≤ ‖z² - 1‖ ≤ e` of the plane is bounded by two ovals, around `1` and around `-1`,
and by an outer curve. Entered along the ovals and left along the outer curve it is the pair of
pants from two circles to one; read backwards, the pair of pants from one circle to two.

## Main definitions

* `Port.TQFT.pantsMul`: the pair of pants from two circles to one;
* `Port.TQFT.pantsComul`: the pair of pants from one circle to two.
-/

open scoped Manifold ContDiff Topology
open Set Topology

noncomputable section

namespace Port.TQFT

open Port.Manifold

/-- The pair of pants from two circles to one: the band `e⁻¹ ≤ ‖z² - 1‖ ≤ e` in the plane, entered
along the ovals around `1` and `-1` and left along the outer curve.

-/
def pantsMul : Bordism (circle.disjointUnion circle) circle where
  carrier := PantsDomain.domain.Surface
  orientation := -PantsDomain.domain.orientation
  inCollar := PantsDomain.ovalCollar
  outCollar := PantsDomain.outerBandCollar
  isOpenEmbedding_inCollar := PantsDomain.isOpenEmbedding_ovalCollar
  isOpenEmbedding_outCollar := PantsDomain.isOpenEmbedding_outerBandCollar
  isLocalDiffeomorph_inCollar := PantsDomain.isLocalDiffeomorph_ovalCollar
  isLocalDiffeomorph_outCollar := PantsDomain.isLocalDiffeomorph_outerBandCollar
  isOrientationPreserving_inCollar := PantsDomain.isOrientationReversing_ovalCollar
  isOrientationReversing_outCollar := by
    rw [IsOrientationReversing, neg_neg]
    exact PantsDomain.isOrientationPreserving_outerBandCollar
  disjoint_collars := PantsDomain.disjoint_collarRanges
  boundary_eq := PantsDomain.boundary_surface

/-- The pair of pants from one circle to two: the band `e⁻¹ ≤ ‖z² - 1‖ ≤ e` in the plane, entered
along the outer curve and left along the ovals around `1` and `-1`.

-/
def pantsComul : Bordism circle (circle.disjointUnion circle) where
  carrier := PantsDomain.domain.Surface
  orientation := PantsDomain.domain.orientation
  inCollar := PantsDomain.outerBandCollar
  outCollar := PantsDomain.ovalCollar
  isOpenEmbedding_inCollar := PantsDomain.isOpenEmbedding_outerBandCollar
  isOpenEmbedding_outCollar := PantsDomain.isOpenEmbedding_ovalCollar
  isLocalDiffeomorph_inCollar := PantsDomain.isLocalDiffeomorph_outerBandCollar
  isLocalDiffeomorph_outCollar := PantsDomain.isLocalDiffeomorph_ovalCollar
  isOrientationPreserving_inCollar := PantsDomain.isOrientationPreserving_outerBandCollar
  isOrientationReversing_outCollar := PantsDomain.isOrientationReversing_ovalCollar
  disjoint_collars := PantsDomain.disjoint_collarRanges.symm
  boundary_eq := PantsDomain.boundary_surface.trans (union_comm _ _)

end Port.TQFT
