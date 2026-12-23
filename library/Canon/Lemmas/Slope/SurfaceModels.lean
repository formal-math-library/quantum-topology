/-
The spanning disc of the unknot is a disc, the cabling annulus of the trefoil is an annulus.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Surface.BoundaryComponents
import Canon.Lemmas.Knot.TrefoilCliffordCollar
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.UnknotExterior
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.Surface.BoundaryHomeomorph
import Canon.Lemmas.Surface.BoundaryModels
import Canon.Lemmas.Surface.IdealTriangulationContractible
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.FinitePieces

/-!
# Two surfaces in knot exteriors, as abstract surfaces

The spanning disc of the unknot, in the exterior of the standard
tube of the great circle, is homeomorphic to the closed unit disc: its Euler characteristic is
`1` and it has one boundary circle.  The cabling annulus of the trefoil, the part of the Clifford
torus in the exterior of the zero-framed tube of `T(2, 3)`, is homeomorphic to the annulus
`S¹ × [0, 1]`.

## Main results

* `Surface.eulerCharacteristic_closedBall_complex`,
  `Surface.numBoundaryComponents_closedBall_complex`: the closed unit disc.
* `Knot.SphereTube.nonempty_homeomorph_spanningDisc`,
  `Knot.SphereTube.eulerCharacteristic_spanningDisc`,
  `Knot.SphereTube.numBoundaryComponents_spanningDisc`: the spanning disc of the unknot.
* `Knot.TorusKnotTube.nonempty_homeomorph_cliffordAnnulus`: the cabling annulus of the trefoil.
-/

open scoped Manifold
open Set Metric

namespace Surface

/-- The closed unit disc has Euler characteristic `1`. -/
theorem eulerCharacteristic_closedBall_complex :
    AlgebraicTopology.eulerCharacteristic (closedBall (0 : ℂ) 1) = 1 :=
  have := Circle.contractibleSpace_closedBall
  IdealTriangulation.eulerCharacteristic_of_contractibleSpace _

/-- The closed unit disc has one boundary circle. -/
theorem numBoundaryComponents_closedBall_complex :
    numBoundaryComponents (closedBall (0 : ℂ) 1) = 1 := by
  have h1 : ConnectedSpace ↥(TopManifold.boundary 2 (closedBall (0 : ℂ) 1)) :=
    Subtype.connectedSpace TopManifold.isConnected_boundary_complexClosedBall
  exact Nat.card_unique

end Surface

namespace Knot.SphereTube

/-- The spanning disc of the unknot is homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_spanningDisc :
    Nonempty (↥spanningDisc ≃ₜ closedBall (0 : ℂ) 1) :=
  ⟨((exteriorHomeomorph.image spanningDisc).trans
    (Homeomorph.setCongr exteriorHomeomorph_image_spanningDisc)).trans
    (((Manifold3.UnknotExterior.homeomorph.image Manifold3.UnknotExterior.spanningDisc).trans
      (Homeomorph.setCongr Manifold3.UnknotExterior.homeomorph_image_spanningDisc)).trans
      Manifold3.SolidTorus.spanningDiscHomeomorph)⟩

/-- The spanning disc of the unknot has Euler characteristic `1`. -/
theorem eulerCharacteristic_spanningDisc :
    AlgebraicTopology.eulerCharacteristic ↥spanningDisc = 1 := by
  obtain ⟨e⟩ := nonempty_homeomorph_spanningDisc
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv]
  exact Surface.eulerCharacteristic_closedBall_complex

/-- The spanning disc of the unknot has one boundary circle. -/
theorem numBoundaryComponents_spanningDisc :
    Surface.numBoundaryComponents ↥spanningDisc = 1 := by
  obtain ⟨e⟩ := nonempty_homeomorph_spanningDisc
  rw [Surface.numBoundaryComponents_eq_of_homeomorph e]
  exact Surface.numBoundaryComponents_closedBall_complex

end Knot.SphereTube

namespace Knot.TorusKnotTube

/-- The cabling annulus of the trefoil, the part of the Clifford torus in the exterior of the
zero-framed tube of `T(2, 3)`, is homeomorphic to the annulus `S¹ × [0, 1]`. -/
theorem nonempty_homeomorph_cliffordAnnulus (h : Int.gcd 2 3 = 1) :
    Nonempty (Circle × unitInterval ≃ₜ
      ↥(Subtype.val ⁻¹' cliffordTorus : Set ↥(tube 2 3 h (-(2 * 3))).exterior)) := by
  obtain ⟨c, hc, -, hrange⟩ := exists_cliffordCollar h
  have hj : Topology.IsEmbedding fun y : Circle × unitInterval => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  exact ⟨hj.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

end Knot.TorusKnotTube
