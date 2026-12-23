/-
The torus charted over the half-plane.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The torus over the half-plane

The surfaces with boundary of this library are charted over the half-plane
`EuclideanHalfSpace 2`.  This file puts the torus `S¹ × S¹` in that form, with the identity map
from the product of two circles as a diffeomorphism, and orients it.

* `Manifold.TorusOverHalfSpace`: the torus `S¹ × S¹` over the half-plane, a closed surface.
* `Manifold.TorusOverHalfSpace.ofProd`: the identity map from `S¹ × S¹`, a diffeomorphism.
* `Manifold.TorusOverHalfSpace.orientation`, `Manifold.TorusOverHalfSpace.preserves_ofProd`: the
  standard orientation, which the identity map from `S¹ × S¹` preserves.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

/-- The bijection of coordinates `(t; s) ↦ (s, t)` used to chart the torus `S¹ × S¹` over the
half-plane. -/
def torusCoord : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  (Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv

/-- The coordinate `0` of the second factor is the coordinate `0` of the torus. -/
theorem torusCoord_inr_zero : torusCoord (Sum.inr 0) = 0 := rfl

/-- The torus `S¹ × S¹`, charted over the half-plane: a closed surface. -/
abbrev TorusOverHalfSpace : Type :=
  EuclideanProdOverHalfSpace torusCoord torusCoord_inr_zero (Circle × OverHalfSpace 1 Circle)

namespace TorusOverHalfSpace

/-- The identity map from the product `S¹ × S¹` with its product smooth structure onto the torus
charted over the half-plane, as a diffeomorphism. -/
def ofProd : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), 𝓡∂ 2⟯ TorusOverHalfSpace :=
  ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (OverHalfSpace.diffeomorph 1 Circle ∞)).trans
    (EuclideanProdOverHalfSpace.diffeomorph torusCoord torusCoord_inr_zero
      (Circle × OverHalfSpace 1 Circle) ∞)

/-- The point of the torus with the two given coordinates. -/
def mk (a b : Circle) : TorusOverHalfSpace := ofProd (a, b)

/-- The standard orientation of the torus charted over the half-plane: the product of the
counterclockwise orientations of the two circles, first factor first. -/
def orientation : Orientation (𝓡∂ 2) TorusOverHalfSpace :=
  EuclideanProdOverHalfSpace.orientation torusCoord torusCoord_inr_zero
    (Surface.circleOrientation.prod (OverHalfSpace.orientation 1 Surface.circleOrientation))

/-- The identification of `S¹ × S¹` with the torus charted over the half-plane carries the
standard orientation of the product to the standard orientation. -/
theorem preserves_ofProd : Surface.torusOrientation.Preserves orientation ofProd := by
  have h1 : Surface.circleOrientation.Preserves
      (OverHalfSpace.orientation 1 Surface.circleOrientation)
      (OverHalfSpace.diffeomorph 1 Circle ∞) :=
    ModelChange.preserves_equiv _ _ _
  have h2 : (Surface.circleOrientation.prod Surface.circleOrientation).Preserves
      (Surface.circleOrientation.prod (OverHalfSpace.orientation 1 Surface.circleOrientation))
      ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (OverHalfSpace.diffeomorph 1 Circle ∞)) :=
    Orientation.Preserves.prodMap (Orientation.preserves_diffeomorph_refl _) h1
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
      ((OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable (by simp))
  have h3 : (Surface.circleOrientation.prod
      (OverHalfSpace.orientation 1 Surface.circleOrientation)).Preserves orientation
      (EuclideanProdOverHalfSpace.diffeomorph torusCoord torusCoord_inr_zero
        (Circle × OverHalfSpace 1 Circle) ∞) :=
    ModelChange.preserves_equiv _ _ _
  exact Orientation.Preserves.diffeomorph_trans h2 h3

/-- The torus charted over the half-plane is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 2) TorusOverHalfSpace :=
  ⟨orientation⟩

/-- The torus charted over the half-plane is a smooth surface. -/
theorem isManifold : IsManifold (𝓡∂ 2) ∞ TorusOverHalfSpace := inferInstance

/-- The torus charted over the half-plane has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 2) TorusOverHalfSpace := inferInstance

/-- The boundary of the torus charted over the half-plane is empty. -/
theorem boundary_eq_empty : (𝓡∂ 2).boundary TorusOverHalfSpace = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The torus charted over the half-plane is compact. -/
theorem compactSpace : CompactSpace TorusOverHalfSpace := inferInstance

/-- The torus charted over the half-plane is connected. -/
theorem connectedSpace : ConnectedSpace TorusOverHalfSpace := inferInstance

/-- The torus charted over the half-plane is Hausdorff. -/
theorem t2Space : T2Space TorusOverHalfSpace := inferInstance

/-- The torus charted over the half-plane is second countable. -/
theorem secondCountableTopology : SecondCountableTopology TorusOverHalfSpace := inferInstance

end TorusOverHalfSpace

end Manifold
