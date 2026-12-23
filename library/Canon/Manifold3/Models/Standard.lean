/-
The standard 3-manifolds as smooth manifolds over the half-space.
-/
import Canon.Manifold3.Models.SolidTorus
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Surface.Torus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The standard 3-manifolds over the half-space

The 3-manifolds of this library are charted over the half-space `EuclideanHalfSpace 3`.  This
file puts the standard examples in that form, each with the identity map from its usual
description as a diffeomorphism, and orients them.  They serve as concrete examples in tests.
The torus `S¹ × S¹` over the half-plane, a closed surface, is `Manifold.TorusOverHalfSpace` of
`Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace`.

* `Manifold3.SolidTorus.orientation`: the standard orientation of the solid torus `S¹ × D²`
  of `Canon.Manifold3.Models.SolidTorus`, a compact 3-manifold with boundary.
* `Manifold3.ThreeTorus`: the 3-torus `S¹ × S¹ × S¹`, a closed 3-manifold.
* `Manifold3.CircleSphere`: the product `S¹ × S²`, a closed 3-manifold.
* `Manifold3.ThreeSphere`: the 3-sphere, a simply connected closed 3-manifold.
* `Manifold3.EuclideanThreeSpace`: `ℝ³`, a 3-manifold without boundary which is not compact.

Each closed example comes with `ofProd` (or `ofSphere`, `ofEuclidean`), with `orientation` and
the statement that the identity map preserves orientation, and with the facts that it is
orientable, without boundary, compact and connected.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold3

/-! ### The solid torus and the closed ball -/

namespace SolidTorus

/-- The standard orientation of the solid torus `S¹ × D²`: the product of the counterclockwise
orientation of the circle and the standard orientation of the disc, circle factor first, on the
solid torus charted over the half-space. -/
def orientation : Orientation (𝓡∂ 3) SolidTorus :=
  EuclideanProdOverHalfSpace.orientation solidTorusCoord solidTorusCoord_inr_zero
    (Surface.circleOrientation.prod (ClosedBall.orientation 2))

/-- The identification of `Circle × ClosedBall 2` with the solid torus carries the product
orientation to the standard orientation of the solid torus. -/
theorem preserves_ofProd :
    (Surface.circleOrientation.prod (ClosedBall.orientation 2)).Preserves orientation ofProd :=
  ModelChange.preserves_equiv _ _ _

/-- The standard orientation of the solid torus is the only one to which the identification
with `Circle × ClosedBall 2` carries the product orientation. -/
theorem eq_orientation_of_preserves_ofProd {o : Orientation (𝓡∂ 3) SolidTorus}
    (h : (Surface.circleOrientation.prod (ClosedBall.orientation 2)).Preserves o ofProd) :
    o = orientation :=
  (Orientation.existsUnique_preserves_diffeomorph (by simp) _ ofProd).unique h preserves_ofProd

/-- The solid torus, a compact 3-manifold with boundary charted over the half-space, is
orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) SolidTorus :=
  ⟨orientation⟩

end SolidTorus

/-- The closed unit ball of `ℝ³`, a compact 3-manifold with boundary charted over the
half-space, is orientable. -/
theorem isOrientable_closedBall : IsOrientableB (𝓡∂ 3) (ClosedBall 3) :=
  ClosedBall.isOrientable

/-! ### The 3-torus -/

/-- The 3-torus `S¹ × S¹ × S¹`: the product of the circle and the torus, charted over the
half-space of dimension three. -/
abbrev ThreeTorus : Type :=
  EuclideanProdOverHalfSpace solidTorusCoord solidTorusCoord_inr_zero (Circle × TorusOverHalfSpace)

namespace ThreeTorus

/-- The identity map from the product `S¹ × S¹ × S¹` with its product smooth structure onto the
3-torus, as a diffeomorphism. -/
def ofProd : (Circle × Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod ((𝓡 1).prod (𝓡 1)), 𝓡∂ 3⟯ ThreeTorus :=
  (prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞) TorusOverHalfSpace.ofProd).trans
    (EuclideanProdOverHalfSpace.diffeomorph solidTorusCoord solidTorusCoord_inr_zero
      (Circle × TorusOverHalfSpace) ∞)

/-- The point of the 3-torus with the three given coordinates. -/
def mk (a b c : Circle) : ThreeTorus := ofProd (a, b, c)

/-- The homeomorphism of the 3-torus with the product `(S¹ × S¹) × S¹`. -/
def toProd : ThreeTorus ≃ₜ (Circle × Circle) × Circle :=
  ofProd.toHomeomorph.symm.trans (Homeomorph.prodAssoc Circle Circle Circle).symm

/-- The point `mk a b c` has coordinates `((a, b), c)`. -/
theorem toProd_mk (a b c : Circle) : toProd (mk a b c) = ((a, b), c) := rfl

/-- The point with coordinates `((a, b), c)` is `mk a b c`. -/
theorem toProd_symm_apply (p : (Circle × Circle) × Circle) :
    toProd.symm p = mk p.1.1 p.1.2 p.2 := rfl

/-- The standard orientation of the 3-torus: the product of the counterclockwise orientations of
the three circles, in this order. -/
def orientation : Orientation (𝓡∂ 3) ThreeTorus :=
  EuclideanProdOverHalfSpace.orientation solidTorusCoord solidTorusCoord_inr_zero
    (Surface.circleOrientation.prod TorusOverHalfSpace.orientation)

/-- The identification of `S¹ × S¹ × S¹` with the 3-torus carries the product orientation to the
standard orientation of the 3-torus. -/
theorem preserves_ofProd :
    (Surface.circleOrientation.prod Surface.torusOrientation).Preserves orientation ofProd := by
  have h1 : (Surface.circleOrientation.prod Surface.torusOrientation).Preserves
      (Surface.circleOrientation.prod TorusOverHalfSpace.orientation)
      (prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞) TorusOverHalfSpace.ofProd) :=
    Orientation.Preserves.prodMap (Orientation.preserves_diffeomorph_refl _)
      TorusOverHalfSpace.preserves_ofProd
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
      (TorusOverHalfSpace.ofProd.mdifferentiable (by simp))
  have h2 : (Surface.circleOrientation.prod TorusOverHalfSpace.orientation).Preserves orientation
      (EuclideanProdOverHalfSpace.diffeomorph solidTorusCoord solidTorusCoord_inr_zero
        (Circle × TorusOverHalfSpace) ∞) :=
    ModelChange.preserves_equiv _ _ _
  exact Orientation.Preserves.diffeomorph_trans h1 h2

/-- The 3-torus is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) ThreeTorus :=
  ⟨orientation⟩

/-- The 3-torus is a smooth manifold over the half-space of dimension three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ ThreeTorus := inferInstance

/-- The 3-torus has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) ThreeTorus := inferInstance

/-- The boundary of the 3-torus is empty. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary ThreeTorus = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The 3-torus is compact. -/
theorem compactSpace : CompactSpace ThreeTorus := inferInstance

/-- The 3-torus is connected. -/
theorem connectedSpace : ConnectedSpace ThreeTorus := inferInstance

/-- The 3-torus is Hausdorff. -/
theorem t2Space : T2Space ThreeTorus := inferInstance

/-- The 3-torus is second countable. -/
theorem secondCountableTopology : SecondCountableTopology ThreeTorus := inferInstance

end ThreeTorus

/-! ### The product of the circle and the 2-sphere -/

/-- The product `S¹ × S²` of the circle and the 2-sphere, charted over the half-space of
dimension three. -/
abbrev CircleSphere : Type :=
  EuclideanProdOverHalfSpace solidTorusCoord solidTorusCoord_inr_zero
    (Circle × OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

namespace CircleSphere

/-- The identity map from the product `S¹ × S²` with its product smooth structure onto the same
product charted over the half-space, as a diffeomorphism. -/
def ofProd : (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2),
    𝓡∂ 3⟯ CircleSphere :=
  (prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞)
    (OverHalfSpace.diffeomorph 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)).trans
    (EuclideanProdOverHalfSpace.diffeomorph solidTorusCoord solidTorusCoord_inr_zero
      (Circle × OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∞)

/-- The point of `S¹ × S²` with the two given coordinates. -/
def mk (w : Circle) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : CircleSphere :=
  ofProd (w, x)

/-- The homeomorphism of `S¹ × S²` charted over the half-space with the plain product. -/
def toProd : CircleSphere ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ofProd.toHomeomorph.symm

/-- The point `mk w x` has coordinates `(w, x)`. -/
theorem toProd_mk (w : Circle) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    toProd (mk w x) = (w, x) := rfl

/-- The standard orientation of `S¹ × S²`: the product of the counterclockwise orientation of
the circle and the standard orientation of the sphere, circle factor first. -/
def orientation : Orientation (𝓡∂ 3) CircleSphere :=
  EuclideanProdOverHalfSpace.orientation solidTorusCoord solidTorusCoord_inr_zero
    (Surface.circleOrientation.prod (OverHalfSpace.orientation 2 (sphereOrientation 2)))

/-- The identification of the product `S¹ × S²` with the same product charted over the
half-space carries the product orientation to the standard orientation. -/
theorem preserves_ofProd :
    (Surface.circleOrientation.prod (sphereOrientation 2)).Preserves orientation ofProd := by
  have h1 : (sphereOrientation 2).Preserves (OverHalfSpace.orientation 2 (sphereOrientation 2))
      (OverHalfSpace.diffeomorph 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) :=
    ModelChange.preserves_equiv _ _ _
  have h2 : (Surface.circleOrientation.prod (sphereOrientation 2)).Preserves
      (Surface.circleOrientation.prod (OverHalfSpace.orientation 2 (sphereOrientation 2)))
      (prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞)
        (OverHalfSpace.diffeomorph 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)) :=
    Orientation.Preserves.prodMap (Orientation.preserves_diffeomorph_refl _) h1
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp))
      ((OverHalfSpace.diffeomorph 2 _ ∞).mdifferentiable (by simp))
  have h3 : (Surface.circleOrientation.prod
      (OverHalfSpace.orientation 2 (sphereOrientation 2))).Preserves orientation
      (EuclideanProdOverHalfSpace.diffeomorph solidTorusCoord solidTorusCoord_inr_zero
        (Circle × OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∞) :=
    ModelChange.preserves_equiv _ _ _
  exact Orientation.Preserves.diffeomorph_trans h2 h3

/-- `S¹ × S²` is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) CircleSphere :=
  ⟨orientation⟩

/-- `S¹ × S²` is a smooth manifold over the half-space of dimension three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ CircleSphere := inferInstance

/-- `S¹ × S²` has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) CircleSphere := inferInstance

/-- The boundary of `S¹ × S²` is empty. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary CircleSphere = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- `S¹ × S²` is compact. -/
theorem compactSpace : CompactSpace CircleSphere := inferInstance

/-- `S¹ × S²` is Hausdorff. -/
theorem t2Space : T2Space CircleSphere := inferInstance

/-- `S¹ × S²` is second countable. -/
theorem secondCountableTopology : SecondCountableTopology CircleSphere := inferInstance

/-- The 2-sphere is connected. -/
theorem connectedSpace_sphere :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp) 0 zero_le_one)

/-- `S¹ × S²` is connected. -/
theorem connectedSpace : ConnectedSpace CircleSphere :=
  have := connectedSpace_sphere
  toProd.symm.surjective.connectedSpace toProd.symm.continuous

end CircleSphere

/-! ### The 3-sphere -/

/-- The 3-sphere, the unit sphere of `ℝ⁴`, charted over the half-space of dimension three. -/
abbrev ThreeSphere : Type :=
  OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

namespace ThreeSphere

/-- The identity map from the unit sphere of `ℝ⁴` onto the same sphere charted over the
half-space, as a diffeomorphism. -/
def ofSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ ThreeSphere :=
  OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞

/-- The standard orientation of the 3-sphere charted over the half-space. -/
def orientation : Orientation (𝓡∂ 3) ThreeSphere :=
  OverHalfSpace.orientation 3 (sphereOrientation 3)

/-- The identity map from the unit sphere of `ℝ⁴` carries its standard orientation to the
standard orientation of the 3-sphere charted over the half-space. -/
theorem preserves_ofSphere : (sphereOrientation 3).Preserves orientation ofSphere :=
  ModelChange.preserves_equiv _ _ _

/-- The 3-sphere is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) ThreeSphere :=
  ⟨orientation⟩

/-- The 3-sphere is a smooth manifold over the half-space of dimension three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ ThreeSphere := inferInstance

/-- The 3-sphere has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) ThreeSphere := inferInstance

/-- The boundary of the 3-sphere is empty. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary ThreeSphere = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The 3-sphere is compact. -/
theorem compactSpace : CompactSpace ThreeSphere := inferInstance

/-- The 3-sphere is Hausdorff. -/
theorem t2Space : T2Space ThreeSphere := inferInstance

/-- The 3-sphere is second countable. -/
theorem secondCountableTopology : SecondCountableTopology ThreeSphere := inferInstance

/-- The 3-sphere is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace ThreeSphere :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  inferInstance

/-- The 3-sphere is connected. -/
theorem connectedSpace : ConnectedSpace ThreeSphere :=
  have := simplyConnectedSpace
  inferInstance

end ThreeSphere

/-! ### Euclidean 3-space -/

/-- Euclidean 3-space `ℝ³`, charted over the half-space of dimension three: a noncompact
3-manifold without boundary. -/
abbrev EuclideanThreeSpace : Type :=
  OverHalfSpace 3 (EuclideanSpace ℝ (Fin 3))

namespace EuclideanThreeSpace

/-- The identity map from `ℝ³` onto the same space charted over the half-space, as a
diffeomorphism. -/
def ofEuclidean : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ EuclideanThreeSpace :=
  OverHalfSpace.diffeomorph 3 (EuclideanSpace ℝ (Fin 3)) ∞

/-- The standard orientation of `ℝ³` charted over the half-space. -/
def orientation : Orientation (𝓡∂ 3) EuclideanThreeSpace :=
  OverHalfSpace.orientation 3 (Orientation.euclidean 3)

/-- The identity map from `ℝ³` carries the standard orientation to the standard orientation. -/
theorem preserves_ofEuclidean : (Orientation.euclidean 3).Preserves orientation ofEuclidean :=
  ModelChange.preserves_equiv _ _ _

/-- `ℝ³` is orientable. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) EuclideanThreeSpace :=
  ⟨orientation⟩

/-- `ℝ³` is a smooth manifold over the half-space of dimension three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ EuclideanThreeSpace := inferInstance

/-- `ℝ³` has no boundary. -/
theorem boundarylessManifold : BoundarylessManifold (𝓡∂ 3) EuclideanThreeSpace := inferInstance

/-- `ℝ³` is not compact. -/
theorem not_compactSpace : ¬ CompactSpace EuclideanThreeSpace := by
  intro h
  have : CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
    ofEuclidean.toHomeomorph.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

/-- `ℝ³` is connected. -/
theorem connectedSpace : ConnectedSpace EuclideanThreeSpace := inferInstance

/-- `ℝ³` is Hausdorff. -/
theorem t2Space : T2Space EuclideanThreeSpace := inferInstance

/-- `ℝ³` is second countable. -/
theorem secondCountableTopology : SecondCountableTopology EuclideanThreeSpace := inferInstance

end EuclideanThreeSpace

end Manifold3
