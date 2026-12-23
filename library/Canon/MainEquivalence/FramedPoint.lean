import Canon.Lemmas.MainEquivalence.Hecke.ModificationClass

/-!
# Modifications of a bundle at several points

A framed point for a bundle on a curve is a moving point of the curve in an affine open with a
coordinate, together with a frame of the bundle on the disc at the point. A modification of the
bundle at several points whose graphs do not meet has a class in the affine Grassmannian at each
framed point.

## Main definitions

* `SatakeTheory.MainEquivalence.FramedPoint`: framed points.
* `SatakeTheory.MainEquivalence.AreApart`: points whose graphs do not meet.
* `SatakeTheory.MainEquivalence.FramedPoint.HasClass`: the class of a modification at a framed point.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- A *framed point* for a bundle: a point of the curve in an affine open with a coordinate, and a
frame of the bundle on the disc at the point. -/
structure FramedPoint {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (P : BunPoint X G) where
  /-- The point. -/
  point : testScheme P.algebra ⟶ X
  /-- The frame. -/
  frame : PointSection P point
  /-- The open. -/
  chart : X.left.Opens
  isAffineOpen : IsAffineOpen chart
  /-- The coordinate. -/
  coord : Γ(X.left, chart)
  isCoordinate : IsCoordinate X.hom coord
  le_preimage : ⊤ ≤ point.left ⁻¹ᵁ chart

/-- The graphs of the points do not meet. -/
def AreApart {R : CommAlgCat.{u} k} {I : Type u} (y : I → (testScheme R ⟶ X)) : Prop :=
  Pairwise fun i j => LiesOffGraphs (fun _ : PUnit.{1} => (y i).left) (𝟙 _) (y j).left

namespace FramedPoint

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {P : BunPoint X (hopfGroup k H)}
  {A : CommAlgCat.{u} k} (F : FramedPoint P)

theorem isDiscIn (φ : P.algebra →ₐ[k] A) : IsDiscIn F.chart (pointDisc (movedPoint F.point φ)) :=
  isDiscIn_pointDisc fun _ _ => F.le_preimage trivial

variable [IsAlgClosed k]

/-- The frame on the punctured disc, over an algebra under that of the bundle. -/
def band (φ : P.algebra →ₐ[k] A) :
    testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint F.point φ)))) ⟶
      P.torsor.tot :=
  functionsTestHom X (puncture (pointDisc (movedPoint F.point φ))) ≫
    functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom φ) rfl) ≫ F.frame.hom

/-- The *class* of a modification at a framed point: the class of the torsor on the disc with the
image of the frame on the punctured disc. -/
def HasClass {I : Type u} [Fintype I] {y : I → (testScheme P.algebra ⟶ X)}
    (M : Modification A y P.torsor) (c : (torsorGrassmannian (hopfGroup k H)).obj A) : Prop :=
  ∃ (t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint F.point M.map)))) ⟶
      (P.torsor.pullback (offToBase y M.map)).tot)
    (a : TrivialisedTorsor (hopfGroup k H)
      (functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map)))))
    (m : MapOver (pointDiscι (movedPoint F.point M.map)) a.torsor M.source),
    t ≫ P.torsor.pullbackFst (offToBase y M.map) = F.band M.map ∧
      a.triv ≫ m.hom = t ≫ M.off.hom ∧
      seriesClass F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) a.toClass = c

end FramedPoint

end SatakeTheory.MainEquivalence

end
