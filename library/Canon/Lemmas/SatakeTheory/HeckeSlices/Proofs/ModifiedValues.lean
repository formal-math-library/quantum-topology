import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointImages
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames

/-!
# Covectors of the parameters and modifications of constant class

A covector at the source of a modification of a bundle has values on the deformations of the
parameters, at the modifications whose class is constant.

## Main definitions

* `SatakeTheory.HeckeSlices.HasModifiedValues`: a covector of the parameters has these values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms (schemePoints)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  (σ : DiscFrame hV hs hx P)

/-- A covector of the parameters has the **values of a covector at the source of a modification**,
on the modifications of constant class. -/
def HasModifiedValues {y : (schemePoints (testScheme R)).obj} (ξ : Covector y)
    {M : Modification y.1 (oneTuple x) P}
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)) : Prop :=
  ∀ (g : Transforms.universalPoint R ⟶ y) ⦃d : R ⟶ dual y.1⦄ (hd : d ≫ dualπ y.1 = g.1)
    ⦃M' : Modification (dual y.1) (oneTuple x) P⦄, CommAlgCat.ofHom M'.map = d →
    modificationClass σ M' =
      (torsorGrassmannian (hopfGroup k H)).map (dualι y.1) (modificationClass σ M) →
    ∀ (hp : (dualπ y.1).hom.comp M'.map = M.map)
      (n : MapOver (X ◁ testHom (dualπ y.1)) M.source M'.source),
      M.off.hom ≫ n.hom = (offMap (oneTuple x) P hp).hom ≫ M'.off.hom →
        ξ.toFun g (dualTangent d hd :) = deformationValue η n

end SatakeTheory.HeckeSlices

end
