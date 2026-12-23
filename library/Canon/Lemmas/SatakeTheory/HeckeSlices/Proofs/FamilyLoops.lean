import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Acyclic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GroupCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows

/-!
# Crystals on lattices along families of loops

A family of loops of a level has lattices in the scheme of lattices of the level.  So it restricts
crystals on the product of this scheme with the parameters of a bundle.  If the loops are the
products of those of two families, and the second one has an affine space of parameters, the
restriction has cohomology along this space.

## Main definitions

* `SatakeTheory.HeckeSlices.mulLoops`, `SatakeTheory.HeckeSlices.groupLoops`: families of products.
* `SatakeTheory.HeckeSlices.loopPull`: the restriction to a family of loops.
* `SatakeTheory.HeckeSlices.loopCohomology`: its cohomology along the second of two families.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor
open SatakeTheory.OpenWindow (isLoopClass_loopTorsorClass)
open SatakeTheory.OneLabel (classWindow)
open SatakeTheory.Transforms
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct PowerSeries

namespace SatakeTheory.HeckeSlices

section Products

variable {k : Type u} [Field k]

/-- The functions on a product of affine schemes. -/
def prodAlgebra (A B : CommAlgCat.{u} k) : CommAlgCat.{u} k := .of k (A ⊗[k] B)

/-- The first projection of a product. -/
def prodFst (A B : CommAlgCat.{u} k) : A ⟶ prodAlgebra A B := CommAlgCat.ofHom includeLeft

/-- The second projection of a product. -/
def prodSnd (A B : CommAlgCat.{u} k) : B ⟶ prodAlgebra A B := CommAlgCat.ofHom includeRight

theorem isPullback_prodAlgebra (A B : CommAlgCat.{u} k) : IsPullback (testHom (prodFst A B)).left
    (testHom (prodSnd A B)).left (testScheme A).hom (testScheme B).hom :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k A B)

variable (k) in
/-- The functions on an affine space. -/
abbrev coordinates (m : ℕ) : CommAlgCat.{u} k := .of k (MvPolynomial (Fin m) k)

section Cohomology

variable [CharZero k] (A : CommAlgCat.{u} k) (m : ℕ)

theorem isLeftAdjoint_pull_prodFst :
    (Crystals.pull (schemeMap (testHom (prodFst A (coordinates k m))))).IsLeftAdjoint :=
  IsProduct.isLeftAdjoint_pull
    (isProduct_schemeMap (isPullback_prodAlgebra A (coordinates k m)).flip)

/-- The cohomology along an affine space. -/
def spaceCohomology : Transforms.Crystals (schemePoints (testScheme
    (prodAlgebra A (coordinates k m)))) ⥤ Transforms.Crystals (schemePoints (testScheme A)) :=
  have := isLeftAdjoint_pull_prodFst A m
  (Crystals.pull (schemeMap (testHom (prodFst A (coordinates k m))))).rightAdjoint

/-- It is right adjoint to the inverse image. -/
def spaceCohomologyAdjunction :
    Crystals.pull (schemeMap (testHom (prodFst A (coordinates k m)))) ⊣ spaceCohomology A m :=
  have := isLeftAdjoint_pull_prodFst A m
  Adjunction.ofIsLeftAdjoint _

instance : (spaceCohomology A m).Additive :=
  (spaceCohomologyAdjunction A m).right_adjoint_additive

instance : (spaceCohomology A m).Linear k :=
  (spaceCohomologyAdjunction A m).linear_rightAdjoint

end Cohomology

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {M N : ℕ}
  {A B : CommAlgCat.{u} k}

/-- A family of loops over a larger algebra. -/
abbrev mapLoop (f : A ⟶ B) (g : LoopGroup k H A) : LoopGroup k H B :=
  pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) g

/-- **The products of the loops of two families.** -/
abbrev mulLoops (g : LoopGroup k H A) (v : LoopGroup k H B) : LoopGroup k H (prodAlgebra A B) :=
  mapLoop (prodFst A B) g * mapLoop (prodSnd A B) v

theorem hasLevel_mulLoops {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ M g)
    {v : LoopGroup k H B} (hv : OneLabel.HasLevel ρ N v) :
    OneLabel.HasLevel ρ (N + M) (mulLoops g v) :=
  (hg.map _).mul (hv.map _)

/-- A point of the group as an arc. -/
abbrev constantArc (p : Points k H A) : ArcGroup k H A :=
  pointsMap k H (IsScalarTower.toAlgHom k A A⟦X⟧) p

variable (A H) in
/-- The projection of a product with the group. -/
def groupFst : A ⟶ withGroup A H := CommAlgCat.ofHom includeLeft

/-- **The products of the loops of a family with the points of the group.** -/
abbrev groupLoops (g : LoopGroup k H A) : LoopGroup k H (withGroup A H) :=
  mapLoop (groupFst H A) g *
    ArcGroup.toLoopGroup k H _ (constantArc (Points.ofAlgHom k H includeRight))

theorem hasLevel_groupLoops {g : LoopGroup k H A} (hg : OneLabel.HasLevel ρ M g) :
    OneLabel.HasLevel ρ M (groupLoops g) :=
  (hg.map _).mul_toLoopGroup _

end Products

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {ρ : MatrixRealisation k H} {M N m : ℕ}

section Restriction

variable [CharZero k] {b : BunPoint X (hopfGroup k H)} {Q : CommAlgCat.{u} k} (f : b.algebra ⟶ Q)
  {g : LoopGroup k H Q}

/-- **The restriction of crystals on lattices** to a family of loops. -/
abbrev loopPull (h : OneLabel.HasLevel ρ N g) :
    Transforms.Crystals (schemePoints (sliceAmbient b ρ N)) ⥤
      Transforms.Crystals (schemePoints (testScheme Q)) :=
  Crystals.pull (schemeMap (prod.lift (testHom f)
    (classWindow (isLoopClass_loopTorsorClass.2 h))))

/-- **The cohomology of crystals on lattices** along the second of two families of loops. -/
abbrev loopCohomology (hg : OneLabel.HasLevel ρ M g) {v : LoopGroup k H (coordinates k m)}
    (hv : OneLabel.HasLevel ρ N v) :
    Transforms.Crystals (schemePoints (sliceAmbient b ρ (N + M))) ⥤
      Transforms.Crystals (schemePoints (testScheme Q)) :=
  loopPull (f ≫ prodFst Q (coordinates k m)) (hasLevel_mulLoops hg hv) ⋙ spaceCohomology Q m

end Restriction

/-- The parameters of a point with a frame. -/
abbrev FramedPoint.parameters [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
    {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
    {B : DerivedGeometry.ClassicalPrestack k}
    {π : B.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory}
    (c : FramedPoint hV hs π) : CommAlgCat.{u} k :=
  BunPoint.algebra (π.obj c.point)

end SatakeTheory.HeckeSlices

end
