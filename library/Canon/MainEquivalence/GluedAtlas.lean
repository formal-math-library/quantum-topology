import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.MainEquivalence.FramePoint
import Canon.MainEquivalence.SplitCovector

/-!
# Atlases of bundles glued by root elements

Let a torus bundle on a curve have sections on two charts. Functions on the overlap and positive
roots give bundles for the Borel subgroup with this torus bundle, glued by products of root
elements, over an affine space. If the functions span the first cohomology of the lines of the
positive roots, this is an atlas of the bundles with this torus bundle.

Linear forms on the first cohomology of the lines of the simple roots give a function on these
bundles. By Serre duality the forms are differentials, so the torus bundle with the forms is a split
pair. We take the opposite differentials, as these are the covectors that the integrals against the
exponential of the function see.

## Main definitions

* `LanglandsStatement.TorusFrame.IsPair`: the split pairs of a torus bundle with linear forms.
* `LanglandsStatement.TorusFrame.GluedAtlas`: the bundles, with a square root of a line.
* `LanglandsStatement.TorusFrame.GluedAtlas.character`: the function on them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra
  SatakeTheory.MainEquivalence TensorProduct
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F) {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} (l : ι → Module.Dual k w.curve.A)

/-- **The split pairs of a torus bundle with linear forms**: the rational frame is the section on
the first chart, and the linear forms are the opposites of sums of residues off this chart. -/
structure IsPair [CharZero k] [Algebra.FiniteType k H] {b : D.P.Base} (p : RootPair X D b) :
    Prop where
  divisor_eq_zero {y : Place k (FunctionField X)}
    (hy : FunctionField.ofOverlap w.cover (w.curve.coord k) ∈ y.ring) : p.divisor y = 0
  divisor_eq {y : Place k (FunctionField X)}
    (hy : FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring) (m : Λ) :
    p.divisor y m = -ord y (FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd m)))
  eq_finsum (i : b.support) (a : w.curve.A) :
    -l i a = ∑ᶠ (y : Place k (FunctionField X))
      (_ : FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring),
        placeResidue y (FunctionField.ofOverlap w.cover (1 ⊗ₜ a) • p.form i)

variable (D) in
/-- **The bundles glued by the root elements** of multiples of functions on the overlap, over an
affine space, with a square root of a line on the stack of bundles. -/
structure GluedAtlas {n : ℕ} (i : Fin n → ι) (f : Fin n → w.curve.A)
    (L : StackLine (bunStack X P.ambientGroup)) where
  /-- The family of bundles. -/
  point : BunUnipotentPoint P X F
  /-- Its coordinates. -/
  coord : Fin n → point.borel.algebra
  bijective_aeval : Function.Bijective (MvPolynomial.aeval (R := k) coord)
  isGluedBy : w.IsGluedBy point (w.gluing D i f coord)
  /-- The square root. -/
  root : ModuleCat.{u} ((bunStack X P.ambientGroup).p.obj point.groupPoint)
  invertible : Module.Invertible ((bunStack X P.ambientGroup).p.obj point.groupPoint) root
  /-- The pairing of the root with itself. -/
  square : root →ₗ[(bunStack X P.ambientGroup).p.obj point.groupPoint]
    root →ₗ[(bunStack X P.ambientGroup).p.obj point.groupPoint] L.module point.groupPoint
  square_surjective : Function.Surjective (TensorProduct.lift square)

namespace GluedAtlas

variable {w} {n : ℕ} {i : Fin n → ι} {f : Fin n → w.curve.A}
  {L : StackLine (bunStack X P.ambientGroup)} (A : w.GluedAtlas D i f L)

/-- The bundles of the group as a point of the gerbe of square roots. -/
def rootPoint : SquareRootPoint L :=
  ⟨A.point.groupPoint, A.root, A.invertible, A.square, A.square_surjective⟩

/-- **The function on the bundles** that linear forms on the cohomology of the lines give. -/
def character : A.point.borel.algebra :=
  ∑ j, l (i j) (f j) • A.coord j

end GluedAtlas

end LanglandsStatement.TorusFrame

end
