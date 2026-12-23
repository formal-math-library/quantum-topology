import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover
import Canon.MainEquivalence.OrbitLoop

/-!
# Crystals killed by the Whittaker character at a point

Let a bundle on a curve, over a smooth base, have a section on the disc at a rational point `x`.
Loops change it into other bundles.  The integral of a half-twisted crystal over the bundles that
the loops of the orbit `J · 1` make of it, against the exponential of the character of `J`, is a
complex of modules over the operators of the base.  A crystal is killed at `x` when all these
integrals are zero.

## Main definitions

* `SatakeTheory.MainEquivalence.RegluedRoot`: the points over a bundle changed by a loop.
* `SatakeTheory.MainEquivalence.RegluedRoot.coefficient`: the coefficients of crystals there.
* `SatakeTheory.MainEquivalence.killedAt`: the crystals killed at a point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (L : StackLine (bunStack X (hopfGroup k H)))

section Reglued

variable {C : DiscCover X} (P : OffPoint (hopfGroup k H) C) {A : CommAlgCat.{u} k}
  (f : P.algebra ⟶ A) (g : C.meet.obj (.op A) ⟶ hopfGroup k H)

/-- A point of the gerbe of square roots over the bundle that a loop `g` makes of a bundle with a
section on the disc. -/
structure RegluedRoot where
  /-- The point. -/
  point : (squareRootGerbe L).obj
  /-- The bundle. -/
  glueing : Glueing ((P.push f).move g)
  /-- The bundle of the point is this one. -/
  hom : glueing.toBun ⟶ (squareRootGerbeProj L).obj point
  isIso : IsIso hom.map

variable {L P f g} [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k P.algebra]

/-- **The coefficient of half-twisted crystals** at a changed bundle, for a function `ψ`. -/
def RegluedRoot.coefficient (c : RegluedRoot L P f g)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] (ψ : A) :
    StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k P.algebra)) :=
  ofHalfTwisted L ⋙ Joint.coefficient c.point (f ≫ c.hom.map).hom (c.hom.map.hom ψ)

end Reglued

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t) {ι : Type u} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  (D : CellDatum k H ι Λ Λ') (b : D.P.Base) (m : ι → ℤ)

/-- The polynomials over an algebra in the coordinates of an orbit. -/
abbrev toOrbit (ν : Λ') (R : CommAlgCat.{u} k) :
    R ⟶ CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) R) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R _)

/-- **The crystals killed at a point** of the curve: the coefficients vanish at all bundles with a
section on the disc, changed by the universal loop of the orbit of `1`.  The function `m` gives the
orders of the poles. -/
def killedAt : ObjectProperty (StableHomotopy (isStableCategory_halfTwisted L)) := fun T =>
  ∀ (P : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k P.algebra)
    (c : RegluedRoot L P (toOrbit D b m 0 P.algebra)
      (loopSection k H _ (D.orbitLoop b m 0 P.algebra)))
    (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)),
    IsZero ((c.coefficient (D.orbitCharacter b m 0 P.algebra)).obj T)

end SatakeTheory.MainEquivalence

end
