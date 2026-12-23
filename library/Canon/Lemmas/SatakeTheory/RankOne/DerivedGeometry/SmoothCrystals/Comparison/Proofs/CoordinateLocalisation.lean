import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.SectionsLocalisation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Proofs.Corepresentation
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Crystals in coordinates are the derived modules over the operators

An algebra of finite type that is formally étale over a polynomial ring in finitely many variables
is smooth, so its principal parts are finite projective, and the crystals of complexes of modules
over its differential operators are their localisation at quasi-isomorphisms.

## Main results

* `DerivedGeometry.SmoothCrystals.smooth_of_formallyEtale_mvPolynomial`;
* `DerivedGeometry.SmoothCrystals.PointModels.isLocalizationAt_crystalSections_of_formallyEtale`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory SSet InfinityCat InfinityFoundations

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  (σ : Type u) [Finite σ] [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R]

omit [Finite σ] in
include σ in
/-- An algebra of finite type with étale coordinates is smooth. -/
theorem smooth_of_formallyEtale_mvPolynomial : Algebra.Smooth k R where
  formallySmooth := Algebra.FormallySmooth.comp k (MvPolynomial σ k) R
  finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance

variable [CharZero k]

namespace PointModels

open _root_.DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] functionsModule

include σ in
/-- **The crystals are the localisation of complexes of modules over the operators at
quasi-isomorphisms, for an algebra with étale coordinates.** -/
theorem isLocalizationAt_crystalSections_of_formallyEtale {Q : PointModels k R}
    (hQ : Q.IsResolved) :
    have := smooth_of_formallyEtale_mvPolynomial (k := k) (R := R) σ
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (differentialOperators k R)) (ComplexShape.up ℤ))) (crystalSections hQ) :=
  have := smooth_of_formallyEtale_mvPolynomial (k := k) (R := R) σ
  isLocalizationAt_crystalSections hQ (corepresentsEvaluation (σ := σ) hQ)

end PointModels

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
