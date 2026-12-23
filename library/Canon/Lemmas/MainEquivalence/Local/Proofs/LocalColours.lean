import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateValues
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitJoins
import Canon.Lemmas.SatakeTheory.Existence.Strata.FamilyMaps
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledRepresentations

/-!
# Sheaves on the spaces of bundles and Hecke colours, with strata

Sheaves on the spaces of bundles near the points of a tuple, and sheaves on the local Hecke spaces,
form triangulated categories over the tuples of colours, and both have strata. A map of families
gives functors between them. Its values over one label are strict if the unit goes to the unit, and
the values at the other irreducible objects have nothing in the lowest degree at the trivial chains.

## Main definitions

* `SatakeTheory.MainEquivalence.localRealisation`, `SatakeTheory.MainEquivalence.spectralRealisation`:
  the objects over the tuples of colours.
* `SatakeTheory.MainEquivalence.hoColours`: the functors of a map of families.
* `SatakeTheory.MainEquivalence.HasStrictValues`: functors of one label with strict values.
-/

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SSet DerivedGeometry LanglandsTheory InfinityCat
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

section Spectral

variable {BG : Prestack k} [InnerFibration (representationFamily.proj X BG)]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The sheaves on the spaces of bundles over the tuples of colours. -/
@[reducible]
def spectralRealisation (hr : IsCoCartesianFibration (representationFamily.proj X BG)) :=
  (hasColourStrata_sheafTransport (labelledRepresentations X BG) hr).realisation

/-- **The functors of a map of families**, on homotopy categories of sheaves over a tuple of
colours. -/
@[reducible] def hoColours {Φ : representationFamily X BG ⟶ localHeckeSheaves k H X}
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) Φ) (Y : FactorisationOperad.{u + 1}) :
    StableHomotopy (isStableCategory_fibreQCat (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG) Y) ⥤
    StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y) :=
  fibreFunctor _ _ hΦ.choose Y

end Spectral

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

/-- The sheaves on the local Hecke spaces over the tuples of colours. -/
@[reducible] def localRealisation :=
  (hasColourStrata_sheafTransport (localLabelledSpace (X := X) hL hH) hq).realisation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  (F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))

/-- **Strict values**: the value at the unit object is the unit on chains, and at the trivial chains
the values at the other simple objects have nothing in the lowest degree. -/
structure HasStrictValues : Prop where
  unit (A) (i : F.toFunctor.obj (𝟙_ C) ≅ ((localRealisation hL hH hq).incl _).obj A)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ A.as.as)
  simple (V : C) [Simple V] (hV : IsEmpty (V ≅ 𝟙_ C)) (A)
    (i : F.toFunctor.obj V ≅ ((localRealisation hL hH hq).incl _).obj A)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    triviallyCoconnective hL hH (steps 1) (0 : Fin 1) (A⟦(1 : ℤ)⟧)

variable {hL hH hq F}

/-- The bound of the values at the other simple objects. -/
theorem HasStrictValues.trivialCoaisle_shift (hF : HasStrictValues hL hH hq F) {V : C} [Simple V]
    (hV : IsEmpty (V ≅ 𝟙_ C)) {A}
    (i : F.toFunctor.obj V ≅ ((localRealisation hL hH hq).incl _).obj A)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    trivialCoaisle hL hH (steps 1) (A⟦(1 : ℤ)⟧) :=
  trivialCoaisle_of_triviallyCoconnective fun r =>
    Subsingleton.elim (α := Fin 1) 0 r ▸ hF.simple V hV A i hi

end SatakeTheory.MainEquivalence

end
