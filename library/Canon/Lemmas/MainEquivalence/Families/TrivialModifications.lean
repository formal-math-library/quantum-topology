import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialChains
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily

/-!
# Sheaves at trivial modifications

The trivial chains of modifications, with their roots, are a section of the local Hecke spaces over
the tuples of points of the curve.  Restriction of sheaves along it undoes their pullback from the
tuples.

## Main definitions and results

* `SatakeTheory.MainEquivalence.trivialModifications`: the section.
* `SatakeTheory.MainEquivalence.atTrivialModifications`: restriction of sheaves along it.
* `SatakeTheory.MainEquivalence.pullback_atTrivialModifications`: it undoes the pullback from tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

/-- **The trivial chains**, as a section of the local Hecke spaces over the tuples. -/
def trivialModifications : (operationTuples X).left ⟶ (automorphicPoints k H X).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (trivialChains X hH))
    pullback.condition

/-- It lies over the operations and the algebras. -/
theorem trivialModifications_hom :
    trivialModifications X hH ≫ (automorphicPoints k H X).hom = (operationTuples X).hom :=
  pullback.lift_fst _ _ _

theorem trivialModifications_toOperation :
    trivialModifications X hH ≫ automorphicPoints.toOperation k H X =
      operationTuples.toOperation X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (trivialModifications_hom X hH))

theorem trivialModifications_toAlgebras :
    trivialModifications X hH ≫ automorphicPoints.toAlgebras k H X =
      operationTuples.toAlgebras X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) (trivialModifications_hom X hH))

/-- The tuples of the trivial chains. -/
theorem trivialModifications_toTuples :
    trivialModifications X hH ≫ automorphicPoints.toTuples k H X = 𝟙 _ := by
  refine pullback.hom_ext (f := reducedChains (k := k))
    (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (trivialModifications X hH ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (trivialModifications X hH ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd_assoc _ _ _ _).trans
        ((Category.assoc _ _ _).trans ?_)))
    exact (congrArg (fun F => pullback.snd _ _ ≫ nerveMap F)
      (trivialChains_comp_toTuples hH)).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm)

/-- **Restriction of sheaves on local Hecke spaces** to the trivial chains. -/
def atTrivialModifications : localHeckeSheaves k H X ⟶ tupleFamily X :=
  sheafFamily.pullback (trivialModifications X hH) (trivialModifications_toOperation X hH)
    (trivialModifications_toAlgebras X hH)

/-- It lies over the operators. -/
theorem atTrivialModifications_proj : atTrivialModifications X hH ≫ tupleFamily.proj X =
    sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) :=
  sheafFamily.pullback_proj _ _ _

/-- **It undoes the pullback of sheaves** on tuples. -/
theorem pullback_atTrivialModifications (h : automorphicPoints.toTuples k H X ≫
      operationTuples.toOperation X = automorphicPoints.toOperation k H X)
    (h' : automorphicPoints.toTuples k H X ≫ operationTuples.toAlgebras X =
      automorphicPoints.toAlgebras k H X) :
    sheafFamily.pullback (automorphicPoints.toTuples k H X) h h' ≫ atTrivialModifications X hH =
      𝟙 _ :=
  (LanglandsTheory.sheafFamily_pullback_comp (trivialModifications_toTuples X hH) _ _ _ _
    (Category.id_comp _) (Category.id_comp _)).trans
      (LanglandsTheory.sheafFamily_pullback_eq_id rfl _ _)

end SatakeTheory.MainEquivalence
