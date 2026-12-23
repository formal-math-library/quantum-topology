import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples

/-!
# Values of universal arrows of sheaves on local Hecke spaces

At an output with one input the value of a universal arrow of sheaves on local Hecke spaces is a
bijection between the classes at the input and those at the output.

## Main results

* `SatakeTheory.exists_arrowValue_of_isClassAt`: all classes at the output are values.
* `SatakeTheory.ArrowValue.input_eq`: the values are injective.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Koszul ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras)
open SSet (Quasicategory)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) [Quasicategory (correspondenceFamily (spaceOperations k H X)
    (spaceAlgebras k H X) (moduleFamilyProj k))]
  {R S : FactorisationOperad.{u + 1}} {f : R ⟶ S}
  {A B : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)} {φ : A ⟶ B}

include hH in
/-- Universal arrows are represented by edges with universal values. -/
theorem exists_isUniversalLocalEdge
    (hφ : (indexFunctor (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k))).IsStronglyCocartesian f φ) :
    ∃ (s : partPoints (spaceOperations k H X) (ComposableArrows.mk₁ f) ⟶ moduleFamily k)
      (hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X)
        (moduleFamilyProj k) (ComposableArrows.mk₁ f) s),
      IsRepresentedBy φ ⟨ComposableArrows.mk₁ f, s, hs⟩ ∧
        IsUniversalLocalEdge k H X ⟨ComposableArrows.mk₁ f, s, hs⟩ := by
  have := hφ.toIsHomLift
  obtain ⟨s, hs, e, he, rfl⟩ := exists_isRepresentedBy (f := f) φ
  have hq : IsCoCartesianFibration (correspondenceFamily.proj (spaceOperations k H X)
    (spaceAlgebras k H X) (moduleFamilyProj k)) := isCoCartesianFibration_localHeckeSheaves hH
  have he' := SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hq e f (he := hφ)
  exact ⟨s, hs, ⟨e, he, rfl⟩, he ▸ isUniversalLocalEdge_of_isCoCartesianEdge hH he'⟩

omit [Quasicategory (correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X)
  (moduleFamilyProj k))] in
include hH in
/-- At outputs with one input universal values are quasi-isomorphisms. -/
theorem movesQuasiIso_of_isUniversalLocalEdge
    {s : partPoints (spaceOperations k H X) (ComposableArrows.mk₁ f) ⟶ moduleFamily k}
    {hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₁ f) s}
    (hu : IsUniversalLocalEdge k H X ⟨ComposableArrows.mk₁ f, s, hs⟩)
    {a : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj R).card}
    {b : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj S).card}
    (hone : ∀ p, InfinityCat.positionMap FactorisationOperad.toFinPtd f p = some b ↔ p = a) :
    MovesQuasiIso (σ := ComposableArrows.mk₁ f) b s := fun x hx _ _ hp =>
  isQuasiIsoAt_moveEdge_of_uniqueInputs hH (σ := ComposableArrows.mk₁ f) (r := b)
    (fun _ _ h h' => ((hone _).1 h).trans ((hone _).1 h').symm) hs (hu b) x hx hp

variable {T : Type (u + 1)} [Category.{u} T]
  {o : T ⥤ Operation FactorisationOperad.toFinPtd.{u + 1}}
  {G : nerve (OperationTest o) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hG : G ≫ spaceOperations k H X = smallNerveMap (Comma.snd _ _)} {α : nerve T ⟶ DGAlgebra k}
  (hα : G ≫ spaceAlgebras k H X = nerveMap (Comma.fst o (𝟭 _)) ≫ α)
  (hφ : (indexFunctor (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k))).IsStronglyCocartesian f φ)
  {a : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj R).card}
  {b : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj S).card}
  (hone : ∀ p, InfinityCat.positionMap FactorisationOperad.toFinPtd f p = some b ↔ p = a)
  {z : T} {g : o.obj z ⟶ operationAt f b}
  {ξ ξ' : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj R).card → ClassTuple k} {η : ClassTuple k}

include hH hα hφ hone

/-- **At outputs with one input all classes are values of universal arrows.** -/
theorem exists_arrowValue_of_isClassAt (hη : IsClassAt hG B (g ≫ toOutput f b) η) :
    ∃ ξ, ArrowValue hG f φ b g ξ η := by
  obtain ⟨s, hs, h, hu⟩ := exists_isUniversalLocalEdge hH hφ
  exact exists_arrowValue_of_movesQuasiIso hα h (movesQuasiIso_of_isUniversalLocalEdge hH hu hone)
    hone hη

/-- **At outputs with one input the values of universal arrows are injective.** -/
theorem ArrowValue.input_eq (h : ArrowValue hG f φ b g ξ η) (h' : ArrowValue hG f φ b g ξ' η) :
    ξ a = ξ' a := by
  obtain ⟨s, hs, hs', hu⟩ := exists_isUniversalLocalEdge hH hφ
  exact h.eq_of_movesQuasiIso hα hs' (movesQuasiIso_of_isUniversalLocalEdge hH hu hone) hone h'

end SatakeTheory
