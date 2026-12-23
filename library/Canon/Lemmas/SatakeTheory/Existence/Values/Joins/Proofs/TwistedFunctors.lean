import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedJoins
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Proofs.AutomorphicTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# Functors with half-twisted values

A functor of one label with half-twisted values in the sheaves on the local Hecke spaces is one to
the family of half-twisted sheaves, with the same joins of values.

## Main results

* `SatakeTheory.LocalHecke.exists_functor_twistedIndex`.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat ClassicalLanglands LanglandsStatement
  SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- **Functors with half-twisted values** are functors to the family of half-twisted sheaves. -/
theorem exists_functor_twistedIndex (hH : HopfAlgebra.IsReductive k H)
    (F : OneLabelFunctor C (indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))))
    (hF : ∀ V, halfTwisted k H X (F.toFunctor.obj V)) :
    ∃ F' : OneLabelFunctor C (twistedIndex k H X), ∀ {p : ℕ} {V : Fin p → C}
      {Z : FactorisationOperad.{u + 1}} {f : steps p ⟶ Z}
      {J : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌},
        F.IsValueJoin V f (HomotopyCategory.mk J.1) →
          F'.IsValueJoin V f (HomotopyCategory.mk J) := by
  have hp := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hp (isPushforwardClosed_isHalfTwisted hH)
  have := hp.1
  have := hA.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  obtain ⟨hι, hι'⟩ := OneLabel.full_faithful_fullSubcomplex_ι (halfTwistedObjects k H X)
  let I := SegalFibration.mapHo (automorphicFamily k H X).ι
  have e : I ⋙ indexFunctor (sheafFamily.proj _ _) = twistedIndex k H X :=
    mapHomotopyCategory_comp_indexFunctor _ _
  have : I.Full := hι
  have : I.Faithful := hι'
  obtain ⟨F', hF'⟩ := F.exists_lift (I := I) (isTupleClass_halfTwisted hH)
    (hasTuples_localHeckeSheaves hH) hF
      (fun y => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.as.as.2)
        (fun x hx => ⟨hoObj ⟨x.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hx⟩, rfl⟩)
          (e.symm ▸ hasTuples_automorphicFamily hH hA)
  exact e ▸ ⟨F', fun hJ => hF' hJ⟩

end SatakeTheory.LocalHecke
