import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalTuple
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.TensorEdges
import Canon.Lemmas.SatakeTheory.Unique.Scalars.FamilyScalars

/-!
# Structure sheaves over all operators

The structure sheaves of a space over the operations are a section of its sheaves over the
operators, and pull back to structure sheaves.  On the local Hecke spaces of a reductive group an
operator with at most one input for each output carries structure sheaves to structure sheaves, as
its spaces are those of its target.

## Main definitions and results

* `SatakeTheory.structureSection`: the structure sheaves, with `structureSection_pullback`.
* `SatakeTheory.isCoCartesianEdge_structureSection`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

section General

variable {k : Type u} [Field k] [CharZero k] {W W' : SSet.{u + 1}}
  (ω : W ⟶ nerve FactorisationOperation.{u + 1}) (a : W ⟶ animatedAlgebras k)

/-- The structure sheaves of a space over all operators. -/
def structureSection : nerve FactorisationOperad.{u + 1} ⟶ sheafFamily ω a :=
  sectionFamilyOf _ _ (UnitPower.section_ k) (UnitPower.section_comp_proj k)
    fun e => UnitPower.isCoCartesianEdge_section e

/-- They lie over the operators. -/
theorem structureSection_proj : structureSection ω a ≫ sheafFamily.proj ω a = 𝟙 _ :=
  rfl

variable {ω a} in
/-- Structure sheaves pull back to structure sheaves. -/
theorem structureSection_pullback {ω' : W' ⟶ nerve FactorisationOperation.{u + 1}}
    {a' : W' ⟶ animatedAlgebras k} (g : W' ⟶ W) (hω : g ≫ ω = ω') (ha : g ≫ a = a') :
    structureSection ω a ≫ sheafFamily.pullback g hω ha = structureSection ω' a' :=
  sectionFamilyOf_pullback _ _ _ _ _ _

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Structure sheaves are carried to each other** by operators with at most one input for each
output. -/
theorem isCoCartesianEdge_structureSection {σ : ComposableArrows FactorisationOperad.{u + 1} 1}
    (h : ∀ r p q, InfinityCat.positionMap FactorisationOperad.toFinPtd
        (σ.map (homOfLE (Fin.zero_le 1))) p = some r →
      InfinityCat.positionMap FactorisationOperad.toFinPtd
        (σ.map (homOfLE (Fin.zero_le 1))) q = some r → p = q) :
    IsCoCartesianEdge (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) ((structureSection
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)).app _ σ) := by
  have := quasicategory_dgAlgebra k
  have hL := leftFibrations_dgLift
    (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1)
  refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    (isCoCartesianFibration_localHeckeSheaves hH) _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_isUniversalEdge hL fun c => ?_))
  obtain ⟨T⟩ := exists_partTransport hL (pushHom c)
  have he := isEquivalence_pullFunctor_of_uniqueInputs hH (h c) T
  have : (T.pullFunctor (moduleFamilyProj k)).Full := he.full
  have : (T.pullFunctor (moduleFamilyProj k)).Faithful := he.faithful
  exact ⟨T, isUniversalOver_of_full_faithful (R := T.pullFunctor (moduleFamilyProj k))
    (sectionsFunctor_index _ _ _) (T.isHomLift_valueHom _)
    (isUniversalArrow_valueHom_of_forall (isCoCartesianFamily_moduleFamilyProj k) _ T
      fun e => UnitPower.isCoCartesianEdge_section _)⟩

end SatakeTheory

end
