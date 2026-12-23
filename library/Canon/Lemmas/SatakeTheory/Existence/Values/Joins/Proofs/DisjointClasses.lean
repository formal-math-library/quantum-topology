import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LocalHecke
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.GrassmannianLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels

/-!
# Restrictions to the Grassmannian with disjoint labels

Sheaves over a step of Hecke kind that have the same image once the labels are disjoint have
restrictions of one class to the points of the Beilinson–Drinfeld Grassmannian with disjoint labels.

## Main definitions and results

* `SatakeTheory.LocalHecke.disjointGrassmannian`: the points with disjoint labels.
* `SatakeTheory.LocalHecke.sheafClass_disjointGrassmannian_eq`: classes of restrictions.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open LanglandsStatement.FactorisationOperation (labelMap colour Label)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Classes over the locus of a part** are those on the chains over the whole. -/
theorem pullbackClass_eq_of_mem_locus {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : ReachesSteps f)
    {s s' : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL) σ)}
    (h : pullbackClass (pointTransport hL f) s = pullbackClass (pointTransport hL f) s')
    {P : ClassicalPrestack k} (Φ : P.toBasedCategory ⥤ᵇ (localFibre hL σ).toBasedCategory)
    (hΦ : ∀ a, Φ.obj a ∈ (labelledPoints hL σ).locus (Setoid.ker (labelMap f))
      ((colour ρ).cluster.comap (labelMap f))) :
    pullbackClass (ClassicalPrestack.deRhamMap Φ ≫ (chainsIso hL σ).hom) s =
      pullbackClass (ClassicalPrestack.deRhamMap Φ ≫ (chainsIso hL σ).hom) s' := by
  let L := restrictPoints (localFibre hL σ) (fun b => b ∈ (labelledPoints hL σ).locus
    (Setoid.ker (labelMap f)) ((colour ρ).cluster.comap (labelMap f)))
      fun {_ _} φ => PointLabels.locus_of_hom φ
  let ι := restrictPointsι (localFibre hL σ) (fun b => b ∈ (labelledPoints hL σ).locus
    (Setoid.ker (labelMap f)) ((colour ρ).cluster.comap (labelMap f)))
      fun {_ _} φ => PointLabels.locus_of_hom φ
  let T : (localFibre hL ρ).toBasedCategory ⥤ᵇ L.toBasedCategory :=
    restrictPointsLift (localTransport hL f) (operationTransport_mem_locus hL f)
  have hT : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap T) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
      DisjointAction.isEquivalence_restrictedTransport _ _ f _ R fun b hb => by
        obtain ⟨a, m, hm⟩ := exists_isMapOver_of_reachesSteps hH hf b.1 b.2 hb.1 hb.2
        exact ⟨a, m, hm, fun a' g hg => existsUnique_hom_of_reachesSteps hH hf hm hg⟩
  have key : pullbackClass (ClassicalPrestack.deRhamMap ι ≫ (chainsIso hL σ).hom) s =
      pullbackClass (ClassicalPrestack.deRhamMap ι ≫ (chainsIso hL σ).hom) s' := by
    refine (bijective_pullbackClass hT).1 ?_
    have e : ClassicalPrestack.deRhamMap T ≫ ClassicalPrestack.deRhamMap ι ≫ (chainsIso hL σ).hom =
        (chainsIso hL ρ).hom ≫ pointTransport hL f := (Iso.hom_inv_id_assoc _ _).symm
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, e, ← pullbackClass_pullbackClass,
      h, pullbackClass_pullbackClass]
  have := congrArg (pullbackClass (ClassicalPrestack.deRhamMap (restrictPointsLift
    (X := localFibre hL σ) (hP := fun {_ _} φ => PointLabels.locus_of_hom φ) Φ hΦ))) key
  rwa [pullbackClass_pullbackClass, pullbackClass_pullbackClass] at this

open SSet.Truncated (HomotopyCategory)

variable (k H X) in
/-- **The points of the Grassmannian with disjoint labels.** -/
@[reducible] def disjointGrassmannian (m : ℕ) : ClassicalPrestack k :=
  restrictPoints (grassmannianGerbe k H X m) (fun a => a ∈ (grassmannianLabels k H X m).locus ⊥ ⊥)
    fun {_ _} φ => PointLabels.locus_of_hom φ

variable (k H X) in
/-- The points of the Grassmannian with disjoint labels in all points. -/
@[reducible] def disjointGrassmannianι (m : ℕ) : (disjointGrassmannian k H X m).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X m).toBasedCategory :=
  restrictPointsι (grassmannianGerbe k H X m) (fun a => a ∈ (grassmannianLabels k H X m).locus ⊥ ⊥)
    fun {_ _} φ => PointLabels.locus_of_hom φ

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hL hH hA in
/-- **Sheaves that agree once the labels are disjoint** have restrictions to the Grassmannian with
disjoint labels of one class. -/
theorem sheafClass_disjointGrassmannian_eq {m : ℕ}
    {M N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} {y : TwistedHo k H X}
    {θ : HomotopyCategory.mk M ⟶ y} {θ' : HomotopyCategory.mk N ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (separateLabels m) θ)
    (hθ' : (twistedIndex k H X).IsStronglyCocartesian (separateLabels m) θ')
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} m)))
    (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} m))) :
    pullbackClass (ClassicalPrestack.deRhamMap (disjointGrassmannianι k H X m))
        (sheafClass (grassmannianRestriction M.1 hM)) =
      pullbackClass (ClassicalPrestack.deRhamMap (disjointGrassmannianι k H X m))
        (sheafClass (grassmannianRestriction N.1 hN)) := by
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (separateLabels m) θ
  have hx' := IsHomLift.domain_eq (twistedIndex k H X) (separateLabels m) θ'
  have hy := IsHomLift.codomain_eq (twistedIndex k H X) (separateLabels m) θ
  let i := disjointGrassmannianι k H X m
  let h₀ : InfinityCat.positionMap FactorisationOperad.toFinPtd (separateLabels.{u + 1} m)
    (alone (heckeColour.{u} m)) = some (0 : Fin 1) := rfl
  refine (congrArg (pullbackClass (ClassicalPrestack.deRhamMap i))
    (LocalHecke.sheafClass_grassmannianRestriction hL M hM hx)).trans
      ((pullbackClass_pullbackClass _ _ _).trans (Eq.trans ?_ ((congrArg (pullbackClass
        (ClassicalPrestack.deRhamMap i)) (LocalHecke.sheafClass_grassmannianRestriction hL N hN
          hx')).trans (pullbackClass_pullbackClass _ _ _)).symm))
  refine pullbackClass_eq_of_mem_locus hL hH (f := toInputPosition h₀)
    ((isUnaryMap_separateLabels m).reachesSteps_toInputIdentity h₀) ?_
    (i.comp (grassmannianChains hL m)) fun a => ?_
  · exact (pullbackClass_crystalClass_alone hL hH hA h₀ hθ hx hy).symm.trans
      (pullbackClass_crystalClass_alone hL hH hA h₀ hθ' hx' hy)
  · exact ⟨fun i j h => congrArg (fun i => (grassmannianLabels k H X m).point i a.1) h,
      fun i j h => a.2.2 i j h⟩

end SatakeTheory.LocalHecke
