import Canon.Lemmas.InfinityCat.MappingSimplexEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.Extension

/-!
# CoCartesian maps of tuples give coCartesian edges at dg points of the stacks

A family on the pairs extending the family at lifted points sends a strongly coCartesian map of
tuples, with any map of dg points, to a coCartesian edge, so restricts to functors as a family of
the categories of tuples.

## Main results

* `DerivedGeometry.exists_isFamilyOver_qcoh`: the family with its functors.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  {XM : SSet.{u + 1}} {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}}
  {j : moduleFamily k ⟶ XM}

/-- **The family of modules of K-flat tuples on dg points of the stacks**, with its functors. -/
theorem exists_isFamilyOver_qcoh (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (hqM : IsCoCartesianFibration qM)
    (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (c.cone.hom ▷ NFin.{u + 1}) c.inclusion.left))
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ (Φ : qcohPairs F ⟶ moduleFamily k)
      (Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)),
      IsFamilyOver Scheme.KFlatTuple.proj F Φ Λ ∧
      AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ)
        (liftedPairs.family hP c D F η) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_qcohFamily hP c D F η hT hM hqM hj hw hdesc hη
  choose Λ hΛ hΛp using exists_restriction_to_qcohTensor hΦ
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨hDG, -, -⟩ := id hT
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := hM.1
  have hres : ∀ X, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      ((dgPointsAlgebras F).app X ▷ NFin.{u + 1} ≫ 𝟙 _)
      ((liftedPoints.toDgPoints D F η).app X)) := fun X =>
    isEquivalence_restrict_congr (Category.comp_id _).symm rfl
      (liftedPoints.isEquivalence_restrict_toDgPointsAt D F η X hT hM hqM hj hw hdesc (hη X))
  refine ⟨Φ, Λ, ⟨hΦ.comp_proj, hΛ, hΛp, fun e he _ =>
    hΦ.isCoCartesianEdge_of_restrict hM (liftedPoints.toDgPoints D F η) hres hΦ' e
      fun e' he' => ?_⟩, hΦ'⟩
  rw [liftedPairs.family, NatTrans.comp_app_apply]
  refine pointPairs.isCoCartesianEdge_family P hP c _ ?_
  rw [show ((liftedPairs.toPointPairs D F η).app _ e').1.1 = e.1.1 from he']
  exact he

end SatakeTheory.RankOne.DerivedGeometry

end
