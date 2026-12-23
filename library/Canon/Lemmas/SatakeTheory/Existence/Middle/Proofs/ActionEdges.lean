import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.KernelEdges
import Canon.Lemmas.SatakeTheory.Existence.SpaceAction

/-!
# The action on the middle spaces keeps coCartesian edges

Sheaves on the tuples with a bundle for each class of labels have universal values over coCartesian
edges.  So their action on the sheaves on the middle spaces keeps coCartesian edges.

## Main results

* `SatakeTheory.isCoCartesianEdge_spaceAction`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))

include hH in
/-- **The action keeps coCartesian edges.** -/
theorem isCoCartesianEdge_spaceAction
    {e : (Limits.pullback (spaceSheaves.proj (spectralSpace X W))
      (middleSheaves.proj k H (spectralSpace X W))) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd _ _ ≫ middleSheaves.proj k H (spectralSpace X W)) e) :
    IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W))
      ((spaceAction (spectralSpace X W) H τ).app _ e) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hM := leftFibrations_dgLift
    (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1)
  rw [← pullback.condition] at he
  obtain ⟨h₁, h₂⟩ := he.members_of_isPullback (isCoCartesianFibration_spectralSheaves X W)
    (isCoCartesianFibration_middleSheaves hH W) (IsPullback.of_hasPullback _ _)
  refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_middleSheaves hH W)
    _).2 (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge hM
      (isUniversalEdge_tensor hm τ hM ((actionPair (spectralSpace X W) H).app _ e)
        (fun c => exists_keepsProjection_middleSpace hH W _ c) ?_ ?_)))
  · have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      actionPair (spectralSpace X W) H ≫ pullback.fst _ _ = _) (op ⦋1⦌)) e
    exact Eq.mpr (congrArg (fun x => ∀ a, IsCoCartesianEdge (moduleFamilyProj k)
      (x.2.1.app (op ⦋1⦌) a)) e₁) fun a =>
        Sections.isCoCartesianEdge_values_of_isCoCartesianEdge hm
          (leftFibrations_spectralPoints X W) (liftsAlongOutputs_spectralPoints X W)
          (hasPartitionExtensions_moduleFamilyProj k) h₁ _
  · have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      actionPair (spectralSpace X W) H ≫ pullback.snd _ _ = _) (op ⦋1⦌)) e
    exact Eq.mpr (congrArg (IsUniversalEdge _ _ (moduleFamilyProj k)) e₂)
      (isUniversalEdge_of_isCoCartesianEdge hM (hasUniversalPushes_middleSheaves hH W _) h₂)

end SatakeTheory

end
