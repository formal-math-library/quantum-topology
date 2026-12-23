import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PiecesFibre
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.KeepColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadBases
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SplitPositions
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.KeptEdges
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily

/-!
# Representations over colours whose scalars are base colours

Representations over a tuple of colours are families of representations over its colours.  So there
are representations with given colours and given scalars, these as constant sheaves on the curve.

## Main results

* `SatakeTheory.exists_withConstants`: representations with given colours and scalars, with
  `isCoCartesianEdge_withConstants` and `preservesSmallColimits_withConstants`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  [IsProper X.hom]

/-- Constant sheaves as representations keep coCartesian edges. -/
theorem isCoCartesianEdge_constantRepresentations {e : (scalarFamily k) _⦋1⦌}
    (he : IsCoCartesianEdge (scalarFamily.proj k) e) :
    IsCoCartesianEdge (representationFamily.proj X W) ((constantRepresentations X W).app _ e) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hpart := LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm
  have h := isCoCartesianEdge_keep constantEmbedding LanglandsTheory.leftFibrations_scalarPairs
    (liftsAlongOutputs_scalars k) (leftFibrations_tuplePoints X) (liftsAlongOutputs_tuplePoints X)
    hm.1 hpart (constantPoints X) (constantPoints_toOperation X) (pullback.lift_snd _ _ _) he
  exact Sections.isCoCartesianEdge_pullback (leftFibrations_tuplePoints X)
    (liftsAlongOutputs_tuplePoints X) (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (LanglandsSpectral.liftsAlongOutputs_representationPoints X W) hm.1 hpart
    (representationTuples X W) (representationTuples_toOperation X W) (pullback.lift_snd _ _ _) h

/-- Constant sheaves as representations preserve small colimits over every tuple of scalars. -/
theorem preservesSmallColimits_constantRepresentations (s : (nerve FinPtd.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap constantColours)
      (constantRepresentations X W) (constantRepresentations_proj X W) s) := by
  have := (isCoCartesianFibration_scalarFamily k).1
  have : InnerFibration (correspondenceFamily.proj (π := FactorisationOperad.toFinPtd)
    (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X)
    (pullback.snd (operationTuples.toAlgebras X) (toAnimated k)) (moduleFamilyProj k)) :=
      (isCoCartesianFibration_tupleFamily X).1
  have : InnerFibration (correspondenceFamily.proj (π := FactorisationOperad.toFinPtd)
    (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W)
    (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)) :=
      (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have h₁ := preservesSmallColimits_fibreMapOver_keep constantEmbedding (constantPoints X)
    (constantPoints_toOperation X) (pullback.lift_snd _ _ _) s
  have h₂ := preservesSmallColimits_fibreMap_pullback (representationTuples X W)
    (representationTuples_toOperation X W) (pullback.lift_snd _ _ _)
      ((nerveMap constantColours).app _ s)
  refine Eq.mp (congrArg SSet.PreservesSmallColimits.{u} ?_)
    (PresentableObj.preservesSmallColimits_comp h₁ h₂)
  exact (cancel_mono (fibre (representationFamily.proj X W) _).ι).1 rfl

omit [IsProper X.hom] in
variable (X W) in
/-- Representations over the colours of an operator whose scalars are base colours are pairs. -/
lemma splitsFibre_representations (Y : HeckeActionOperad.{u + 1}) :
    SplitsFibre (representationFamily.proj X W) fun i => (keepPiece i).app Y :=
  splitsFibre_keepPiece Y (LanglandsSpectral.isCoCartesianFibration_representationFamily X W)
    (hasSheafTuples_representations X W).splitsFibre

variable {K : SSet.{u + 1}} {t : K ⟶ nerve HeckeActionOperad.{u + 1}}
  {r : K ⟶ representationFamily X W} {s : K ⟶ scalarFamily k}

/-- **Representations with given colours and given scalars exist**, these as constant sheaves on the
curve. -/
theorem exists_withConstants
    (hr : r ≫ representationFamily.proj X W = t ≫ nerveMap algebraPart)
    (hs : s ≫ scalarFamily.proj k = t ≫ nerveMap scalarPart) :
    ∃ v : K ⟶ representationFamily X W,
      IsTransportOf (representationFamily.proj X W) forgetBase t v r ∧
        IsTransportOf (representationFamily.proj X W) dropColours t v
          (s ≫ constantRepresentations X W) := by
  have hc : (s ≫ constantRepresentations X W) ≫ representationFamily.proj X W =
      t ≫ nerveMap (scalarPart ⋙ constantColours) := by
    rw [Category.assoc, constantRepresentations_proj, reassoc_of% hs]
    rfl
  obtain ⟨v, hv⟩ := exists_isTransportOf_of_splitsFibre
    (e := ![r, s ≫ constantRepresentations X W]) (t := t)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W)
    (splitsFibre_representations X W) (Fin.forall_fin_two.2 ⟨hr, hc⟩)
  exact ⟨v, hv 0, hv 1⟩

variable {v : K ⟶ representationFamily X W}
  (ht : v ≫ representationFamily.proj X W = t ≫ nerveMap coloursWithBase)
  (h₀ : IsTransportOf (representationFamily.proj X W) forgetBase t v r)
  (h₁ : IsTransportOf (representationFamily.proj X W) dropColours t v
    (s ≫ constantRepresentations X W))
include h₀ h₁

include ht in
/-- They keep coCartesian edges if the colours and the scalars do. -/
theorem isCoCartesianEdge_withConstants {x : K _⦋1⦌}
    (hr : IsCoCartesianEdge (representationFamily.proj X W) (r.app _ x))
    (hs : IsCoCartesianEdge (scalarFamily.proj k) (s.app _ x)) :
    IsCoCartesianEdge (representationFamily.proj X W) (v.app _ x) :=
  isCoCartesianEdge_of_splitsFibre (e := ![r, s ≫ constantRepresentations X W])
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W)
    (splitsFibre_representations X W) ht (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    (Fin.forall_fin_two.2 ⟨hr, isCoCartesianEdge_constantRepresentations hs⟩)

/-- They preserve small colimits over an operator if the colours and the scalars do. -/
theorem preservesSmallColimits_withConstants [InnerFibration t]
    (hs : s ≫ scalarFamily.proj k = t ≫ nerveMap scalarPart)
    (x : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌)
    (hrc : SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap algebraPart) r h₀.comp_eq x))
    (hsc : SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap scalarPart) s hs x)) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap coloursWithBase) v ht x) := by
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective x
  refine IsTransportOf.preservesSmallColimits_fibreMapOver
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W)
    (e := ![r, s ≫ constantRepresentations X W]) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    (splitsFibre_representations X W Y) ht (Fin.forall_fin_two.2 ⟨hrc, ?_⟩)
  refine Eq.mp (congrArg SSet.PreservesSmallColimits.{u} ?_)
    (PresentableObj.preservesSmallColimits_comp hsc
      (preservesSmallColimits_constantRepresentations (X := X) (W := W) _))
  exact (cancel_mono (fibre (representationFamily.proj X W) _).ι).1 rfl

end SatakeTheory
