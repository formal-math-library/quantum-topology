import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportComparison
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafSums
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.ColourLifts
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledRepresentations

/-!
# Sums of representations in the members of tuples

The spaces on which representations live depend only on the output of an operation.  So the sheaves
on them over a tuple of colours are the families of sheaves over its colours, and sums of them are
kept in the members of tuples.

## Main results

* `SatakeTheory.hasSheafTuples_representationPoints`: families of sheaves.
* `SatakeTheory.keepsSums_representationFamily`: sums.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (labelMap colour)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The sheaves over a tuple of colours** are families of sheaves over the colours. -/
theorem hasSheafTuples_representationPoints : HasSheafTuples
    (representationPoints.toOperation X W) (representationPoints.toAlgebras X W) where
  leftFibrations := leftFibrations_representationPoints X W
  liftsAlongParts S b := liftsAlongParts_representationPoints X W _ fun _ _ h =>
    (keepsColours_positionMap S b).keepsLabelsAt h
  isCoCartesianFibration := isCoCartesianFibration_representationFamily X W

/-- The spaces over an operation are those over its output. -/
theorem hasAdjointablePush_representationPoints {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z)
    (c : Fin (FactorisationOperad.toFinPtd.obj Z).card) :
    HasAdjointablePush (leftFibrations_representationPoints X W)
      (toOutputPosition (π := FactorisationOperad.toFinPtd) f c) := by
  obtain ⟨h, w, ⟨L, h₁, h₂, h₃, h₄⟩, hw, e⟩ := exists_representationTransport X W
    (f := toOutputPosition (π := FactorisationOperad.toFinPtd) f c) (.of_post _ rfl rfl)
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hl : KeepsLabelsAt (toOutputPosition (π := FactorisationOperad.toFinPtd) f c).post
    (toOutputPosition (π := FactorisationOperad.toFinPtd) f c).map_root := keepsLabelsAt_id Z _
  refine ⟨h, L, h₁, h₂, h₃, h₄, Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence ?_⟩
  subst e
  refine hw.comp (isPointwiseEquivalence_subprestackMap _ fun x =>
    ⟨fun i j hij => ?_, fun i j hij => ?_⟩)
  · exact congrArg (((labelledRepresentations X W).labels _).point · _) (hl.bijective.injective hij)
  · exact ((labelledRepresentations X W).mem_locus _ _).2 i j fun h => hij (hl.cluster i j h)

/-- **Sums of sheaves on the spaces of representations** are kept in the members of tuples. -/
theorem keepsSums_representationFamily {Λ : Type w} [Small.{u} Λ]
    {F : Λ → ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    {S : ((truncation 2).obj (representationFamily X W)).HomotopyCategory} {κ : ∀ l, F l ⟶ S}
    (hκ : ∀ l, (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (steps 1)) (κ l))
    (hS : IsFiberSum (indexFunctor (representationFamily.proj X W)) (steps 1) κ) :
    KeepsSums (indexFunctor (representationFamily.proj X W)) κ :=
  (hasSheafTuples_representationPoints X W).keepsSums
    (fun f c => hasAdjointablePush_representationPoints X W f c) hκ hS

end SatakeTheory

end
