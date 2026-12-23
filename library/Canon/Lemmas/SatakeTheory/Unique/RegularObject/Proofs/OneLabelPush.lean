import Canon.Lemmas.SatakeTheory.Unique.AdjointEquivalences
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialAdjunction
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.OneLabelFinal

/-!
# Induction over one label preserves sums

Over one label the restriction of representations to a section over the tuples is pullback of
sheaves along an affine map.  So its right adjoint preserves sums.

## Main results

* `SatakeTheory.exists_rightAdjoint_sheafPullback`: direct images along maps with compact units.
* `SatakeTheory.preservesColimitsOfShape_fibreMap_right`: induction over one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  InfinityCat.vertArrows
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open Limits (PreservesColimitsOfShape)
open DerivedGeometry.Prestack (Hom.points sheafPullback toPoint qcohHo)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Direct images along maps with compact units preserve sums. -/
theorem exists_rightAdjoint_sheafPullback {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {U V : Prestack k} (g : U ⟶ V)
    (hg : leftFibrations (Hom.points g))
    (hu : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (Prestack.dgPoints.algebra _)
      (Prestack.dgPointsMap g)) :
    ∃ (R : qcohHo.obj (op U) ⥤ qcohHo.obj (op V)) (_ : sheafPullback g ⊣ R),
      ∀ Λ : Type u, PreservesColimitsOfShape (Discrete Λ) R := by
  obtain ⟨-, P, adj, hP, -⟩ := exists_pushforward_of_hasCompactUnits g
    (Prestack.leftFibrations_dgPointsMap g hg) hu
  refine ⟨mapHomotopyCategory ((truncation 2).map P.hom), adj.homotopyCategoryAdjunction,
    fun Λ => ?_⟩
  have hU := (Prestack.isStableCategory_qcoh U).quasicategory
  have hV := (Prestack.isStableCategory_qcoh V).quasicategory
  exact @DiscreteDiagram.preservesCoproducts _ _ hU hV P.hom _ (Prestack.isCocomplete_qcoh U)
    (fun S hS => (@preservesSmallColimits_iff _ _ hU hV _).1 hP _ fun _ => hS) Λ

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)

include hη in
/-- **Induction over one label preserves sums.** -/
theorem preservesColimitsOfShape_fibreMap_right
    {σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)}
    (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) {G : tupleFamily X ⟶ representationFamily X W}
    (hσ₀ : σ ≫ π₀ _ _ _ = G) (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))
    (hG : G ≫ representationFamily.proj X W = tupleFamily.proj X) (Λ : Type u) :
    PreservesColimitsOfShape (Discrete Λ) (mapHo (fibreMap G hG (nerveEquiv.symm (steps 1)))) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_tupleFamily X).1
  have := (isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  let v := nerveEquiv.symm (steps.{u + 1} 1)
  have hV := leftFibrations_representationPoints X W
  have hT := OneLabel.leftFibrations_lift_tuples X
  have hi (j : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) : j = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  have : Quasicategory (fibre (representationFamily.proj X W) v : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (tupleFamily.proj X) v : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨adj⟩ := nonempty_adjunction_fibreMap_of_isFinalOver (restrictToTuples_proj s) hσ₁ hσ₀ hσ
    hG v
  let ρ : FactorisationOperation.{u + 1} := Operation.identity (steps 1)
    (show Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card from (0 : Fin 1))
  obtain ⟨Q, l, g, hl, hg, hu, hlg⟩ := exists_section_factor hη s ρ
  obtain ⟨P, adjP, hP⟩ := exists_rightAdjoint_sheafPullback g hg hu
  have w : colourObjects hV hi ≫ fibreMap (restrictToTuples s) (restrictToTuples_proj s) v =
      Prestack.underlyingPullback (sectionAt s ρ) ≫ colourObjects hT hi :=
    colourObjects_fibreMap (section_toOperation s) (section_toAlgebras s) hV hT hi
      (G := dgPointsOverMap s.left (section_toAlgebras s)) _ (Limits.pullback.lift_snd _ _ _)
      (Limits.pullback.lift_fst _ _ _)
  let A : qcohHo.obj (op (operationPrestack _ _ hV ρ)) ⥤ _ :=
    mapHomotopyCategory ((truncation 2).map (colourObjects hV hi))
  let T : qcohHo.obj (op (operationPrestack _ _ hT ρ)) ⥤ _ :=
    mapHomotopyCategory ((truncation 2).map (colourObjects hT hi))
  have hA : A.IsEquivalence := isEquivalence_hoFunctor_map
    (@isEquivalence_colourObjects _ _ _ _ _ _ _ _ _ hV _ _ hi ‹_›)
  have : T.IsEquivalence := isEquivalence_hoFunctor_map
    (@isEquivalence_colourObjects _ _ _ _ _ _ _ _ _ hT _ _ hi ‹_›)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback l).IsEquivalence := hl.isEquivalence_qcohHo_map
  have := hP Λ
  let L := mapHomotopyCategory ((truncation 2).map
    (fibreMap (restrictToTuples s) (restrictToTuples_proj s) v))
  have adj' : L ⊣ mapHo (fibreMap G hG v) := adj.homotopyCategoryAdjunction
  have hB : (sheafPullback l ⋙ T).IsEquivalence := inferInstance
  have e₀ : sheafPullback (sectionAt s ρ) = sheafPullback g ⋙ sheafPullback l := by
    rw [← Prestack.sheafPullback_comp, hlg]
  have e : A ⋙ L = sheafPullback (sectionAt s ρ) ⋙ T :=
    (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun f => mapHomotopyCategory
      ((truncation 2).map f)) w).trans (mapHomotopyCategory_comp _ _))
  rw [e₀] at e
  exact @preservesColimitsOfShape_of_rightAdjointIso _ _ _ _ _ _ _ _ _ _ adjP _ _ adj' _ _ hA hB
    (eqToIso e) _ _ _

end SatakeTheory
