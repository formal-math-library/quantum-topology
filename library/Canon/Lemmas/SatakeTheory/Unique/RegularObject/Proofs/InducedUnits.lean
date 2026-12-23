import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialRestriction
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.FinalCounit
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.FinalSections
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.NerveSections
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.RepresentationSums

/-!
# The representations induced from the structure sheaves on tuples

The structure sheaves on the tuples of points of the curve are carried to each other by all
operations.  So the representations induced from them along a section, such as the trivial bundles,
are a section over the operators, with exterior products as values at separate labels when induction
commutes with the joining of separate labels.

## Main results

* `SatakeTheory.hasSheafTuples_operationTuples`: sheaves on tuples of points.
* `SatakeTheory.isStronglyCocartesian_inducedUnits`: universal maps of the section.
* `SatakeTheory.isExteriorSection_inducedUnits`: exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory InfinityCat.vertArrows
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- **The sheaves on tuples of points** over a tuple of colours are families of sheaves over the
colours. -/
theorem hasSheafTuples_operationTuples :
    HasSheafTuples (operationTuples.toOperation X) (operationTuples.toAlgebras X) where
  leftFibrations := OneLabel.leftFibrations_lift_tuples X
  liftsAlongParts S b := (LiftsBackwardsAlong.pullback (liftsBackwardsAlong_operationTuples X)
    _).mono fun _ ha =>
      (keepsColours_of_isPartArrow (keepsColours_positionMap S b) ha).2.keepsLabelsAt _
  isCoCartesianFibration := isCoCartesianFibration_tupleFamily X

variable {W : Prestack k} (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)

/-- Restriction to the tuples lies over the operators on homotopy categories. -/
theorem mapHo_restrictToTuples_comp :
    mapHo (restrictToTuples s) ⋙ indexFunctor (tupleFamily.proj X) =
      indexFunctor (representationFamily.proj X W) :=
  (mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg indexFunctor (restrictToTuples_proj s))

/-- It keeps universal arrows. -/
theorem keepsAt_restrictToTuples ⦃Y Z : FactorisationOperad.{u + 1}⦄ (f : Y ⟶ Z)
    (a : ((truncation 2).obj (representationFamily X W)).HomotopyCategory) :
    KeepsAt (indexFunctor (representationFamily.proj X W)) (indexFunctor (tupleFamily.proj X))
      (mapHo (restrictToTuples s)) f a := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  have := hR.1
  have := hT.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  refine KeepsTransports.keepsAt hR (restrictToTuples_proj s) (fun e _ he => ?_) a
  rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR] at he
  rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hT]
  exact (preservesValuesAndColimits_restrictToTuples s).choose_spec.1 e he

variable {σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)}
  (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) {G : tupleFamily X ⟶ representationFamily X W}
  (hσ₀ : σ ≫ π₀ _ _ _ = G) (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))

variable (G) in
/-- The representations induced from the structure sheaves on tuples, on homotopy categories. -/
@[reducible] def inducedUnits : FactorisationOperad.{u + 1} ⥤
    ((truncation 2).obj (representationFamily X W)).HomotopyCategory :=
  nerveHoFunctor (unitTuples X ≫ G)

include hσ₁ hσ₀

/-- They lie over the operators. -/
theorem inducedUnits_comp :
    inducedUnits G ⋙ indexFunctor (representationFamily.proj X W) = 𝟭 _ := by
  have hG : G ≫ representationFamily.proj X W = tupleFamily.proj X := by
    rw [← hσ₀, ← restrictToTuples_proj s, Category.assoc]
    exact source_comp_proj hσ₁
  exact nerveHoFunctor_comp_indexFunctor_of_section (by rw [Category.assoc, hG, unitTuples_proj])

include hσ

/-- They are the sources of natural final arrows to the structure sheaves. -/
theorem exists_natTrans_inducedUnits :
    ∃ c : inducedUnits G ⋙ mapHo (restrictToTuples s) ⟶ nerveHoFunctor (unitTuples X),
      ∀ Y, IsFinalFrom (indexFunctor (representationFamily.proj X W))
        (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) Y (c.app Y) := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := (isCoCartesianFibration_tupleFamily X).1
  obtain ⟨c, hc⟩ := exists_natTrans_isFinalFrom (restrictToTuples_proj s) hσ₁ hσ₀ hσ
  rw [inducedUnits, ← nerveHoFunctor_comp]
  refine ⟨Functor.whiskerLeft (nerveHoFunctor (unitTuples X)) c, fun Y => ?_⟩
  have hY : (indexFunctor (tupleFamily.proj X)).obj ((nerveHoFunctor (unitTuples X)).obj Y) = Y :=
    congrArg (fun T => T.obj Y) (nerveHoFunctor_comp_indexFunctor_of_section (unitTuples_proj X))
  have h := hc ((nerveHoFunctor (unitTuples X)).obj Y)
  rwa [hY] at h

/-- **Induction carries the structure sheaves to each other** along operators along which it is
transported. -/
theorem isStronglyCocartesian_inducedUnits {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    (hf : TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) f) :
    (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian f
      ((inducedUnits G).map f) := by
  obtain ⟨c, hc⟩ := exists_natTrans_inducedUnits s hσ₁ hσ₀ hσ
  have hR := isCoCartesianFibration_representationFamily X W
  have := hR.1
  have := (isCoCartesianFibration_tupleFamily X).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  exact isStronglyCocartesian_map_of_transportsFinal (mapHo_restrictToTuples_comp s)
    (keepsAt_restrictToTuples s) (fun _ _ f => isStronglyCocartesian_nerveHoFunctor_of_section
      (unitTuples_proj X) f (isCoCartesianEdge_unitTuples X _)) (inducedUnits_comp s hσ₁ hσ₀) hc
    (hasLifts_indexFunctor hR) hf

/-- **The representations induced from the structure sheaves** have exterior products as values at
separate labels if induction is transported along the joining of separate labels. -/
theorem isExteriorSection_inducedUnits
    (hj : ∀ ⦃Y : FactorisationOperad.{u + 1}⦄, IsSeparate Y →
      TransportsFinal (indexFunctor (representationFamily.proj X W))
        (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) (joinLabels Y)) :
    IsExteriorSection (indexFunctor (representationFamily.proj X W)) (inducedUnits G) := by
  obtain ⟨c, hc⟩ := exists_natTrans_inducedUnits s hσ₁ hσ₀ hσ
  have := (isCoCartesianFibration_representationFamily X W).1
  have := (isCoCartesianFibration_tupleFamily X).1
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  obtain ⟨d, hd⟩ := exists_natTrans_isFinalFrom (restrictToTuples_proj s) hσ₁ hσ₀ hσ
  exact isExteriorSection_of_isFinalFrom (mapHo_restrictToTuples_comp s)
    (keepsAt_restrictToTuples s) (fun _ _ f => isStronglyCocartesian_nerveHoFunctor_of_section
      (unitTuples_proj X) f (isCoCartesianEdge_unitTuples X _))
    (nerveHoFunctor_comp_indexFunctor_of_section (unitTuples_proj X))
    (inducedUnits_comp s hσ₁ hσ₀) hc (hasSheafTuples_representationPoints X W).hasTuples
    (hasSheafTuples_operationTuples X).hasTuples (fun y => ⟨_, _, hd y⟩) hj

end SatakeTheory

end
