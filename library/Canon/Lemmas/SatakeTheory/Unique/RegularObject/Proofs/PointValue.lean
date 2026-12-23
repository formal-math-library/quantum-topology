import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.OneLabel.FibreEquivalence
import Canon.Lemmas.SatakeTheory.Unique.RepresentationStrata.Proofs.LabelledRepresentations
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.MarkedValue
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.ValuesOnMaps

/-!
# The value at a moving point

Over one label a point of the spaces of representations is a point of the curve with a point of the
classifying stack, its value there.  So the sheaves on these spaces are those on the product of the
classifying stack with the tuples over one label.

## Main results

* `SatakeTheory.exists_points_valueAtPoint`: the value at the point is that at the label.
* `SatakeTheory.isEquivalence_valueAtPoint`: sheaves over one label.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (Hom.points sheafPullback)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card}

/-- The value at the point is the value at a label. -/
theorem exists_points_valueAtPoint :
    ∃ (y : operationPoints (representationPoints.toOperation X W)
          (Operation.identity (steps 1) i) ⟶ (labelsOver X).left)
      (hy : pullback.snd _ _ ≫ (representationPoints X W).hom = y ≫ (labelsOver X).hom),
      Hom.points (valueAtPoint X W (i := i)) =
        pullback.lift (pullback.snd _ _) y hy ≫ valueAtLabel X W := by
  let x : operationPoints (representationPoints.toOperation X W)
    (Operation.identity (steps 1) i) ⟶ (representationPoints X W).left := pullback.snd _ _
  let o : operationPoints (representationPoints.toOperation X W)
      (Operation.identity (steps 1) i) ⟶ (oneLabelPart X W : SSet.{u + 1}) :=
    operationPointsMap (evaluateLabels_toOperation X W) _ ≫
      Subcomplex.lift _ (range_le_oneLabelPart X W)
  have ho : o ≫ (oneLabelPart X W).ι = x ≫ (evaluateLabels X W).left := by
    rw [Category.assoc, Subcomplex.lift_ι]
    exact operationPointsMap_snd _ _
  let y := o ≫ Subcomplex.fromPreimage _ _ ≫
    preimageSection (isDiscreteRightFibration_labelsOver X)
  have hy' : (x ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom = y ≫ (labelsOver X).hom := by
    rw [← ho, Category.assoc, oneLabelPoint_condition]
    simp only [y, Category.assoc]
  have hy : x ≫ (representationPoints X W).hom = y ≫ (labelsOver X).hom :=
    ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (Over.w (evaluateLabels X W)))).symm.trans hy'
  refine ⟨y, hy, Eq.trans ?_ (lift_evaluateLabels X W x y hy hy')⟩
  have h : o ≫ pullback.lift (oneLabelPart X W).ι _ (oneLabelPoint_condition X W) =
      pullback.lift (x ≫ (evaluateLabels X W).left) y hy' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ho]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← h]
  exact (congrArg (operationPointsMap (evaluateLabels_toOperation X W) _ ≫ ·)
    (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ valuedTuples.value X W) (Category.assoc _ _ _).symm))

/-- Exchanging the factors of a product is an equivalence on sheaves. -/
theorem isEquivalence_exchange [CharZero k] (D B : Prestack k) : (sheafPullback
    (Prestack.prod.lift (Prestack.prod.snd D B) (Prestack.prod.fst D B))).IsEquivalence := by
  have h (D B : Prestack k) : Prestack.prod.lift (Prestack.prod.snd D B) (Prestack.prod.fst D B) ≫
      Prestack.prod.lift (Prestack.prod.snd B D) (Prestack.prod.fst B D) = 𝟙 _ :=
    Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd, Category.id_comp])
      (by rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_fst, Category.id_comp])
  have : IsIso (Prestack.prod.lift (Prestack.prod.snd D B) (Prestack.prod.fst D B)) :=
    ⟨_, h D B, h B D⟩
  exact Prestack.isEquivalence_sheafPullback_of_isIso _

/-- **Sheaves over one label** are those on the product of the classifying stack with the tuples. -/
theorem isEquivalence_valueAtPoint [CharZero k] [IsSeparated X.hom] :
    (sheafPullback (Prestack.prod.lift (valueAtPoint X W (i := i))
      (representationTuple X W (Operation.identity (steps 1) i)))).IsEquivalence := by
  let ρ : FactorisationOperation.{u + 1} := Operation.identity (steps 1) i
  have : Subsingleton (FactorisationOperation.colour ρ).Label :=
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨φ, hφ₁, hφ₂, hφ⟩ := OneLabel.exists_isEquivalence_pointValue X W ρ rfl
  have h₁ : φ ≫ Prestack.prod.fst _ _ = representationTuple X W ρ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    exact (Category.assoc _ _ _).trans (hφ₁.trans
      (operationPointsMap_snd (g := (representationPoints X W).hom) rfl ρ).symm)
  have h₂ : φ ≫ Prestack.prod.snd _ _ = valueAtPoint X W := by
    obtain ⟨y, hy, h⟩ := exists_points_valueAtPoint X W (i := i)
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((hφ₂ (y ≫ (labelIncidence X).left)
      ?_).trans (Eq.trans ?_ h.symm)))
    · rw [Category.assoc, Over.w (labelIncidence X)]
      exact hy.symm
    · refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, Category.assoc, mappingFibration.pairsEnd, pullback.lift_fst,
          pullback.lift_fst]
      · rw [pullback.lift_snd, Category.assoc, mappingFibration.pairsEnd, pullback.lift_snd,
          pullback.lift_snd_assoc]
  have h : Prestack.prod.lift (valueAtPoint X W) (representationTuple X W ρ) =
      φ ≫ Prestack.prod.lift (Prestack.prod.snd _ _) (Prestack.prod.fst _ _) :=
    Prestack.prod.hom_ext
      (by rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst, h₂])
      (by rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, h₁])
  rw [h, Prestack.sheafPullback_comp]
  have := isEquivalence_exchange (operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) ρ) W
  have : (sheafPullback φ).IsEquivalence := isEquivalence_hoFunctor_map hφ
  exact Functor.isEquivalence_trans _ _

end SatakeTheory
