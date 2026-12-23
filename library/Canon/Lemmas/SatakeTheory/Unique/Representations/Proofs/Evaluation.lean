import Canon.Lemmas.LanglandsTheory.Sections.PointFamilyFibration
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.Lemmas.SatakeTheory.Unique.Representations.ValuedTuples

/-!
# Evaluation of representations at the labels

A map to `W` from the formal neighbourhood of a tuple has a value at the point of each label.  So
the spaces on which representations live map to those of tuples with a point of `W` at each label,
and sheaves pull back along this map, with the values of operations and colimits.

## Main definitions and results

* `SatakeTheory.evaluateLabels X W`: the values at the labels.
* `SatakeTheory.pullFromValues X W`: pullback of sheaves along it.
* `SatakeTheory.preservesValuesAndColimits_pullFromValues`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsTheory LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The value of a map to `W` from the formal neighbourhood of a tuple at the point of a label. -/
def valueAtLabel : pullback (representationPoints X W).hom (labelsOver X).hom ⟶ W.points :=
  mappingFibration.pairsEnd (labelIncidence X) (representationPoints X W) ≫
    (mappingFibration.eval (operationIncidence X)
      ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _

/-- The value is over the algebra. -/
theorem valueAtLabel_proj : valueAtLabel X W ≫ W.proj =
    pullback.fst _ _ ≫ (representationPoints X W).hom ≫ operationTuples.toAlgebras X := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.condition (f := W.proj) (g := operationTuples.toAlgebras X))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ operationTuples.toAlgebras X)
        (Over.w (mappingFibration.eval (operationIncidence X)
          ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)))))))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X)
    ((mappingFibration.pairsEnd_hom _ _).trans pullback.condition.symm)).trans
      (Category.assoc _ _ _))

/-- **The values at the labels** of a map to `W` from the formal neighbourhood of a tuple. -/
def evaluateLabels : representationPoints X W ⟶ valuedTuples X W :=
  Over.homMk (variablePower.lift _ (valueAtLabel X W) (valueAtLabel_proj X W))

/-- Evaluation keeps operations. -/
theorem evaluateLabels_toOperation : (evaluateLabels X W).left ≫ valuedTuples.toOperation X W =
    representationPoints.toOperation X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (evaluateLabels X W)))

/-- Evaluation keeps algebras. -/
theorem evaluateLabels_toAlgebras : (evaluateLabels X W).left ≫ valuedTuples.toAlgebras X W =
    representationPoints.toAlgebras X W :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (evaluateLabels X W)))

variable [CharZero k]

/-- Pullback of sheaves along the values at the labels. -/
def pullFromValues : sheafFamily (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W) ⟶
    representationFamily X W :=
  sheafFamily.pullback (evaluateLabels X W).left (evaluateLabels_toOperation X W)
    (evaluateLabels_toAlgebras X W)

/-- Pullback lies over the operators. -/
theorem pullFromValues_proj : pullFromValues X W ≫ representationFamily.proj X W =
    sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W) :=
  sheafFamily.pullback_proj _ _ _

/-- **Pullback along the values at the labels** keeps coCartesian edges. -/
theorem isCoCartesianEdge_pullFromValues
    {e : (sheafFamily (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (sheafFamily.proj _ _) e) :
    IsCoCartesianEdge (representationFamily.proj X W) ((pullFromValues X W).app _ e) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact Sections.isCoCartesianEdge_pullback (leftFibrations_valuedPoints X W)
    (liftsAlongOutputs_valuedPoints X W) (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_representationPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) _ _ (Limits.pullback.lift_snd _ _ _) he

/-- **Pullback along the values at the labels** preserves values of operations and colimits. -/
theorem preservesValuesAndColimits_pullFromValues : PreservesValuesAndColimits
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))
    (representationFamily.proj X W) (pullFromValues X W) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hS := isCoCartesianFibration_valuedSheaves X W
  refine ⟨pullFromValues_proj X W, fun e he => ?_, fun s => ?_⟩
  · rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR]
    rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hS] at he
    exact isCoCartesianEdge_pullFromValues X W he
  · exact @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hS.1 hR.1 _ _
      (Limits.pullback.lift_snd _ _ _) s

end SatakeTheory
