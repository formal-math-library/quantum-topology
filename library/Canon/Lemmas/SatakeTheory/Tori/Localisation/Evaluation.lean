import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourRestriction
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReading
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadFamily

/-!
# Evaluation of colours on local systems

A local system restricts to the formal neighbourhoods of the points of the curve.  So a sheaf on the
spectral spaces of the factorisation operad, over the new labels of a module, pulls back to the
local systems with these labels.  With the other colours of an operator this is a map of families.

## Main definitions and results

* `SatakeTheory.evaluatedDGPoints`: the map of spaces.
* `SatakeTheory.evaluation`: the map of families.
* `SatakeTheory.isCoCartesianEdge_evaluation`: it keeps coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- The spectral points over operations between operators with new labels, over those of the colours
with the further one. -/
def evaluatedPoints : pullback (nerveMap EvaluatedOperation.part.{u}) (dgPointsToOperation X W) ⟶
    pointsAtColours X W :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (EvaluatedOperation.colours ⋙ besideOperation))
    (EvaluatedOperation.reading.points x₀ (c := pullback.fst _ _)
      (w := pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (EvaluatedOperation.reading.points_toOperation x₀ _).symm)

/-- **The restriction of local systems to formal neighbourhoods**: a spectral point over an
operation between operators with new labels as one of the factorisation operad. -/
def evaluatedDGPoints :
    pullback (nerveMap EvaluatedOperation.part.{u}) (dgPointsToOperation X W) ⟶
      pullback (representationPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift (evaluatedPoints x₀ W ≫ restrictToColour X W) (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, restrictToColour_toAlgebras]
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      refine (EvaluatedOperation.reading.points_toAlgebras x₀ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)))

/-- The operations are those of the colours with the further one. -/
theorem evaluatedDGPoints_toOperation :
    evaluatedDGPoints x₀ W ≫ pullback.fst _ _ ≫ representationPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap EvaluatedOperation.colours := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  rw [Category.assoc, restrictToColour_toOperation]
  exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- The dg algebras stay. -/
theorem evaluatedDGPoints_snd : evaluatedDGPoints x₀ W ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- **Evaluation of colours on local systems**: the sheaves on the spectral spaces of the colours of
an operator and of its new labels pull back to the operator. -/
def evaluation :
    pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) ⟶
      spectralFamily X W :=
  correspondenceFamily.span LabelledOperator.lastPositions.{u + 1} (moduleFamilyProj k)
    (evaluatedDGPoints x₀ W) (evaluatedDGPoints_toOperation x₀ W) (evaluatedDGPoints_snd x₀ W)

/-- It lies over the operators with the new labels. -/
theorem evaluation_proj : evaluation x₀ W ≫ spectralFamily.proj X W =
    pullback.fst _ _ ≫ nerveMap (LabelledOperator.relabel ⋙ PlainOperator.toHecke) :=
  rfl

variable {W}

/-- **Evaluation keeps coCartesian edges.** -/
theorem isCoCartesianEdge_evaluation [Algebra ℚ k] {e : (pullback
      (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (nerveMap LabelledOperator.coloursLast.{u + 1})
      (representationFamily.proj X W)) e) :
    IsCoCartesianEdge (spectralFamily.proj X W) ((evaluation x₀ W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_span LabelledOperator.lastPositions.{u + 1}
    (leftFibrations_dgPointsOver X W) (liftsAlongOutputs_representationPoints X W)
    (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
    (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) (evaluatedDGPoints x₀ W)
    (evaluatedDGPoints_toOperation x₀ W) (evaluatedDGPoints_snd x₀ W) he

end SatakeTheory

end
