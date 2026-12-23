import Canon.Lemmas.SatakeTheory.Tori.Localisation.Evaluation
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleOperations
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanAlong

/-!
# Evaluation of colours along operations on modules

Evaluation of colours on local systems is a map of families over all operations on modules that are
operations of colours when the module becomes a further colour, not only over operators with new
labels.  So it takes convolution with a colour to its action.

## Main definitions and results

* `SatakeTheory.moduleEvaluation`: the map of families.
* `SatakeTheory.isCoCartesianEdge_moduleEvaluation`: it keeps coCartesian edges.
* `SatakeTheory.toModuleFamily_evaluation`: over operators with new labels it is the evaluation of
  colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

/-- The spectral points over operations on modules, over those of the colours with the module as a
further one. -/
def modulePoints : pullback (nerveMap ModuleOperation.part.{u}) (dgPointsToOperation X W) ⟶
    pointsAtColours X W :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (ModuleOperation.colours ⋙ besideOperation))
    (ModuleOperation.reading.points x₀ (c := pullback.fst _ _)
      (w := pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (ModuleOperation.reading.points_toOperation x₀ _).symm)

/-- The restriction of local systems to formal neighbourhoods, over operations on modules. -/
def moduleDGPoints :
    pullback (nerveMap ModuleOperation.part.{u}) (dgPointsToOperation X W) ⟶
      pullback (representationPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift (modulePoints x₀ W ≫ restrictToColour X W) (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, restrictToColour_toAlgebras]
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      refine (ModuleOperation.reading.points_toAlgebras x₀ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)))

/-- The operations are those of the colours with the module as a further one. -/
theorem moduleDGPoints_toOperation :
    moduleDGPoints x₀ W ≫ pullback.fst _ _ ≫ representationPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap ModuleOperation.colours := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  rw [Category.assoc, restrictToColour_toOperation]
  exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- The dg algebras stay. -/
theorem moduleDGPoints_snd : moduleDGPoints x₀ W ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- **Evaluation of colours along operations on modules.** -/
def moduleEvaluation :
    pullback (nerveMap ModuleColours.last.{u + 1}) (representationFamily.proj X W) ⟶
      spectralFamily X W :=
  correspondenceFamily.span ModuleColours.positions.{u + 1} (moduleFamilyProj k)
    (moduleDGPoints x₀ W) (moduleDGPoints_toOperation x₀ W) (moduleDGPoints_snd x₀ W)

/-- It lies over the operations on modules. -/
theorem moduleEvaluation_proj : moduleEvaluation x₀ W ≫ spectralFamily.proj X W =
    pullback.fst _ _ ≫ nerveMap ModuleColours.toHecke :=
  rfl

variable {W}

/-- **It keeps coCartesian edges.** -/
theorem isCoCartesianEdge_moduleEvaluation [Algebra ℚ k] {e : (pullback
      (nerveMap ModuleColours.last.{u + 1}) (representationFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (nerveMap ModuleColours.last.{u + 1})
      (representationFamily.proj X W)) e) :
    IsCoCartesianEdge (spectralFamily.proj X W) ((moduleEvaluation x₀ W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_span ModuleColours.positions.{u + 1}
    (leftFibrations_dgPointsOver X W) (liftsAlongOutputs_representationPoints X W)
    (LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W)
    (LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) (moduleDGPoints x₀ W)
    (moduleDGPoints_toOperation x₀ W) (moduleDGPoints_snd x₀ W) he

/-- An operation between operators with new labels as one on modules. -/
abbrev toModuleOperation : EvaluatedOperation.{u} ⥤ ModuleOperation.{u} :=
  KeptOperation.along ModuleColours.positions LabelledOperator.toModuleColours

variable (W) {K : SSet.{u + 1}}

variable {W} in
/-- The points read over operators with new labels are those over the operations on modules. -/
theorem points_toModule {c : K ⟶ nerve EvaluatedOperation.{u}} {c' : K ⟶ nerve ModuleOperation.{u}}
    (hc : c' = c ≫ nerveMap toModuleOperation)
    {w w' : K ⟶ (localSystemPoints X W).left} (hw : w' = w)
    (h : c ≫ nerveMap EvaluatedOperation.part = w ≫ localSystemPoints.toOperation X W)
    (h' : c' ≫ nerveMap ModuleOperation.part = w' ≫ localSystemPoints.toOperation X W) :
    ModuleOperation.reading.points x₀ h' = EvaluatedOperation.reading.points x₀ h := by
  subst hc hw
  refine (ModuleOperation.reading.isMove_points x₀ h').unique
    (EvaluatedOperation.reading.isMove_points x₀ h) ?_
  refine (ModuleOperation.reading.points_hom x₀ h').trans
    (Eq.trans ?_ (EvaluatedOperation.reading.points_hom x₀ h).symm)
  refine tuples_hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) fun v => ?_
  · refine (Category.assoc _ _ _).trans ((ModuleOperation.reading.tuples_operations
      (c := c ≫ nerveMap toModuleOperation) x₀ _).trans
        (Eq.trans ?_ (Category.assoc _ _ _).symm))
    exact (EvaluatedOperation.reading.tuples_operations x₀ _).symm
  · refine (Category.assoc _ _ _).trans ((ModuleOperation.reading.tuples_toAlgebras x₀ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm))
    exact (EvaluatedOperation.reading.tuples_toAlgebras x₀ _).symm
  · obtain ⟨R, x, hx, hx'⟩ := EvaluatedOperation.reading.exists_tuples_app x₀
      (q := w' ≫ (localSystemPoints X W).hom) (h.trans (Category.assoc _ _ _).symm) v
    obtain ⟨R', y, hy, hy'⟩ := ModuleOperation.reading.exists_tuples_app x₀
      (q := w' ≫ (localSystemPoints X W).hom) (h'.trans (Category.assoc _ _ _).symm) v
    refine hy'.trans (Eq.trans ?_ hx'.symm)
    have e := hx.symm.trans hy
    obtain rfl : R = R' := congrArg (fun e : (heckeTupleFunctor X).Elements => e.1.2) e
    obtain rfl : x = y := congrArg ULift.down (eq_of_heq (Sigma.mk.inj e).2)
    rfl

/-- The points of the factorisation operad are the same. -/
theorem alongPoints_moduleDGPoints :
    alongPoints ModuleColours.positions LabelledOperator.toModuleColours (dgPointsToOperation X W) ≫
      moduleDGPoints x₀ W = evaluatedDGPoints x₀ W := by
  let A : pullback (nerveMap EvaluatedOperation.part.{u}) (dgPointsToOperation X W) ⟶
    pullback (nerveMap ModuleOperation.part.{u}) (dgPointsToOperation X W) :=
    alongPoints ModuleColours.positions LabelledOperator.toModuleColours _
  have A₁ : A ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap toModuleOperation :=
    pullback.lift_fst _ _ _
  have A₂ : A ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  change A ≫ _ = _
  have e : A ≫ modulePoints x₀ W = evaluatedPoints x₀ W := by
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (A ≫ ·)
        (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) A₁)).trans (Category.assoc _ _ _)
    · refine ((Category.assoc _ _ _).trans (congrArg (A ≫ ·)
        (pullback.lift_snd _ _ _))).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
      have h : (A ≫ pullback.fst _ _) ≫ nerveMap ModuleOperation.part =
          (A ≫ pullback.snd _ _ ≫ pullback.fst _ _) ≫ localSystemPoints.toOperation X W := by
        rw [Category.assoc, pullback.condition]
        simp only [Category.assoc]
      exact (ModuleOperation.reading.comp_points x₀ _ A h).trans (points_toModule x₀ A₁
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) A₂)) _ h)
  refine pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (A ≫ ·)
      (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ restrictToColour X W) e)
  · refine ((Category.assoc _ _ _).trans (congrArg (A ≫ ·)
      (pullback.lift_snd _ _ _))).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) A₂)

variable (X) in
/-- Sheaves on the spectral spaces of colours, over operations on modules. -/
def toModuleFamily :
    pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) ⟶
      pullback (nerveMap ModuleColours.last.{u + 1}) (representationFamily.proj X W) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap LabelledOperator.toModuleColours) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

/-- **Evaluation of colours is that along operations on modules.** -/
theorem toModuleFamily_evaluation : toModuleFamily X W ≫ moduleEvaluation x₀ W =
    evaluation x₀ W := by
  refine (correspondenceFamily.span_along ModuleColours.positions LabelledOperator.toModuleColours
    (moduleFamilyProj k) (moduleDGPoints x₀ W) (moduleDGPoints_toOperation x₀ W)
    (moduleDGPoints_snd x₀ W)).trans ?_
  exact correspondenceFamily.span_congr LabelledOperator.lastPositions (moduleFamilyProj k) _ _ _
    (alongPoints_moduleDGPoints x₀ W) _ _

end SatakeTheory

end
