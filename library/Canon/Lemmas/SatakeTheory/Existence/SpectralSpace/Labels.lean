import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.TightIncidence

/-!
# The labels of tuples

The labels of the tuples over operations with Hecke output form a presheaf, whose elements lie over
the tuples.  A label has a class, and the point of the tuple at the label is an incidence.

## Main definitions

* `SatakeTheory.labelsOver X`: the labels, over the tuples.
* `SatakeTheory.labelClass X`: the class of a label.
* `SatakeTheory.labelIncidence X`: the point at a label.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The labels of a tuple over an operation with Hecke output; over a base output there are
none. -/
abbrev LabelOverTuple (e : (operationTupleFunctor X).Elements) : Type :=
  {_i : TupleLabel X e // (FactorisationOperation.colour e.1.1).isHecke = true}

/-- The presheaf of labels on the category of tuples. -/
def tupleLabels : (operationTupleFunctor X).Elementsᵒᵖ ⥤ Type (u + 1) where
  obj e := ULift.{u + 1} (LabelOverTuple X e.unop)
  map f := ↾fun i => ⟨⟨tupleLabelMap f.unop i.down.1, isHecke_of_hom f.unop.1.1 i.down.2⟩⟩
  map_id e := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨i, hi⟩⟩ => congrArg ULift.up (Subtype.ext ?_)
    exact FactorisationOperation.labelMap_id i
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨i, hi⟩⟩ => congrArg ULift.up (Subtype.ext ?_)
    exact FactorisationOperation.labelMap_comp (f := g.unop.1.1) (g := f.unop.1.1) i

/-- The class of a label, as a functor. -/
def labelClassFunctor : PresheafElements (tupleLabels X) ⥤ PresheafElements (labelClasses X) where
  obj e := ⟨e.base, ⟨⟨Quotient.mk _ e.elt.down.1, e.elt.down.2⟩⟩⟩
  map f := ⟨f.1, congrArg ULift.up (Subtype.ext (congrArg (Quotient.mk _)
    (congrArg (fun i => i.down.1) f.2)))⟩

/-- The point at a label is incident. -/
theorem operationIncidenceProperty_label (e : (operationTupleFunctor X).Elements)
    (i : LabelOverTuple X e) :
    operationIncidenceProperty X ⟨e.1, ⟨(e.2.down, e.2.down.1 i.1)⟩⟩ :=
  ⟨i.2, fun _ => ⟨i.1, by simp⟩⟩

/-- The point at a label, as a functor. -/
def labelIncidenceFunctor :
    PresheafElements (tupleLabels X) ⥤ (operationIncidenceProperty X).FullSubcategory where
  obj e := ⟨_, operationIncidenceProperty_label X e.base e.elt.down⟩
  map {e e'} f := ObjectProperty.homMk (CategoryOfElements.homMk _ _ f.1.1
    (congrArg ULift.up (Prod.ext (congrArg ULift.down f.1.2)
      ((congrArg (fun i => (algSpec (CommRingCat.of k)).map f.1.1.2.op ≫ e.base.2.down.1 i)
        (congrArg (fun i => i.down.1) f.2).symm).trans
          (point_tupleLabelMap f.1 e'.elt.down.1).symm))))

/-- The labels, over the tuples. -/
abbrev labelsOver : Over (operationTuples X).left :=
  Over.mk (pullback.fst (tupleNerve X) (nerveMap (PresheafElements.proj (tupleLabels X))))

/-- A label of a tuple restricts uniquely along every map to the tuple. -/
theorem isDiscreteRightFibration_labelsOver : IsDiscreteRightFibration (labelsOver X).hom :=
  isDiscreteRightFibration_pullback_fst
    (isDiscreteRightFibration_nerveMap_proj.{u, u + 1} (tupleLabels X)) _

/-- The class of a label. -/
def labelClass : labelsOver X ⟶ classesOver X :=
  Over.homMk (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (labelClassFunctor X))
    (by rw [pullback.condition, Category.assoc]; rfl)) (pullback.lift_fst _ _ _)

/-- The point at a label. -/
def labelIncidence : labelsOver X ⟶ operationIncidence X :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ (operationTuples X).hom)
      (pullback.snd _ _ ≫ nerveMap (labelIncidenceFunctor X)) (by
        refine (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) (pullback.condition
          (f := reducedChains (k := k))
            (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))))).trans ?_)
        refine (pullback.condition_assoc _).trans (Category.assoc _ _ _).symm))
    (by
      refine pullback.hom_ext (f := reducedChains (k := k))
        (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X))) ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
        exact pullback.lift_fst _ _ _
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        exact (Category.assoc _ _ _).trans pullback.condition.symm)

variable (W : Prestack k)

/-- The spaces of tuples with a point of `W` for each class of labels, and a label. -/
abbrev labelledSpace : SSet.{u + 1} :=
  pullback (spectralSpace X W).hom (labelsOver X).hom

/-- The algebra of a point with a label. -/
abbrev labelledSpace.toAlgebras : labelledSpace X W ⟶ animatedAlgebras k :=
  pullback.snd _ _ ≫ (labelIncidence X).left ≫ incidenceAlgebras X

/-- The point of `W` at the class of a label. -/
def labelledSpace.classValue : labelledSpace X W ⟶ W.points :=
  mappingFibration.pairsEnd (labelClass X) (spectralSpace X W) ≫ spectralSpace.value X W

/-- The point is over the algebra. -/
theorem labelledSpace.classValue_proj :
    labelledSpace.classValue X W ≫ W.proj = labelledSpace.toAlgebras X W := by
  rw [classValue, Category.assoc, spectralSpace.value_proj, mappingFibration.pairsEnd,
    pullback.lift_fst_assoc]
  refine (pullback.condition_assoc _).trans (congrArg (pullback.snd _ _ ≫ ·) ?_)
  exact (congrArg (· ≫ operationTuples.toAlgebras X) (Over.w (labelIncidence X)).symm).trans
    (Category.assoc _ _ _)

variable {X W}

/-- The value of a map of neighbourhoods at the point of the tuple at a label. -/
def labelledSpace.pointValue (f : spectralSpace X W ⟶ representationPoints X W) :
    labelledSpace X W ⟶ W.points :=
  mappingFibration.pairsEnd (labelIncidence X) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _

/-- The value is over the algebra. -/
theorem labelledSpace.pointValue_proj (f : spectralSpace X W ⟶ representationPoints X W) :
    pointValue f ≫ W.proj = labelledSpace.toAlgebras X W := by
  rw [pointValue, Category.assoc, Category.assoc]
  refine (congrArg (fun t => _ ≫ _ ≫ t) (pullback.condition (f := W.proj)
    (g := operationTuples.toAlgebras X))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ operationTuples.toAlgebras X) (Over.w (mappingFibration.uncurry f))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (operationIncidence X).hom)
      (pullback.lift_snd _ _ _)))).trans ?_)
  simp only [Category.assoc]

end SatakeTheory
