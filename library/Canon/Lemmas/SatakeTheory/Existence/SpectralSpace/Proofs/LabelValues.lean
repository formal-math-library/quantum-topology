import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Labels
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.NonzeroPart
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.ToRepresentations

/-!
# Values at labels

A point of the space of tuples with a point of `W` for each class of labels gives a map from the
formal neighbourhood of the tuple to `W`.  Its value at the point of the tuple at a label is the
point of `W` at the class of the label, up to homotopy over the algebra.

## Main results

* `SatakeTheory.exists_labelHomotopy`: the comparison of the two values.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands InfinityCat.mappingFibration
  CartesianMonoidalCategory InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Over a nonempty base the point of a tuple at a label agrees with the tuple there. -/
theorem agreement_label_nonempty (e : (operationTupleFunctor X).Elements) (i : LabelOverTuple X e)
    [h : Nonempty (testScheme e.1.2).left] :
    (agreement X ((labelIncidenceFunctor X).obj ⟨e, ⟨i⟩⟩).1 i.1).Nonempty :=
  h.elim fun t => ⟨t, rfl⟩

/-- Over a nonempty base the point of a tuple at a label is tight. -/
theorem isTight_label (e : (operationTupleFunctor X).Elements) (i : LabelOverTuple X e)
    [Nonempty (testScheme e.1.2).left] : IsTight X ((labelIncidenceFunctor X).obj ⟨e, ⟨i⟩⟩).1 := by
  have key : ∀ j, (agreement X ((labelIncidenceFunctor X).obj ⟨e, ⟨i⟩⟩).1 j).Nonempty →
      touchSetoid (agreement X ((labelIncidenceFunctor X).obj ⟨e, ⟨i⟩⟩).1) i.1 j :=
    fun j ⟨t, ht⟩ => .rel _ _ ⟨t, rfl, ht⟩
  exact ⟨operationIncidenceProperty_label X e i, ⟨i.1, agreement_label_nonempty e i⟩,
    fun j l hj hl => .trans _ _ _ (.symm _ _ (key j hj)) (key l hl)⟩

variable (X) in
/-- The labels of tuples over algebras that are not zero. -/
abbrev nonzeroLabels : (labelsOver X).left.Subcomplex :=
  nonzeroPart ((labelIncidence X).left ≫ incidenceAlgebras X)

/-- Over a nonzero algebra the base is not empty. -/
theorem nonempty_base (l : (labelsOver X).left _⦋0⦌)
    (hl : Nontrivial (pointRing (animatedAlgebras.piZero k)
      ((labelIncidence X).left ≫ incidenceAlgebras X) l)) :
    Nonempty (pairBase X (incidentPair ((labelIncidence X).left.app _ l))) := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (incidentRing ((labelIncidence X).left.app _ l))) :=
    PrimeSpectrum.instNonemptyOfNontrivial (R := pointRing (animatedAlgebras.piZero k)
      ((labelIncidence X).left ≫ incidenceAlgebras X) l)
  obtain ⟨t, -⟩ := (isHomeomorph_pairRing ((labelIncidence X).left.app _ l)).surjective p
  exact ⟨t⟩

/-- The pair of the incidence of a label. -/
theorem incidentPair_label (l : (labelsOver X).left _⦋0⦌) :
    incidentPair ((labelIncidence X).left.app _ l) = ((labelIncidenceFunctor X).obj
      (nerveEquiv ((pullback.snd (tupleNerve X) (nerveMap (PresheafElements.proj
        (tupleLabels X)))).app _ l))).1 :=
  congrArg (fun m : (labelsOver X).left ⟶ nerve (operationIncidenceProperty X).FullSubcategory =>
    (nerveEquiv (m.app _ l)).1) (pullback.lift_snd _ _ _)

/-- Over a nonzero algebra the point of a tuple at a label is tight. -/
theorem isTight_incidentPair (l : (labelsOver X).left _⦋0⦌) (hl : l ∈ (nonzeroLabels X).obj _) :
    IsTight X (incidentPair ((labelIncidence X).left.app _ l)) := by
  have h := nonempty_base l ((vertex_mem_fullSubcomplex_iff l).1 hl)
  rw [incidentPair_label] at h ⊢
  exact @isTight_label _ _ _ _ _ h

variable [IsSeparated X.hom]

variable (X) in
/-- Over a nonzero algebra the point of a tuple at a label is a tight incidence. -/
def nonzeroLabelIncidence : (nonzeroLabels X : SSet.{u + 1}) ⟶ (tightIncidences X : SSet.{u + 1}) :=
  SSet.Subcomplex.lift ((nonzeroLabels X).ι ≫ (labelIncidence X).left)
    (range_le_fullSubcomplex _ fun l => isTight_incidentPair l.1 l.2)

/-- The class of a tight pair that is the point of a tuple at a label. -/
theorem tightClasses_label {c : PresheafElements (tupleLabels X)}
    [h : Nonempty (testScheme c.base.1.2).left] {p : (operationPairFunctor X).Elements}
    (hc : p = ((labelIncidenceFunctor X).obj c).1) (hp : IsTight X p) :
    (tightClasses X).obj ⟨p, hp⟩ = (labelClassFunctor X).obj c := by
  subst hc
  exact congrArg
    (fun K : LabelClass X c.base => PresheafElements.mk (P := labelClasses X) c.base ⟨K⟩)
    (tightClass_eq hp (agreement_label_nonempty c.base c.elt.down))

/-- The class of the point of a tuple at a label is that of the label. -/
theorem nonzeroLabelIncidence_class :
    nonzeroLabelIncidence X ≫ classOfTight X = (nonzeroLabels X).ι ≫ (labelClass X).left := by
  have h : (nonzeroLabelIncidence X ≫ classOfTight X) ≫ (classesOver X).hom =
      ((nonzeroLabels X).ι ≫ (labelClass X).left) ≫ (classesOver X).hom := by
    rw [Category.assoc, classOfTight_hom, Category.assoc, Over.w (labelClass X)]
    exact (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Over.w (labelIncidence X))))
  refine (isDiscreteRightFibration_classesOver X).hom_ext h fun l => pullback_app_ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) l) ?_
  have h₁ : classOfTight X ≫ pullback.snd _ _ = tightChains X ≫ nerveMap (tightClasses X) :=
    pullback.lift_snd _ _ _
  have h₂ : (labelClass X).left ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (labelClassFunctor X) := pullback.lift_snd _ _ _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _).trans
    (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) _).symm)
  refine nerveEquiv.injective ?_
  have := nonempty_base l.1 ((vertex_mem_fullSubcomplex_iff l.1).1 l.2)
  rw [incidentPair_label] at this
  exact tightClasses_label (h := this) (incidentPair_label l.1) (isTight_incidentPair l.1 l.2)

variable (X) (W : Prestack k)

omit [IsSeparated X.hom] in
/-- The spaces with a label form a quasicategory. -/
theorem quasicategory_labelledSpace : SSet.Quasicategory (labelledSpace X W) :=
  have := quasicategory_operationTuples X
  have : SSet.Quasicategory (labelsOver X).left :=
    quasicategory_pullback_nerveMap (tupleNerve X) (PresheafElements.proj (tupleLabels X))
  have := SSet.leftFibrations.innerFibration (MorphismProperty.pullback_snd
    (P := SSet.leftHornInclusions.rlp) _ (labelsOver X).hom (leftFibrations_spectralSpace X W))
  SSet.quasicategory_of_innerFibration
    (pullback.snd (spectralSpace X W).hom (labelsOver X).hom)

variable {X W}

/-- The two values at a label agree over the algebras that are not zero. -/
theorem nonzeroPart_pointValue {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W) :
    (nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫ labelledSpace.pointValue f =
      (nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫ labelledSpace.classValue X W := by
  let j : (nonzeroPart (labelledSpace.toAlgebras X W) : SSet.{u + 1}) ⟶ nonzeroLabels X :=
    SSet.Subcomplex.lift ((nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫ pullback.snd _ _)
      (range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff y.1).1 y.2)
  have hj : j ≫ (nonzeroLabels X).ι =
      (nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫ pullback.snd _ _ :=
    SSet.Subcomplex.lift_ι _ _
  have hι : nonzeroLabelIncidence X ≫ (tightIncidences X).ι =
      (nonzeroLabels X).ι ≫ (labelIncidence X).left := SSet.Subcomplex.lift_ι _ _
  let v : (nonzeroPart (labelledSpace.toAlgebras X W) : SSet.{u + 1}) ⟶
      pullback (spectralSpace X W).hom ((tightIncidences X).ι ≫ (operationIncidence X).hom) :=
    pullback.lift ((nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫ pullback.fst _ _)
      (j ≫ nonzeroLabelIncidence X) (by
        rw [Category.assoc, Category.assoc, reassoc_of% hι, Over.w (labelIncidence X),
          reassoc_of% hj, pullback.condition])
  have hv₁ : v ≫ pullback.fst _ _ = (nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫
      pullback.fst _ _ := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd _ _ = j ≫ nonzeroLabelIncidence X := pullback.lift_snd _ _ _
  have h₁ : v ≫ pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) =
      (nonzeroPart (labelledSpace.toAlgebras X W)).ι ≫
        pairsEnd (labelIncidence X) (spectralSpace X W) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pairsEnd, pairsEnd, pullback.lift_fst, pullback.lift_fst]
      exact hv₁
    · rw [Category.assoc, Category.assoc, pairsEnd, pairsEnd, pullback.lift_snd, pullback.lift_snd]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (tightIncidences X).ι) hv₂)).trans ?_
      rw [Category.assoc, hι, reassoc_of% hj]
  rw [labelledSpace.pointValue, ← Category.assoc, ← h₁, Category.assoc, hf, tightValue,
    labelledSpace.classValue, ← Category.assoc, ← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pairsEnd, pullback.lift_fst, hv₁, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pairsEnd, pullback.lift_snd, pullback.lift_snd,
      reassoc_of% hv₂, nonzeroLabelIncidence_class, reassoc_of% hj]

/-- **Values at labels**: the map of neighbourhoods of a tuple with a point of `W` for each class
takes the point of the tuple at a label to the point of `W` at the class of the label, up to a
homotopy over the algebra. -/
theorem exists_labelHomotopy [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hP : PreservesFiniteProductsOfPoints W.obj)
    {f : spectralSpace X W ⟶ representationPoints X W}
    (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
      (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W) :
    ∃ h : labelledSpace X W ⊗ Δ[1] ⟶ W.points, SSet.ι₀ ≫ h = labelledSpace.pointValue f ∧
      SSet.ι₁ ≫ h = labelledSpace.classValue X W ∧
      h ≫ W.proj = fst _ _ ≫ labelledSpace.toAlgebras X W :=
  have := quasicategory_labelledSpace X W
  let ⟨h, h₀, h₁, hh, _⟩ := exists_homotopy_of_restricts (restricts_nonzeroPart hT W.property hP
      (labelledSpace.toAlgebras X W))
    (f := Over.homMk (labelledSpace.pointValue f) (labelledSpace.pointValue_proj f))
    (g := Over.homMk (labelledSpace.classValue X W) (labelledSpace.classValue_proj X W))
    (Over.OverMorphism.ext (nonzeroPart_pointValue hf))
  ⟨h, h₀, h₁, hh⟩

end SatakeTheory
