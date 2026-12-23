import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.OneLabelValue
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerMaps
import Canon.Lemmas.SatakeTheory.Unique.Representations.OneLabelPart
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Evaluation

/-!
# The value of a representation at the only label

Over the colour with one label the value at the marked point of a map to `W` from the formal
neighbourhood of a tuple is its value at the only label.

## Main result

* `SatakeTheory.markedEvaluation_powerEval`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- The values of a restricted map to a power. -/
theorem variablePower.lift_ev {N S A W T K : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A}
    (f : T ⟶ variablePower p a q) {t : T ⟶ S} (hf : f ≫ hom p a q = t) (x : K ⟶ T) (z : K ⟶ N)
    (h : x ≫ t = z ≫ p) (h' : (x ≫ f) ≫ hom p a q = z ≫ p) :
    pullback.lift (x ≫ f) z h' ≫ ev p a q = pullback.lift x z h ≫ evalMap f hf := by
  rw [evalMap, ← Category.assoc]
  refine congrArg (· ≫ ev p a q) (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

section Values

variable {K : SSet.{u + 1}} (t : K ⟶ (representationPoints X W).left) (z : K ⟶ (labelsOver X).left)
  (h : t ≫ (representationPoints X W).hom = z ≫ (labelsOver X).hom)

/-- The value of the evaluation at a label. -/
theorem lift_evaluateLabels (h' : (t ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom =
      z ≫ (labelsOver X).hom) :
    pullback.lift (t ≫ (evaluateLabels X W).left) z h' ≫ valuedTuples.value X W =
      pullback.lift t z h ≫ valueAtLabel X W :=
  (variablePower.lift_ev (a := operationTuples.toAlgebras X) (q := W.proj)
    (evaluateLabels X W).left (Over.w (evaluateLabels X W)) t z h h').trans
      (congrArg (pullback.lift t z h ≫ ·)
        ((variablePower.eq_lift_iff _ (valueAtLabel_proj X W)).1 rfl))

end Values

/-- The value at a marked point is the value at its label. -/
theorem markedValue_eq (n : ℕ) (i : Fin (n + 1)) : markedValue X W n i =
    pullback.lift (wholePartPoints.point X W n) (wholeLabel _ _ (wholePartPoints_condition W) i)
      (wholeLabel_hom _ _ _ i).symm ≫ valueAtLabel X W := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).symm
  · refine (pullback.lift_snd _ _ _).trans ((markedPoint_eq W i).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd_assoc _ _ _ _))).symm

/-- The values at the only label of the points over one label. -/
def wholeValues : wholePartPoints X W 0 ⟶
    partPoints (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫
      valuedTuples.toOperation X W) (wholeVertex 0) :=
  partPoints.map (dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W)) (by
    rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, evaluateLabels_toOperation])
      (wholeVertex 0)

/-- The points over the colour with one label have one label. -/
theorem wholeVertex_mem : wholeVertex 0 ∈ (chainsInto (pullback.fst _ (toAnimated k) ≫
    valuedTuples.toOperation X W) (dgPart (valuedTuples.toAlgebras X W)
      (oneLabelPart X W))).obj (op ⦋0⦌) :=
  mem_chainsInto_oneLabelPart fun _ _ => rfl

/-- A point over one label, in the part with one label. -/
@[reducible] def onlyPoint : wholePartPoints X W 0 ⟶ (oneLabelPart X W : SSet.{u + 1}) :=
  wholeValues X W ≫ partPoints.toPart (wholeVertex_mem X W) ≫ Subcomplex.fromPreimage _ _

/-- The values of a point over one label. -/
theorem onlyPoint_ι : onlyPoint X W ≫ (oneLabelPart X W).ι =
    wholePartPoints.point X W 0 ≫ (evaluateLabels X W).left := by
  have h : wholeValues X W ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W) :=
    pullback.lift_snd _ _ _
  have h' : (wholeValues X W ≫ pullback.snd _ _) ≫ pullback.fst _ _ =
      wholePartPoints.point X W 0 ≫ (evaluateLabels X W).left := by
    rw [h, Category.assoc, dgPointsOverMap, pullback.lift_fst, Category.assoc]
  exact h'

/-- **The value at the marked point** is the value at the only label. -/
theorem markedValue_eq_onlyValue : markedValue X W 0 0 = onlyPoint X W ≫ onlyValue X W := by
  let z : wholePartPoints X W 0 ⟶ (labelsOver X).left := onlyPoint X W ≫
    Subcomplex.fromPreimage _ _ ≫ preimageSection (isDiscreteRightFibration_labelsOver X)
  have hp : (wholePartPoints.point X W 0 ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom =
      wholePartPoints.point X W 0 ≫ (representationPoints X W).hom :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (evaluateLabels X W)))
  have hz : wholeLabel _ _ (wholePartPoints_condition W) 0 = z := by
    refine hom_ext_of_onePreimage (isDiscreteRightFibration_labelsOver X)
      (onlyPoint X W ≫ Subcomplex.fromPreimage _ _) ?_ ?_
    · refine (wholeLabel_hom _ _ (wholePartPoints_condition W) 0).trans (hp.symm.trans ?_)
      exact (congrArg (· ≫ (valuedTuples X W).hom) (onlyPoint_ι X W)).symm
    · simp only [z, Category.assoc, preimageSection_comp]
  have h : (wholePartPoints.point X W 0 ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom =
      z ≫ (labelsOver X).hom :=
    hp.trans ((wholeLabel_hom _ _ (wholePartPoints_condition W) 0).symm.trans
      (congrArg (· ≫ (labelsOver X).hom) hz))
  rw [markedValue_eq]
  refine Eq.trans ?_ ((lift_evaluateLabels X W _ z (hp.symm.trans h) h).symm.trans ?_)
  · congr 1
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, pullback.lift_snd, hz]
  · refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ valuedTuples.value X W) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (onlyPoint X W ≫ ·) (pullback.lift_fst _ _ _)).trans (onlyPoint_ι X W))).symm
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (onlyPoint X W ≫ ·) (pullback.lift_snd _ _ _))).symm

/-- **The values at the marked points** over one label are the value at the only label. -/
theorem markedEvaluation_powerEval : markedEvaluation X W 0 ≫
    Prestack.dgPointsMap (ObjectProperty.homMk (powerEval W 1 0) : prestackPower W 1 ⟶ W) =
      wholeValues X W ≫ partPoints.toPart (wholeVertex_mem X W) ≫
        dgValue _ (onlyValue_proj X W) := by
  refine (cancel_mono (Prestack.dgPoints W).ι).1 ?_
  have h := congrArg (fun g => g.left) (powerLift_powerEval (W := W)
    (T := Over.mk (wholePartPoints.algebra X W 0 ≫ toAnimated k))
    (fun i => Over.homMk (markedValue X W 0 i) (markedValue_proj X W 0 i)) 0)
  refine Eq.trans (b := lift (markedValue X W 0 0) (wholePartPoints.algebra X W 0)) ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (markedEvaluation X W 0 ≫ ·)
      (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (powerPoints_ι _ _ (markedValue_proj X W 0))).trans ((lift_whiskerRight _ _ _).trans
          (congrArg (lift · _) h)))))
  · have e : wholeValues X W ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
        wholePartPoints.algebra X W 0 :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _)
        (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (pullback.snd _ _ ≫ ·) (pullback.lift_snd _ _ _))))
    rw [markedValue_eq_onlyValue, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      dgValue, Subcomplex.lift_ι, comp_lift, comp_lift]
    exact congrArg (lift _) e.symm

end SatakeTheory
