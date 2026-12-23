import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.LabelledPoints
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.MappingValues
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.MarkedValue

/-!
# The values of points at their labels do not see the orders of operations

A point of a prestack spread over a power of the curve gives a tuple with a map to `W` at every
operation with labels in the power.  The value of this map at a label is that of the given point,
for every operation with this label.  So the values at the labels do not change when the orders of
the operation are turned round.

## Main definitions and results

* `SatakeTheory.MainEquivalence.reverseLabelled`: operations with labels, with their orders turned
  round.
* `SatakeTheory.MainEquivalence.labelledPoint_reverse`: the values at the labels do not change.
* `SatakeTheory.MainEquivalence.reverseLabelled_points`: the same for the dg points.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry SSet.ArrowRetraction
open LanglandsTheory.RanTuples (Labels powerIncidenceSection)
open LanglandsSpectral (Triples tripleAlgebras incidencePoints)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.LabelledOperation (labelledPoint labelledPoint_hom_eq labelTriples
  PowerTriples spreadValue tuples)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {K : SSet.{u + 1}}

section Values

variable {q : K ⟶ (operationTuples X).left} (z : K ⟶ (labelsOver X).left)
  (hz : z ≫ (labelsOver X).hom = q)

/-- The constant triple at a label of a tuple. -/
def labelTriple : K ⟶ Triples q :=
  pullback.lift (𝟙 K) (z ≫ (labelIncidence X).left) ((Category.id_comp _).trans
    (hz.symm.trans ((congrArg (z ≫ ·) (Over.w (labelIncidence X)).symm).trans
      (Category.assoc _ _ _).symm))) ≫ constTriple q (operationIncidence X).hom

theorem labelTriple_point : labelTriple z hz ≫ triplePoint q _ = 𝟙 K := by
  rw [labelTriple, Category.assoc, mappingFibration.constTriple_point, pullback.lift_fst]

theorem labelTriple_arrow :
    labelTriple z hz ≫ tripleArrow q _ = q ≫ ArrowRetraction.constArrow _ := by
  rw [labelTriple, Category.assoc, mappingFibration.constTriple_arrow, pullback.lift_fst_assoc,
    Category.id_comp]

theorem labelTriple_end : labelTriple z hz ≫ tripleEnd q _ = z ≫ (labelIncidence X).left := by
  rw [labelTriple, Category.assoc, mappingFibration.constTriple_end, pullback.lift_snd]

/-- The value at a label is that at its constant triple. -/
theorem lift_valueAtLabel (b : K ⟶ (representationPoints X W).left)
    (hb : b ≫ (representationPoints X W).hom = q) :
    pullback.lift b z (hb.trans hz.symm) ≫ valueAtLabel X W =
      labelTriple z hz ≫ representationValue b hb := by
  let y := z ≫ (labelIncidence X).left
  have hy : q = y ≫ (operationIncidence X).hom :=
    hz.symm.trans ((congrArg (z ≫ ·) (Over.w (labelIncidence X)).symm).trans
      (Category.assoc _ _ _).symm)
  let B : Over.mk q ⟶ representationPoints X W := Over.homMk b hb
  have hB : (𝟙 K ≫ B.left) ≫ (representationPoints X W).hom = y ≫ (operationIncidence X).hom :=
    (congrArg (· ≫ _) (Category.id_comp _)).trans (hb.trans hy)
  have e : labelTriple z hz ≫ mappingFibration.adjunctMap B =
      pullback.lift b y (hb.trans hy) ≫ (mappingFibration.eval (operationIncidence X) _).left := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (mappingFibration.constTriple_adjunctMap B)).trans
        ((lift_uncurry B (𝟙 K) y ((Category.id_comp _).trans hy) hB).trans ?_))
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans
        ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  refine Eq.trans ?_ ((congrArg (· ≫ pullback.fst _ _) e).symm.trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · rw [mappingFibration.pairsEnd, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      pullback.lift_fst]
  · rw [mappingFibration.pairsEnd, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      pullback.lift_snd_assoc]

end Values

variable (X) in
/-- The point at a label does not depend on the orders of operations. -/
theorem reverseLabelsOver_incidencePoints :
    reverseLabelsOver X ≫ (labelIncidence X).left ≫ incidencePoints X =
      (labelIncidence X).left ≫ incidencePoints X := by
  have e : (labelIncidence X).left ≫ incidencePoints X = pullback.snd _ _ ≫
      nerveMap (labelIncidenceFunctor X ⋙ (operationIncidenceProperty X).ι ⋙
        LanglandsSpectral.pairPointFunctor X) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap _)
        (pullback.lift_snd _ _ _)))).trans ?_)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  rw [e, ← Category.assoc, reverseLabelsOver_snd, Category.assoc]
  rfl

section Triples

variable {l l' : K ⟶ nerve (LabelledOperation.{u} n)}
  {σ : K ⟶ (tuplesDeRham X (Labels n)).points} {q q' : K ⟶ (operationTuples X).left}
  (hq : lift l σ ≫ tuples n X = q) (hq' : lift l' σ ≫ tuples n X = q')

/-- The arrows of algebras of a constant triple are constant. -/
theorem labelTriple_labelTriples_algebras {z : K ⟶ (labelsOver X).left}
    (hz : z ≫ (labelsOver X).hom = q) :
    toHomotopy ((labelTriple z hz ≫ labelTriples l σ hq) ≫ tripleArrow σ _) ≫
      (tuplesDeRham X (Labels n)).proj = fst _ _ ≫ σ ≫ (tuplesDeRham X (Labels n)).proj := by
  have hn : q ≫ (operationTuples X).hom ≫ snd _ _ = σ ≫ (tuplesDeRham X (Labels n)).proj := by
    rw [← hq, Category.assoc, ← Category.assoc (tuples n X), LabelledOperation.tuples_hom,
      tensorHom_snd, lift_snd_assoc]
  rw [Category.assoc, toHomotopy_comp, Category.assoc, LabelledOperation.labelTriples_algebras,
    ← Category.assoc, ← toHomotopy_comp, labelTriple_arrow, toHomotopy_comp_constArrow,
    Category.assoc, hn]

/-- The point of the curve of a constant triple is that of its label. -/
theorem labelTriple_labelTriples_end {z : K ⟶ (labelsOver X).left}
    (hz : z ≫ (labelsOver X).hom = q) :
    (labelTriple z hz ≫ labelTriples l σ hq) ≫ tripleEnd σ _ ≫ powerIncidenceSection X n ≫
      incidencePoints X = z ≫ (labelIncidence X).left ≫ incidencePoints X := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (LabelledOperation.labelTriples_end l σ hq)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ incidencePoints X)
    (labelTriple_end z hz)).trans (Category.assoc _ _ _))

/-- **The constant triple at a label**, over the power, does not see the orders of operations. -/
theorem labelTriple_labelTriples {z z' : K ⟶ (labelsOver X).left}
    (hz : z ≫ (labelsOver X).hom = q) (hz' : z' ≫ (labelsOver X).hom = q')
    (h : z' ≫ reverseLabelsOver X = z) :
    labelTriple z' hz' ≫ labelTriples l' σ hq' = labelTriple z hz ≫ labelTriples l σ hq := by
  refine LabelledOperation.powerTriples_hom_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, LabelledOperation.labelTriples_point,
      LabelledOperation.labelTriples_point, labelTriple_point, labelTriple_point]
  · exact (labelTriple_labelTriples_algebras hq' hz').trans
      (labelTriple_labelTriples_algebras hq hz).symm
  · refine (labelTriple_labelTriples_end hq' hz').trans
      (Eq.trans ?_ (labelTriple_labelTriples_end hq hz).symm)
    rw [← h, Category.assoc, reverseLabelsOver_incidencePoints]

end Triples

/-- Operations with labels, with their orders turned round. -/
@[simps obj]
def reverseLabelled (n : ℕ) : LabelledOperation.{u} n ⥤ LabelledOperation.{u} n where
  obj a := ⟨reverseOperation.obj a.operation, a.label, a.cluster⟩
  map f := ⟨reverseOperation.map f.1, f.2⟩
  map_comp f g := Subtype.ext (reverseOperation.map_comp f.1 g.1)

variable (n X) in
/-- The tuples at labels, with the orders of operations turned round. -/
theorem tuples_reverseLabelled : nerveMap (reverseLabelled n) ▷ _ ≫ tuples n X =
    tuples n X ≫ reverseTuples X := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (LabelledOperation.tuples_hom n X)).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (reverseTuples_hom X))).symm))
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (LabelledOperation.tuples_hom n X))).symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
      rfl
    · simp
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (LabelledOperation.tuples_chains n X)).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (reverseTuples_tupleNerve X))).symm))
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (LabelledOperation.tuples_chains n X))).symm
    rfl

section Evaluation

/-- The values at the labels of points with the orders turned round. -/
theorem lift_reverseValued (w : K ⟶ (valuedTuples X W).left) (z : K ⟶ (labelsOver X).left)
    (h : (w ≫ reverseValued X W) ≫ (valuedTuples X W).hom = z ≫ (labelsOver X).hom)
    (h' : w ≫ (valuedTuples X W).hom = (z ≫ reverseLabelsOver X) ≫ (labelsOver X).hom) :
    pullback.lift (w ≫ reverseValued X W) z h ≫ valuedTuples.value X W =
      pullback.lift w (z ≫ reverseLabelsOver X) h' ≫ valuedTuples.value X W := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h₁ := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h) d) y
  have h₂ := fun y => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h) d) y
  have h₁' := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h') d) y
  have h₂' := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h') d) y
  refine variablePower.ev_twist (reverseLabelsOver_hom X) (reverseTuples_comp_self X)
    (reverseTuples_hom_assoc X _) (reverseLabelsOver_comp_self X) ?_ ?_
  · exact (h₁ x).trans (congrArg ((reverseValued X W).app d) (h₁' x)).symm
  · refine (h₂ x).trans (Eq.trans ?_ (congrArg ((reverseLabelsOver X).app d) (h₂' x)).symm)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (reverseLabelsOver_comp_self X) d)
      (z.app d x)).symm

variable (l : K ⟶ nerve (LabelledOperation.{u} n))
  (y : K ⟶ (spreadPrestack X W (Labels n)).points) {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
  (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ) {q : K ⟶ (operationTuples X).left}
  (hq : lift l σ ≫ tuples n X = q)

/-- The values at the labels of the points of a spread prestack. -/
theorem lift_labelledPoint {z : K ⟶ (labelsOver X).left} (hz : z ≫ (labelsOver X).hom = q)
    (h : (labelledPoint l y ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom =
      z ≫ (labelsOver X).hom) :
    pullback.lift (labelledPoint l y ≫ (evaluateLabels X W).left) z h ≫ valuedTuples.value X W =
      (labelTriple z hz ≫ labelTriples l σ hq) ≫ spreadValue y hσ := by
  have hb := labelledPoint_hom_eq l y hσ hq
  refine (lift_evaluateLabels X W _ z (hb.trans hz.symm) h).trans
    ((lift_valueAtLabel z hz _ hb).trans ?_)
  rw [LabelledOperation.representationValue_labelledPoint l y hσ hq, Category.assoc]

include hσ hq in
/-- The values at the labels do not see the orders of operations. -/
theorem lift_labelledPoint_reverse {z : K ⟶ (labelsOver X).left} (hz : z ≫ (labelsOver X).hom = q)
    (h : ((labelledPoint (l ≫ nerveMap (reverseLabelled n)) y ≫ (evaluateLabels X W).left) ≫
      reverseValued X W) ≫ (valuedTuples X W).hom = z ≫ (labelsOver X).hom)
    (h' : (labelledPoint l y ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom =
      z ≫ (labelsOver X).hom) :
    pullback.lift ((labelledPoint (l ≫ nerveMap (reverseLabelled n)) y ≫
        (evaluateLabels X W).left) ≫ reverseValued X W) z h ≫ valuedTuples.value X W =
      pullback.lift (labelledPoint l y ≫ (evaluateLabels X W).left) z h' ≫
        valuedTuples.value X W := by
  have hz' : (z ≫ reverseLabelsOver X) ≫ (labelsOver X).hom = q ≫ reverseTuples X := by
    rw [Category.assoc, reverseLabelsOver_hom, ← Category.assoc, hz]
  have hq' : lift (l ≫ nerveMap (reverseLabelled n)) σ ≫ tuples n X = q ≫ reverseTuples X := by
    rw [← hq, Category.assoc, ← tuples_reverseLabelled, lift_whiskerRight_assoc]
  have hb : (labelledPoint (l ≫ nerveMap (reverseLabelled n)) y ≫ (evaluateLabels X W).left) ≫
      (valuedTuples X W).hom = (z ≫ reverseLabelsOver X) ≫ (labelsOver X).hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (evaluateLabels X W))).trans
      ((labelledPoint_hom_eq _ y hσ hq').trans hz'.symm))
  rw [lift_reverseValued _ z h hb, lift_labelledPoint _ y hσ hq' hz' hb,
    lift_labelledPoint l y hσ hq hz h', labelTriple_labelTriples hq hq' hz hz']
  rw [Category.assoc, reverseLabelsOver_comp_self, Category.comp_id]

/-- **The values at the labels** of the points of a spread prestack do not see the orders of
operations. -/
theorem labelledPoint_reverse : (labelledPoint (l ≫ nerveMap (reverseLabelled n)) y ≫
    (evaluateLabels X W).left) ≫ reverseValued X W =
      labelledPoint l y ≫ (evaluateLabels X W).left := by
  let σ := y ≫ Prestack.Hom.points (spreadProj X W _)
  let q := lift l σ ≫ tuples n X
  have hq' : lift (l ≫ nerveMap (reverseLabelled n)) σ ≫ tuples n X = q ≫ reverseTuples X := by
    rw [Category.assoc, ← tuples_reverseLabelled, lift_whiskerRight_assoc]
  have e {l' : K ⟶ nerve (LabelledOperation.{u} n)} :
      (labelledPoint l' y ≫ (evaluateLabels X W).left) ≫ (valuedTuples X W).hom =
        lift l' σ ≫ tuples n X :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (evaluateLabels X W))).trans
      (labelledPoint_hom_eq _ y rfl rfl))
  have e' : ((labelledPoint (l ≫ nerveMap (reverseLabelled n)) y ≫ (evaluateLabels X W).left) ≫
      reverseValued X W) ≫ (valuedTuples X W).hom = q := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (variablePower.twist_hom
      (reverseLabelsOver_hom X) (reverseTuples_comp_self X) (reverseTuples_hom_assoc X _))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ reverseTuples X)
          (e.trans hq')).trans ?_)))
    rw [Category.assoc, reverseTuples_comp_self, Category.comp_id]
  refine variablePower.ext_of_evalMap e' e ?_
  let x : pullback q (labelsOver X).hom ⟶ K := pullback.fst _ _
  have h₁ : x ≫ (labelledPoint (l ≫ nerveMap (reverseLabelled n)) y ≫
      (evaluateLabels X W).left) ≫ reverseValued X W =
        (labelledPoint ((x ≫ l) ≫ nerveMap (reverseLabelled n)) (x ≫ y) ≫
          (evaluateLabels X W).left) ≫ reverseValued X W := by
    rw [Category.assoc x l, ← LabelledOperation.comp_labelledPoint]
    simp only [Category.assoc]
  have h₂ : x ≫ labelledPoint l y ≫ (evaluateLabels X W).left =
      labelledPoint (x ≫ l) (x ≫ y) ≫ (evaluateLabels X W).left := by
    rw [← LabelledOperation.comp_labelledPoint, Category.assoc]
  have hc := pullback.condition (f := q) (g := (labelsOver X).hom)
  have w₁ := (congrArg (· ≫ (valuedTuples X W).hom) h₁).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e').trans hc))
  have w₂ := (congrArg (· ≫ (valuedTuples X W).hom) h₂).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) e).trans hc))
  have hq : lift (x ≫ l) (x ≫ σ) ≫ tuples n X = x ≫ q := by
    rw [← comp_lift, Category.assoc]
  refine Eq.trans ?_ ((lift_labelledPoint_reverse (x ≫ l) (x ≫ y) (Category.assoc _ _ _) hq
    hc.symm w₁ w₂).trans ?_)
  · exact congrArg (· ≫ valuedTuples.value X W) (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (h₁.trans (pullback.lift_fst _ _ _).symm))
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  · exact congrArg (· ≫ valuedTuples.value X W) (pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans (h₂.symm.trans (pullback.lift_fst _ _ _).symm))
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))

end Evaluation

variable (n X W) in
/-- **The values at the labels of the dg points** of a spread prestack do not see the orders of
operations. -/
theorem reverseLabelled_points : nerveMap (reverseLabelled n) ▷ _ ≫
    LabelledOperation.points n X W ≫
      dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W) ≫
        dgPointsOverMap (reverseValued X W) (reverseValued_toAlgebras X W) =
    LabelledOperation.points n X W ≫
      dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W) := by
  have hp : LabelledOperation.points n X W ≫ pullback.fst _ _ =
    labelledPoint (fst _ _) (snd _ _ ≫ Prestack.dgPoints.point _) := pullback.lift_fst _ _ _
  refine pullback.hom_ext ?_ ?_
  · simp only [dgPointsOverMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [reassoc_of% hp, ← Category.assoc, LabelledOperation.comp_labelledPoint, whiskerRight_fst,
      whiskerRight_snd_assoc, ← Category.assoc, labelledPoint_reverse, reassoc_of% hp]
  · simp only [dgPointsOverMap, Category.assoc, pullback.lift_snd]
    rw [LabelledOperation.points_algebra, whiskerRight_snd_assoc]

end SatakeTheory.MainEquivalence
