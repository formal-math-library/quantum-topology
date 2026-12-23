import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.LabelledTriples
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.RepresentationGraphs

/-!
# Points of spread prestacks at operations with labels

A point of a prestack spread over a power of the curve is a tuple with a map out of its formal
neighbourhood.  At an operation with labels in the power it gives the tuple of the entries at the
labels with the restriction of this map, a point of the spaces on which representations live.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.LabelledOperation.labelledPoint`: the points, for families.
* `SatakeTheory.CoarseFunctor.LabelledOperation.points`: the points, with
  `LabelledOperation.points_relabel` and `LabelledOperation.points_whole`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry SSet.ArrowRetraction
open LanglandsTheory.RanTuples (Labels powerIncidenceMap powerIncidenceSection powerSection
  spreadRestriction)
open LanglandsSpectral (Triples tripleAlgebras incidencePoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor.LabelledOperation

section Construction

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {K M : SSet.{u + 1}}

/-- The map to `W` of a family of points of the spread prestack, on the triples over its tuples. -/
def spreadValue (y : K ⟶ (spreadPrestack X W (Labels n)).points)
    {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ) : PowerTriples σ ⟶ W.points :=
  mappingFibration.adjunctMap (T := Over.mk σ) (N := incidenceDeRham X (Labels n))
    (W := targetOverTuples X W (Labels n)) (Over.homMk y hσ) ≫ pullback.fst _ _

/-- Its algebras are those at the ends of the triples. -/
theorem spreadValue_proj (y : K ⟶ (spreadPrestack X W (Labels n)).points)
    {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ) :
    spreadValue y hσ ≫ W.proj =
      ι₁ ≫ toHomotopy (tripleArrow σ (incidenceDeRham X (Labels n)).hom) ≫
        (tuplesDeRham X (Labels n)).proj := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ (tuplesDeRham X (Labels n)).proj)
    ((mappingFibration.adjunctMap_hom _).trans ?_)
  exact (tripleArrow_comp _ _).symm.trans (comp_target _)

/-- It is natural in the family. -/
theorem spreadValue_comp (c : M ⟶ K) (y : K ⟶ (spreadPrestack X W (Labels n)).points)
    {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ) :
    spreadValue (c ≫ y) ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) hσ)) =
      arrowTriplesMap c rfl _ ≫ spreadValue y hσ :=
  (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_comp
    (Over.homMk c rfl : Over.mk (c ≫ σ) ⟶ Over.mk σ) (Over.homMk y hσ))).trans
      (Category.assoc _ _ _)

/-- Families of points over the operations are determined by their tuples and their maps to `W`. -/
theorem eq_of_representationValue {b b' : K ⟶ (representationPoints X W).left}
    {q : K ⟶ (operationTuples X).left} (hb : b ≫ (representationPoints X W).hom = q)
    (hb' : b' ≫ (representationPoints X W).hom = q)
    (h : representationValue b hb = representationValue b' hb') : b = b' :=
  congrArg CommaMorphism.left (hom_ext_adjunctMap_fst (T := Over.mk (operationTuples.toAlgebras X))
    (a := Over.homMk b hb) (b := Over.homMk b' hb') h)

/-- The map to `W` of a restricted family of points over the operations. -/
theorem representationValue_comp (c : M ⟶ K) (b : K ⟶ (representationPoints X W).left)
    {q : K ⟶ (operationTuples X).left} (hb : b ≫ (representationPoints X W).hom = q) :
    representationValue (c ≫ b) ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) hb)) =
      arrowTriplesMap c rfl _ ≫ representationValue b hb :=
  (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_comp
    (Over.homMk c rfl : Over.mk (c ≫ q) ⟶ Over.mk q) (Over.homMk b hb))).trans
      (Category.assoc _ _ _)

section

variable (l : K ⟶ nerve (LabelledOperation.{u} n)) (σ : K ⟶ (tuplesDeRham X (Labels n)).points)
  {q : K ⟶ (operationTuples X).left} (hq : lift l σ ≫ tuples n X = q)

/-- The triples over the tuples at labels, as triples over the power. -/
def labelTriples : Triples q ⟶ PowerTriples σ :=
  (exists_powerTriples l σ hq).choose

/-- They keep the points. -/
theorem labelTriples_point : labelTriples l σ hq ≫ triplePoint σ _ = triplePoint q _ :=
  (exists_powerTriples l σ hq).choose_spec.1

/-- They keep the arrows of algebras. -/
theorem labelTriples_algebras : toHomotopy (labelTriples l σ hq ≫ tripleArrow σ _) ≫
    (tuplesDeRham X (Labels n)).proj = tripleAlgebras q :=
  (exists_powerTriples l σ hq).choose_spec.2.1

/-- They keep the points of the curve. -/
theorem labelTriples_end : labelTriples l σ hq ≫ tripleEnd σ _ ≫ powerIncidenceSection X n ≫
    incidencePoints X = tripleEnd q _ ≫ incidencePoints X :=
  (exists_powerTriples l σ hq).choose_spec.2.2

/-- They are natural in the family. -/
theorem labelTriples_natural (c : M ⟶ K) (hq' : lift (c ≫ l) (c ≫ σ) ≫ tuples n X = c ≫ q) :
    labelTriples (c ≫ l) (c ≫ σ) hq' ≫ arrowTriplesMap c rfl _ =
      arrowTriplesMap c rfl _ ≫ labelTriples l σ hq := by
  let F := arrowTriplesMap (q := σ) c rfl (incidenceDeRham X (Labels n)).hom
  let G := arrowTriplesMap (q := q) c rfl (operationIncidence X).hom
  refine powerTriples_hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ F _).trans ((congrArg (_ ≫ ·) (arrowTriplesMap_point _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ c) (labelTriples_point _ _ hq'))).trans ?_
    exact (arrowTriplesMap_point c rfl _).symm.trans ((congrArg (G ≫ ·)
      (labelTriples_point l σ hq).symm).trans (Category.assoc _ _ _).symm)
  · refine (congrArg (fun t => toHomotopy t ≫ _) ((Category.assoc _ F _).trans (congrArg (_ ≫ ·)
      (arrowTriplesMap_arrow _ _ _)))).trans ((labelTriples_algebras _ _ hq').trans ?_)
    refine (congrArg (fun t => toHomotopy t ≫ (operationTuples X).hom ≫ snd _ _)
      (arrowTriplesMap_arrow c rfl _).symm).trans ((congrArg (· ≫ _) (toHomotopy_comp G _)).trans
        ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (G ▷ Δ[1] ≫ ·) (labelTriples_algebras l σ hq).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact (toHomotopy_comp G _).symm.trans (congrArg toHomotopy (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ F _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (arrowTriplesMap_end _ _ _)))).trans ((labelTriples_end _ _ hq').trans ?_))
    refine (congrArg (· ≫ incidencePoints X) (arrowTriplesMap_end c rfl _).symm).trans
      ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (G ≫ ·) (labelTriples_end l σ hq).symm).trans (Category.assoc _ _ _).symm

end

section

variable (l : K ⟶ nerve (LabelledOperation.{u} n))
  (y : K ⟶ (spreadPrestack X W (Labels n)).points)

/-- **The points of the spread prestack at operations with labels**: the tuple at the labels, with
the map to `W` on its triples. -/
def labelledPoint : K ⟶ (representationPoints X W).left :=
  (mappingFibration.ofAdjunct (T := Over.mk (lift l (y ≫ Prestack.Hom.points (spreadProj X W _)) ≫
      tuples n X)) (N := operationIncidence X)
      (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj)
    (Over.homMk (pullback.lift (labelTriples l _ rfl ≫ spreadValue y rfl)
      (tripleEnd _ _ ≫ (operationIncidence X).hom) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadValue_proj y rfl)).trans ?_)
        rw [← ι₁_comp_assoc]
        refine (congrArg (ι₁ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (toHomotopy_comp _ _).symm).trans (labelTriples_algebras _ _ _)))).trans ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (LanglandsSpectral.tripleEnd_hom _).symm).trans (Category.assoc _ _ _))))
      (pullback.lift_snd _ _ _))).left

/-- Its tuple. -/
theorem labelledPoint_hom : labelledPoint l y ≫ (representationPoints X W).hom =
    lift l (y ≫ Prestack.Hom.points (spreadProj X W _)) ≫ tuples n X :=
  Over.w _

variable {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
  (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ) {q : K ⟶ (operationTuples X).left}
  (hq : lift l σ ≫ tuples n X = q)

include hσ hq in
/-- Its tuple, for given tuples. -/
theorem labelledPoint_hom_eq : labelledPoint l y ≫ (representationPoints X W).hom = q := by
  rw [← hq, ← hσ, labelledPoint_hom]

/-- Its map to `W`. -/
theorem representationValue_labelledPoint :
    representationValue (labelledPoint l y) (labelledPoint_hom_eq l y hσ hq) =
      labelTriples l σ hq ≫ spreadValue y hσ := by
  subst hσ hq
  exact (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_ofAdjunct _)).trans
    (pullback.lift_fst _ _ _)

/-- **It is natural in the family.** -/
theorem comp_labelledPoint (c : M ⟶ K) :
    c ≫ labelledPoint l y = labelledPoint (c ≫ l) (c ≫ y) := by
  let σ := y ≫ Prestack.Hom.points (spreadProj X W _)
  have hσ : (c ≫ y) ≫ Prestack.Hom.points (spreadProj X W _) = c ≫ σ := Category.assoc _ _ _
  have hq : lift (c ≫ l) (c ≫ σ) ≫ tuples n X = c ≫ lift l σ ≫ tuples n X :=
    (congrArg (· ≫ tuples n X) (comp_lift c l σ).symm).trans (Category.assoc _ _ _)
  refine eq_of_representationValue _ (labelledPoint_hom_eq _ _ hσ hq)
    ((representationValue_comp c _ (labelledPoint_hom l y)).trans ?_)
  refine Eq.trans ?_ (representationValue_labelledPoint _ _ hσ hq).symm
  refine (congrArg (arrowTriplesMap c rfl _ ≫ ·)
    (representationValue_labelledPoint l y rfl rfl)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spreadValue y rfl)
    (labelTriples_natural l σ rfl c hq).symm).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (labelTriples _ _ hq ≫ ·) (spreadValue_comp c y rfl).symm

end

section

variable {m : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (l : K ⟶ nerve (LabelledOperation.{u} m))
  (y : K ⟶ (spreadPrestack X W (Labels n)).points)

/-- The map on labels of tuples. -/
abbrev onLabels : Labels.{u} m → Labels.{u} n :=
  fun i => ULift.up (φ i.down)

/-- The triples over tuples restricted along a diagonal, as triples over the tuples. -/
abbrev diagonalTriples (σ : K ⟶ (tuplesDeRham X (Labels n)).points) :
    PowerTriples (σ ≫ Prestack.Hom.points (tuplesDiagonal X (onLabels φ))) ⟶ PowerTriples σ :=
  pushTriples (T := (tuplesDeRham X (Labels m)).obj) (T' := (tuplesDeRham X (Labels n)).obj)
    (isDiscreteLeftFibration_tuplesDiagonal X (onLabels φ)) (incidenceRestrict X (onLabels φ)) σ

/-- The map to `W` of points moved along a diagonal. -/
theorem spreadValue_diagonal {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ)
    (hσ' : (y ≫ Prestack.Hom.points (spreadDiagonal X W (onLabels φ))) ≫
      Prestack.Hom.points (spreadProj X W _) =
        σ ≫ Prestack.Hom.points (tuplesDiagonal X (onLabels φ))) :
    spreadValue _ hσ' = diagonalTriples φ σ ≫ spreadValue y hσ := by
  let f : Over.mk σ ⟶ mappingFibration (incidenceDeRham X (Labels n))
    (targetOverTuples X W (Labels n)) := Over.homMk y hσ
  have e : (Over.homMk _ hσ' : Over.mk _ ⟶ mappingFibration (incidenceDeRham X (Labels m))
      (targetOverTuples X W (Labels m))) =
      (Over.map (Prestack.Hom.points (tuplesDiagonal X (onLabels φ)))).map f ≫
        mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X (onLabels φ))
          (incidenceRestrict X (onLabels φ)) (targetRestrict X W (onLabels φ)) :=
    Over.OverMorphism.ext rfl
  refine (congrArg (fun t => mappingFibration.adjunctMap t ≫ pullback.fst _ _) e).trans
    ((congrArg (· ≫ pullback.fst _ _) (adjunctMap_pushBase _ _ _ f)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))))

/-- The triples at labels followed by a map of labels. -/
theorem labelTriples_relabel {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    {q : K ⟶ (operationTuples X).left}
    (hq : lift (l ≫ nerveMap (relabel φ)) σ ≫ tuples n X = q)
    (hq' : lift l (σ ≫ Prestack.Hom.points (tuplesDiagonal X (onLabels φ))) ≫ tuples m X = q) :
    labelTriples l _ hq' ≫ diagonalTriples φ σ = labelTriples _ σ hq := by
  let F := diagonalTriples φ σ
  have hF {j : ℕ} : powerIncidenceSection X j ≫ incidencePoints X = _ :=
    powerIncidenceMap_points (X := X) (n := j)
  refine powerTriples_hom_ext ?_ ?_ ?_
  · exact (Category.assoc _ F _).trans ((congrArg (_ ≫ ·) (pushTriples_point _ _ σ)).trans
      ((labelTriples_point l _ hq').trans (labelTriples_point _ σ hq).symm))
  · refine (congrArg (· ≫ _) ((congrArg toHomotopy (Category.assoc _ F _)).trans
      (toHomotopy_comp _ _))).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (toHomotopy_comp F _)).trans
      ((Category.assoc _ _ _).trans (pushTriples_algebras _ _ σ
        (Prestack.Hom.points_proj (tuplesDiagonal X (onLabels φ))))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toHomotopy_comp _ _).symm).trans
      ((labelTriples_algebras l _ hq').trans (labelTriples_algebras _ σ hq).symm))
  · refine Eq.trans ?_ ((labelTriples_end l _ hq').trans (labelTriples_end _ σ hq).symm)
    refine (Category.assoc _ F _).trans (congrArg (_ ≫ ·) ?_)
    rw [hF, hF]
    refine ((congrArg (F ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ LanglandsTheory.ModuleLabels.curvePoints X) (pushTriples_end _ _ σ
        (incidenceRestrict_incidencePoint X (onLabels φ)))).trans (Category.assoc _ _ _))

/-- **Labels followed by a map of labels** restrict the points along the diagonal. -/
theorem labelledPoint_relabel : labelledPoint (l ≫ nerveMap (relabel φ)) y =
    labelledPoint l (y ≫ Prestack.Hom.points (spreadDiagonal X W (onLabels φ))) := by
  let σ := y ≫ Prestack.Hom.points (spreadProj X W _)
  let δ := Prestack.Hom.points (tuplesDiagonal X (onLabels φ))
  have hσ : (y ≫ Prestack.Hom.points (spreadDiagonal X W (onLabels φ))) ≫
      Prestack.Hom.points (spreadProj X W _) = σ ≫ δ :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (Over.w (mappingFibration.pushBase
      (isDiscreteLeftFibration_tuplesDiagonal X (onLabels φ)) (incidenceRestrict X (onLabels φ))
        (targetRestrict X W (onLabels φ))))).trans (Category.assoc _ _ _).symm)
  have hq : lift l (σ ≫ δ) ≫ tuples m X = lift (l ≫ nerveMap (relabel φ)) σ ≫ tuples n X := by
    have h := congrArg (lift l σ ≫ ·) (tuples_relabel n φ X)
    simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc] at h
    exact h.symm
  refine eq_of_representationValue (labelledPoint_hom _ _) (labelledPoint_hom_eq _ _ hσ hq)
    ((representationValue_labelledPoint _ _ rfl rfl).trans
      (Eq.trans ?_ (representationValue_labelledPoint _ _ hσ hq).symm))
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (spreadValue_diagonal φ y rfl hσ)).symm
  exact (congrArg (· ≫ _) (labelTriples_relabel φ l rfl hq).symm).trans (Category.assoc _ _ _)

end

section

variable (y : K ⟶ (spreadPrestack X W (Labels n)).points)

/-- The identity operation of a colour, over any simplicial set. -/
abbrev wholeChain (n : ℕ) (K : SSet.{u + 1}) : K ⟶ nerve (LabelledOperation.{u} n) :=
  SSet.const (nerveEquiv.symm (whole n))

/-- At the identity operation the tuples are those of the power. -/
theorem lift_wholeChain_tuples (σ : K ⟶ (tuplesDeRham X (Labels n)).points) :
    lift (wholeChain n K) σ ≫ tuples n X = σ ≫ powerSection X n := by
  refine (congrArg (· ≫ tuples n X) ?_).trans ((Category.assoc _ _ _).trans
    (congrArg (σ ≫ ·) (tuples_whole n X)))
  exact (congrArg₂ lift (SSet.comp_const _ _).symm (Category.comp_id _).symm).trans
    (comp_lift _ _ _).symm

/-- At the identity operation the triples are those over the power. -/
theorem alongTriples_labelTriples (σ : K ⟶ (tuplesDeRham X (Labels n)).points) :
    mappingFibration.alongTriples (powerSection X n) (powerIncidenceMap X n) σ _ rfl ≫
      labelTriples _ σ (lift_wholeChain_tuples σ) = 𝟙 _ := by
  let A := mappingFibration.alongTriples (powerSection X n) (powerIncidenceMap X n) σ _ rfl
  refine powerTriples_hom_ext ?_ ?_ ?_
  · refine (Category.assoc A _ _).trans ((congrArg (A ≫ ·) (labelTriples_point _ σ _)).trans ?_)
    exact (LanglandsSpectral.alongTriples_point _ _ _ _ _).trans (Category.id_comp _).symm
  · refine (congrArg (· ≫ _) ((congrArg toHomotopy (Category.assoc A _ _)).trans
      (toHomotopy_comp A _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (labelTriples_algebras _ σ _)).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((toHomotopy_comp A _).symm.trans
      ((congrArg toHomotopy (LanglandsSpectral.alongTriples_arrow _ _ _ _ _)).trans
        (toHomotopy_comp_ihom_map _ _)))).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg₂ (toHomotopy · ≫ ·) (Category.id_comp _).symm
      (LanglandsTheory.RanTuples.powerSection_toAlgebras X n)
  · refine (Category.assoc A _ _).trans ((congrArg (A ≫ ·) (labelTriples_end _ σ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ incidencePoints X)
      (LanglandsSpectral.alongTriples_end _ _ _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
    exact (Category.id_comp _).symm

/-- **At the identity operation** the restriction to the power gives back the points. -/
theorem labelledPoint_whole {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (hσ : y ≫ Prestack.Hom.points (spreadProj X W _) = σ)
    (hb : labelledPoint (wholeChain n K) y ≫ (representationPoints X W).hom =
      σ ≫ powerSection X n) :
    pullback.lift _ σ hb ≫ (spreadRestriction X W n).left = y := by
  refine congrArg CommaMorphism.left (hom_ext_adjunctMap_fst (T := (tuplesDeRham X (Labels n)).obj)
    (b := Over.homMk y hσ) ((adjunctMap_spreadRestriction _ hb).trans ?_))
  refine (congrArg (_ ≫ ·) (representationValue_labelledPoint _ y hσ
    (lift_wholeChain_tuples σ))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spreadValue y hσ)
    (alongTriples_labelTriples σ)).trans (Category.id_comp _))

end

end Construction

variable {k : Type u} [Field k] (n : ℕ) (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The points of a prestack spread over a power, at operations with labels in the power**: a
point is a tuple with a map to `W` from its formal neighbourhood, which restricts to that of the
entries at the labels. -/
def points : nerve (LabelledOperation.{u} n) ⊗
    (Prestack.dgPoints (spreadPrestack X W (Labels n)) : SSet.{u + 1}) ⟶
      pullback (representationPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift (labelledPoint (fst _ _) (snd _ _ ≫ Prestack.dgPoints.point _))
    (snd _ _ ≫ Prestack.dgPoints.algebra _) (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (labelledPoint_hom _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ snd _ _) (tuples_hom n X)).trans (tensorHom_snd _ _)))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
        (Category.assoc _ _ _).symm))
      exact congrArg (snd _ _ ≫ ·) (Prestack.isPullback_dgPoints (spreadPrestack X W (Labels n))).w)

/-- They keep the operations. -/
theorem points_toOperation :
    points n X W ≫ pullback.fst _ _ ≫ representationPoints.toOperation X W =
      fst _ _ ≫ nerveMap (forget n) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (labelledPoint_hom _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) (tuples_hom n X)).trans (tensorHom_fst _ _)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _))

/-- They keep the dg algebras. -/
theorem points_algebra :
    points n X W ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra _ :=
  pullback.lift_snd _ _ _

variable {n}

section

variable {X W} {K : SSet.{u + 1}} (c : K ⟶ nerve (LabelledOperation.{u} n))
  (y : K ⟶ (Prestack.dgPoints (spreadPrestack X W (Labels n)) : SSet.{u + 1}))

/-- A family of these points. -/
theorem lift_points : lift c y ≫ points n X W ≫ pullback.fst _ _ =
    labelledPoint c (y ≫ Prestack.dgPoints.point _) := by
  refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((comp_labelledPoint _ _ _).trans ?_)
  exact congrArg₂ labelledPoint (lift_fst _ _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _)))

/-- **The maps out of triples** of these points are those of the given ones. -/
theorem representationValue_points {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (hσ : (y ≫ Prestack.dgPoints.point _) ≫ Prestack.Hom.points (spreadProj X W _) = σ)
    {q : K ⟶ (operationTuples X).left} (hq : lift c σ ≫ tuples n X = q)
    (h : (lift c y ≫ points n X W ≫ pullback.fst _ _) ≫ (representationPoints X W).hom = q)
    {P : Triples q ⟶ PowerTriples σ} (h₁ : P ≫ triplePoint σ _ = triplePoint q _)
    (h₂ : toHomotopy (P ≫ tripleArrow σ _) ≫ (tuplesDeRham X (Labels n)).proj = tripleAlgebras q)
    (h₃ : P ≫ tripleEnd σ _ ≫ powerIncidenceSection X n ≫ incidencePoints X =
      tripleEnd q _ ≫ incidencePoints X) :
    representationValue _ h = P ≫ spreadValue _ hσ := by
  obtain rfl : P = labelTriples c σ hq := powerTriples_hom_ext
    (h₁.trans (labelTriples_point c σ hq).symm) (h₂.trans (labelTriples_algebras c σ hq).symm)
    (h₃.trans (labelTriples_end c σ hq).symm)
  rw [← representationValue_labelledPoint c _ hσ hq]
  congr 1
  exact lift_points c y

end

variable {m : ℕ} (φ : Fin (m + 1) → Fin (n + 1))

/-- **They are natural in the labels.** -/
theorem points_relabel : nerveMap (relabel φ) ▷ _ ≫ points n X W =
    nerve (LabelledOperation m) ◁ Prestack.dgPointsMap
      (spreadDiagonal X W fun i : Labels m => ULift.up (φ i.down)) ≫ points m X W := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    refine (comp_labelledPoint _ _ _).trans (Eq.trans ?_ (comp_labelledPoint _ _ _).symm)
    rw [whiskerRight_fst, whiskerRight_snd_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
      labelledPoint_relabel, Prestack.dgPointsMap_point, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (points_algebra n X W)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (points_algebra m X W))).symm
    rw [whiskerRight_snd_assoc, whiskerLeft_snd_assoc, Prestack.dgPointsMap_algebra]

/-- **At the identity operation of a colour** they are sent to themselves by the restriction of the
points over the colour to the power. -/
theorem points_whole
    {z : (Prestack.dgPoints (spreadPrestack X W (Labels n)) : SSet.{u + 1}) ⟶ colourPoints X W n}
    (hz : z ≫ pullback.snd _ _ =
      lift (SSet.const (nerveEquiv.symm (whole n))) (𝟙 _) ≫ points n X W) :
    z ≫ colourPoints.toDgPoints X W n = 𝟙 _ := by
  let Y := spreadPrestack X W (Labels n)
  let σ := Prestack.dgPoints.point Y ≫ Prestack.Hom.points (spreadProj X W _)
  have hz₁ : z ≫ colourPoints.toPoints X W n =
      labelledPoint (wholeChain n _) (Prestack.dgPoints.point Y) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans ((Category.assoc _ _ _).trans
      ((lift_points _ _).trans (congrArg (labelledPoint _) (Category.id_comp _)))))
  have hz₂ : z ≫ colourPoints.toDGAlgebra X W n = Prestack.dgPoints.algebra Y := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (points_algebra n X W)).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (lift_snd _ _)).trans (Category.id_comp _))
  have hb := (labelledPoint_hom (wholeChain n _) (Prestack.dgPoints.point Y)).trans
    (lift_wholeChain_tuples σ)
  have hz₃ : z ≫ colourPoints.toTuples X W n = σ := by
    refine (LanglandsTheory.RanTuples.isPullback_powerSection X n).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (colourPoints.toTuples_powerSection X W n)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₁).trans hb)
    · refine (Category.assoc _ _ _).trans
        ((congrArg (z ≫ ·) (colourPoints.toTuples_proj X W n)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans
        ((Prestack.isPullback_dgPoints Y).w.symm.trans (Category.assoc _ _ _).symm))
  refine (Prestack.isPullback_dgPoints _).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (colourPoints.toDgPoints_point X W n)).trans ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans
      ((labelledPoint_whole _ rfl hb).trans (Category.id_comp _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_fst _ _ _)).trans
        (hz₁.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (pullback.lift_snd _ _ _)).trans
        (hz₃.trans (pullback.lift_snd _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (colourPoints.toDgPoints_algebra X W n)).trans (hz₂.trans (Category.id_comp _).symm))

end SatakeTheory.CoarseFunctor.LabelledOperation

end
