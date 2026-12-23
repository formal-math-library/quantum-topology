import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.LanglandsTheory.ModuleLabels.LabelPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointMoves

/-!
# Local systems with points, over the identity of the module

A local system with `n` points of the curve is a point over the identity of the module with `n`
labels.  The local system alone is such a point without labels, and it moves to the given points;
so these points do not depend on choices for the labels.

## Main definitions and results

* `SatakeTheory.IsMove.restrictToCurve`: moves keep the local system.
* `SatakeTheory.MainEquivalence.CommonSlots.toLabelPoints`: the points over the identity.
* `SatakeTheory.MainEquivalence.CommonSlots.toLabelPoints_toDgPoints`: they are the given local
  systems with their points.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction Simplicial
  LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (Triples tripleAlgebras tupleChains tupleAlgebras
  tupleChains_algebras)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}} {q q' : K ⟶ (heckeTuples X).left}

/-- Transfers between tuples with module output keep the triples of the curve. -/
theorem IsTransfer.toTriples {G : Triples q' ⟶ Triples q} (h : IsTransfer G)
    (hq : HasModuleOutput q) (hq' : HasModuleOutput q')
    (e : 𝟙 K ≫ q ≫ heckeTuples.toAlgebras X = q' ≫ heckeTuples.toAlgebras X) :
    LanglandsTheory.ModuleLabels.toTriples hq' ≫ G =
      arrowTriplesMap (𝟙 K) e (schemeDeRham X).obj.hom ≫
        LanglandsTheory.ModuleLabels.toTriples hq := by
  let m := arrowTriplesMap (𝟙 K) e (schemeDeRham X).obj.hom
  let T := LanglandsTheory.ModuleLabels.toTriples hq
  let T' := LanglandsTheory.ModuleLabels.toTriples hq'
  have hp : (T' ≫ G) ≫ triplePoint q _ = triplePoint _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (T' ≫ ·) h.point).trans (toTriples_point hq'))
  have hp' : (m ≫ T) ≫ triplePoint q _ = triplePoint _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (toTriples_point hq)).trans
      ((arrowTriplesMap_point _ _ _).trans (Category.comp_id _)))
  have hG : toHomotopy ((T' ≫ G) ≫ tripleArrow q _) =
      T' ▷ Δ[1] ≫ toHomotopy (G ≫ tripleArrow q _) :=
    (congrArg toHomotopy (Category.assoc _ _ _)).trans (toHomotopy_comp _ _)
  have hm : toHomotopy ((m ≫ T) ≫ tripleArrow q _) =
      m ▷ Δ[1] ≫ toHomotopy (T ≫ tripleArrow q _) :=
    (congrArg toHomotopy (Category.assoc _ _ _)).trans (toHomotopy_comp _ _)
  refine hom_ext_of_const (hp.trans hp'.symm) ?_ ?_ ?_ ?_
  · rw [hp, hG]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.operations).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_fst _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (fun g : _ ⟶ (heckeTuples X).left =>
      g ≫ (heckeTuples X).hom ≫ fst _ _) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ q)
      (toTriples_point hq'))
  · rw [hp', hm]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toTriples_operations hq)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_fst _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (fun g : _ ⟶ (heckeTuples X).left =>
      g ≫ (heckeTuples X).hom ≫ fst _ _) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ q)
      ((arrowTriplesMap_point _ _ _).trans (Category.comp_id _)))
  · rw [hG, hm]
    refine (Category.assoc _ _ _).trans ((congrArg (T' ▷ Δ[1] ≫ ·) h.algebras).trans ?_)
    refine Eq.trans ?_ ((congrArg (m ▷ Δ[1] ≫ ·) (toTriples_algebras hq)).symm.trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg toHomotopy (arrowTriplesMap_arrow _ _ _)).symm.trans
      (toHomotopy_comp _ _))
    refine Eq.trans ?_ (toTriples_algebras hq')
    rw [tripleAlgebras, ← Category.assoc, ← toHomotopy_comp]
  · refine Eq.trans ((Category.assoc _ _ _).trans ((congrArg (T' ≫ ·) h.ends).trans
      (toTriples_end hq'))) ?_
    refine Eq.trans ?_ (((congrArg (m ≫ ·) (toTriples_end hq)).symm).trans
      (Category.assoc _ _ _).symm)
    exact ((congrArg (· ≫ curvePoints X) (arrowTriplesMap_end _ _ _)).symm.trans
      (Category.assoc _ _ _))

/-- **Moves between tuples with module output keep the local system.** -/
theorem IsMove.restrictToCurve {w w' : K ⟶ (localSystemPoints X W).left} (h : IsMove w w')
    (hw : w ≫ (localSystemPoints X W).hom = q) (hw' : w' ≫ (localSystemPoints X W).hom = q')
    (hq : HasModuleOutput q) (hq' : HasModuleOutput q')
    (e : q' ≫ heckeTuples.toAlgebras X = q ≫ heckeTuples.toAlgebras X) :
    (LanglandsTheory.ModuleLabels.restrictToCurve hq' (Over.homMk w' hw')).left =
      (LanglandsTheory.ModuleLabels.restrictToCurve hq (Over.homMk w hw)).left := by
  subst hw hw'
  obtain ⟨G, hG, hGw⟩ := h
  have e' := (Category.id_comp _).trans e.symm
  have key : LanglandsTheory.ModuleLabels.restrictToCurve hq' (Over.homMk w' rfl) =
      Over.homMk (𝟙 K) e' ≫
        LanglandsTheory.ModuleLabels.restrictToCurve hq (Over.homMk w rfl) := by
    refine mappingFibration.hom_ext_adjunctMap ((adjunctMap_restrictToCurve _ _).trans ?_)
    refine Eq.trans ?_ (mappingFibration.adjunctMap_comp _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (adjunctMap_restrictToCurve hq _)).symm
    refine (congrArg (_ ≫ ·) hGw).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ pointValue w rfl) (hG.toTriples hq hq' e')).trans (Category.assoc _ _ _)
  exact (congrArg CommaMorphism.left key).trans (Category.id_comp _)

namespace MainEquivalence.CommonSlots

variable (X W) (n : ℕ)

/-- The tuple of points of a local system with `n` points. -/
def systemTuples : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ (tuplesDeRham X (ULift.{u} (Fin n))).points :=
  (Prestack.dgPoints _).ι ≫ fst _ _ ≫ pullback.snd _ _

/-- The local system of a local system with `n` points. -/
def systemOf : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ (localSystems X W).points :=
  (Prestack.dgPoints _).ι ≫ fst _ _ ≫ pullback.fst _ _

theorem systemTuples_proj : systemTuples X W n ≫ (tuplesDeRham X (ULift.{u} (Fin n))).proj =
    Prestack.dgPoints.algebra _ ≫ toAnimated k := by
  refine (Category.assoc _ _ _).trans ?_
  exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => by exact x.2)

theorem dgPointsMap_systemTuples {m : ℕ} (φ : ULift.{u} (Fin m) → ULift.{u} (Fin n)) :
    Prestack.dgPointsMap (tupleChange X W φ) ≫ systemTuples X W m =
      systemTuples X W n ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
  refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg ((Prestack.dgPoints _).ι ≫ ·) ((whiskerRight_fst_assoc _ _ _).trans
    (congrArg (fst _ _ ≫ ·) (pullback.lift_snd _ _ _)))).trans ?_
  exact congrArg ((Prestack.dgPoints _).ι ≫ ·) (Category.assoc _ _ _).symm

theorem dgPointsMap_systemOf {m : ℕ} (φ : ULift.{u} (Fin m) → ULift.{u} (Fin n)) :
    Prestack.dgPointsMap (tupleChange X W φ) ≫ systemOf X W m = systemOf X W n := by
  refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg ((Prestack.dgPoints _).ι ≫ ·) ((whiskerRight_fst_assoc _ _ _).trans
    (congrArg (fst _ _ ≫ ·) (pullback.lift_fst _ _ _)))

theorem labelPointsToDgPoints_systemTuples :
    labelPointsToDgPoints X W n ≫ systemTuples X W n = labelPoints.toTuples X W n := by
  refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((lift_fst_assoc _ _ _).trans ?_)
  exact pullback.lift_snd _ _ _

theorem labelPointsToDgPoints_systemOf :
    labelPointsToDgPoints X W n ≫ systemOf X W n = (labelPoints.toLocalSystem X W n).left := by
  refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((lift_fst_assoc _ _ _).trans ?_)
  exact pullback.lift_fst _ _ _


variable {W n} in
/-- The local system of a family of points over the identity of the module. -/
theorem restrictToCurve_toPoints {M : SSet.{u + 1}} (c : M ⟶ labelPoints X W n)
    {q : M ⟶ (heckeTuples X).left} (hq : HasModuleOutput q)
    (h : (c ≫ labelPoints.toPoints X W n) ≫ (localSystemPoints X W).hom = q) :
    (restrictToCurve hq (Over.homMk (c ≫ labelPoints.toPoints X W n) h)).left =
      c ≫ (labelPoints.toLocalSystem X W n).left := by
  refine Eq.trans (restrictToCurve_left_congr ((Category.assoc _ _ _).symm.trans h)
    ((labelPoints.hasModuleOutput X W n).comp c) hq
      ((Over.homMk c rfl : Over.mk (c ≫ labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom) ⟶
        Over.mk (labelPoints.toPoints X W n ≫ (localSystemPoints X W).hom)) ≫
          Over.homMk (labelPoints.toPoints X W n) rfl) _ rfl).symm ?_
  exact congrArg CommaMorphism.left
    (restrictToCurve_natural (labelPoints.hasModuleOutput X W n) c _)

/-- Local systems are points over the identity of the module without labels. -/
theorem exists_startPoints :
    ∃ s : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin 0))) : SSet.{u + 1}) ⟶
      labelPoints X W 0, s ≫ labelPointsToDgPoints X W 0 = 𝟙 _ := by
  have h : modelCategoryQuillen.I.rlp (labelPointsToDgPoints X W 0) := by
    rintro _ _ _ ⟨m⟩
    exact hasLiftingProperty_labelPointsToDgPoints _ W 0 m
  rw [← rlp_monomorphisms] at h
  obtain ⟨s, -, hs⟩ := exists_lift_of_rlp_mono h (⊥ : Subcomplex _).ι
    (SSet.Subcomplex.isInitialBot.to _) (𝟙 _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨s, hs⟩

/-- The local system of a local system with points, as a point over the identity of the module
without labels. -/
def startPoints : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ labelPoints X W 0 :=
  Prestack.dgPointsMap (tupleChange X W fun i : ULift.{u} (Fin 0) => i.down.elim0) ≫
    (exists_startPoints X W).choose

theorem dgPointsMap_startPoints {m : ℕ} (φ : ULift.{u} (Fin m) → ULift.{u} (Fin n)) :
    Prestack.dgPointsMap (tupleChange X W φ) ≫ startPoints X W m = startPoints X W n := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Prestack.dgPointsMap_comp _ _).symm.trans (congrArg Prestack.dgPointsMap ?_)
  exact (tupleChange_comp X W _ _).symm.trans (congrArg (tupleChange X W)
    (funext fun i => i.down.elim0))

theorem startPoints_toLocalSystem :
    startPoints X W n ≫ (labelPoints.toLocalSystem X W 0).left = systemOf X W n := by
  refine (Category.assoc _ _ _).trans ?_
  rw [← labelPointsToDgPoints_systemOf, ← Category.assoc (exists_startPoints X W).choose,
    (exists_startPoints X W).choose_spec, Category.id_comp, dgPointsMap_systemOf]


theorem startPoints_toDGAlgebra : startPoints X W n ≫ labelPoints.toDGAlgebra X W 0 =
    Prestack.dgPoints.algebra _ := by
  refine (Category.assoc _ _ _).trans ?_
  rw [← labelPointsToDgPoints_algebra, ← Category.assoc (exists_startPoints X W).choose,
    (exists_startPoints X W).choose_spec, Category.id_comp, Prestack.dgPointsMap_algebra]

theorem exists_movedPoints : ∃ w, w ≫ (localSystemPoints X W).hom =
    systemTuples X W n ≫ labelTuples X n ∧
      IsMove (startPoints X W n ≫ labelPoints.toPoints X W 0) w := by
  let q := systemTuples X W n ≫ labelTuples X n
  let q' := (startPoints X W n ≫ labelPoints.toPoints X W 0) ≫ (localSystemPoints X W).hom
  have h : HasModuleOutput q' := (labelPoints.hasModuleOutput X W 0).comp (startPoints X W n)
  have ha : q' ≫ heckeTuples.toAlgebras X = q ≫ heckeTuples.toAlgebras X := by
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (labelPoints.toPoints_toAlgebras X W 0)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (startPoints_toDGAlgebra X W n)).trans ?_))))
    exact (systemTuples_proj X W n).symm.trans ((congrArg (_ ≫ ·)
      (labelTuples_toAlgebras X n)).symm.trans (Category.assoc _ _ _).symm)
  have e {K : SSet.{u + 1}} (p : K ⟶ (heckeTuples X).left) : (p ≫ tupleChains X) ≫ tupleAlgebras X =
      (p ≫ heckeTuples.toAlgebras X) ≫ animatedAlgebras.reducedPiZero k := by
    simp only [Category.assoc, tupleChains_algebras]
  exact exists_isMove _ q ((Category.assoc _ _ _).symm.trans ha) fun v => ⟨congrArg
    (fun f : _ ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (f.app _ v))
      ((e q).trans ((congrArg (· ≫ _) ha.symm).trans (e q').symm)), fun _ => h v,
      fun _ => .inl (h v)⟩

/-- A local system with `n` points as a point over the identity of the module with `n` labels: the
local system alone, moved to the points. -/
def toPoints : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ (localSystemPoints X W).left :=
  (exists_movedPoints X W n).choose

theorem toPoints_hom :
    toPoints X W n ≫ (localSystemPoints X W).hom = systemTuples X W n ≫ labelTuples X n :=
  (exists_movedPoints X W n).choose_spec.1

theorem isMove_toPoints :
    IsMove (startPoints X W n ≫ labelPoints.toPoints X W 0) (toPoints X W n) :=
  (exists_movedPoints X W n).choose_spec.2

theorem toPoints_toAlgebras : toPoints X W n ≫ localSystemPoints.toAlgebras X W =
    Prestack.dgPoints.algebra _ ≫ toAnimated k := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toPoints_hom X W n)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelTuples_toAlgebras X n)).trans
    (systemTuples_proj X W n))

/-- A local system with `n` points, as a point over the identity of the module with `n` labels. -/
def toLabelPoints : (Prestack.dgPoints (localSystemsWithTuples X W (ULift.{u} (Fin n))) :
    SSet.{u + 1}) ⟶ labelPoints X W n :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.lift (toPoints X W n)
    (Prestack.dgPoints.algebra _) (toPoints_toAlgebras X W n)) (by
      refine (SSet.comp_const _ _).trans (Eq.symm ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toPoints_hom X W n)).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelTuples_operations X n)).trans
        (SSet.comp_const _ _)))

theorem toLabelPoints_toPoints :
    toLabelPoints X W n ≫ labelPoints.toPoints X W n = toPoints X W n :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

variable {X} in
/-- It keeps the dg algebras. -/
theorem toLabelPoints_algebra : toLabelPoints X W n ≫ labelPoints.toDGAlgebra X W n =
    Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.{u} (Fin n))) :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

theorem toLabelPoints_toLocalSystem :
    toLabelPoints X W n ≫ (labelPoints.toLocalSystem X W n).left =
      startPoints X W n ≫ (labelPoints.toLocalSystem X W 0).left := by
  have h := toLabelPoints_toPoints X W n
  have hn := (labelPoints.hasModuleOutput X W n).comp (toLabelPoints X W n)
  have h₀ := (labelPoints.hasModuleOutput X W 0).comp (startPoints X W n)
  refine (restrictToCurve_toPoints X _ hn (Category.assoc _ _ _)).symm.trans
    (Eq.trans ?_ (restrictToCurve_toPoints X _ h₀ (Category.assoc _ _ _)))
  have hm : IsMove (startPoints X W n ≫ labelPoints.toPoints X W 0)
      (toLabelPoints X W n ≫ labelPoints.toPoints X W n) := by
    rw [h]
    exact isMove_toPoints X W n
  refine hm.restrictToCurve _ _ h₀ hn ?_
  simp only [Category.assoc]
  refine (congrArg (_ ≫ ·) (labelPoints.toPoints_toAlgebras X W n)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (labelPoints.toPoints_toAlgebras X W 0)).symm)
  rw [← Category.assoc, toLabelPoints_algebra, ← Category.assoc, startPoints_toDGAlgebra]

variable {X} in
/-- It is the given local system with its points. -/
theorem toLabelPoints_toDgPoints : toLabelPoints X W n ≫ labelPointsToDgPoints X W n = 𝟙 _ := by
  have h := toLabelPoints_toPoints X W n
  refine (cancel_mono (Prestack.dgPoints _).ι).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ (pullback.hom_ext ?_ ?_) ?_
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (startPoints_toLocalSystem X W n)
    simp only [Category.assoc]
    refine (congrArg (_ ≫ ·) (labelPointsToDgPoints_systemOf X W n)).trans ?_
    exact toLabelPoints_toLocalSystem X W n
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    simp only [Category.assoc]
    refine (congrArg (_ ≫ ·) (labelPointsToDgPoints_systemTuples X W n)).trans ?_
    rw [← cancel_mono (labelTuples X n), Category.assoc, labelPoints.toTuples_labelTuples,
      ← Category.assoc, h]
    exact toPoints_hom X W n
  · simp only [Category.assoc]
    exact (congrArg (_ ≫ ·) (labelPointsToDgPoints_algebra X W n)).trans
      (toLabelPoints_algebra W n)

end MainEquivalence.CommonSlots

end SatakeTheory

end
