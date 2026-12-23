import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadPoints
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Localisation.GraphMoves
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReadings

/-!
# Spectral points on the formal neighbourhoods of finite subsets

A family of spectral points over dg algebras and a family of finite subsets with marks whose graphs
count there give dg points of the prestack spread over the Ran space with marked points.  For the
sets of entries of tuples they are those of the tuples, and over operations with module output they
are the restrictions of the local systems.  They do not change when the spectral points are moved to
other operations.

## Main definitions and results

* `SatakeTheory.markedPoint`: the dg points.
* `SatakeTheory.markedPoint_tupleMarked`: for tuples.
* `SatakeTheory.markedPoint_of_module`: over the module.
* `SatakeTheory.spreadPoint_of_isMove`, `SatakeTheory.markedPoint_of_isMove`: moves.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement LanglandsTheory.ModuleLabels
open LanglandsSpectral (ranIncidencePoint isDiscreteLeftFibration_tupleRange incidencePullback
  targetRange isPullback_incidenceRange incidenceRange_ranIncidencePoint)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {ι κ : Type u} {K M : SSet.{u + 1}}

/-- The graphs of a family of finite subsets count at a family of spectral points. -/
abbrev SeesSubset (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
    (z : K ⟶ (markedRan X ι).points) : Prop :=
  SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) (P ≫ dgPointTuples X W)
    (z ≫ Prestack.Hom.points (markedRan.subset X ι))

variable (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
  (z : K ⟶ (markedRan X ι).points) (h : SeesSubset P z)

/-- The spectral points on the formal neighbourhoods of the finite subsets. -/
def markedSystem : K ⟶ (markedSpread X W ι).points :=
  pullback.lift (restrictToGraphs h (Over.homMk (U := Over.mk (P ≫ dgPointTuples X W))
    (P ≫ pullback.fst _ _) (Category.assoc _ _ _))).left z (Over.w (restrictToGraphs h _))

/-- Their finite subsets with marks. -/
theorem markedSystem_toRan :
    markedSystem P z h ≫ Prestack.Hom.points (markedSpread.toRan X W ι) = z :=
  pullback.lift_snd _ _ _

variable {P z} in
/-- The condition restricts along maps of families. -/
theorem SeesSubset.restrict (h : SeesSubset P z) (c : M ⟶ K) : SeesSubset (c ≫ P) (c ≫ z) := by
  rw [SeesSubset, Category.assoc, Category.assoc c z]
  exact h.comp c

variable {P} in
/-- So does that on tuples. -/
theorem SeesGraph.restrict {τ : K ⟶ (tuplesDeRham X ι).points} (h : SeesGraph P τ) (c : M ⟶ K) :
    SeesGraph (c ≫ P) (c ≫ τ) := by
  rw [SeesGraph, Category.assoc]
  exact h.comp c

include h in
/-- The subsets lie over the algebras of the spectral points. -/
theorem SeesSubset.proj :
    z ≫ (markedRan X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  rw [← Prestack.Hom.points_proj (markedRan.subset X ι), ← Category.assoc]
  refine h.algebras.trans ?_
  refine Eq.trans ?_ ((congrArg (P ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (P ≫ ·) (Category.assoc _ _ _))

/-- Their algebras. -/
theorem markedSystem_proj :
    markedSystem P z h ≫ (markedSpread X W ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  rw [← Prestack.Hom.points_proj (markedSpread.toRan X W ι), ← Category.assoc, markedSystem_toRan]
  exact SeesSubset.proj P z h

/-- **The dg points of the prestack spread over the Ran space with marked points** of a family of
spectral points and finite subsets. -/
def markedPoint : K ⟶ Prestack.dgPoints (markedSpread X W ι) :=
  dgPointFamily (markedSystem P z h) (P ≫ pullback.snd _ _) (markedSystem_proj P z h)

/-- The dg algebras are those of the spectral points. -/
theorem markedPoint_algebra :
    markedPoint P z h ≫ Prestack.dgPoints.algebra (markedSpread X W ι) = P ≫ pullback.snd _ _ :=
  dgPointFamily_algebra _ _ _

/-- The dg points depend on the spectral points and the subsets alone. -/
theorem markedPoint_congr {P P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    {z z' : K ⟶ (markedRan X ι).points} (h : SeesSubset P z) (h' : SeesSubset P' z')
    (e : P = P') (e' : z = z') : markedPoint P z h = markedPoint P' z' h' := by
  subst e e'
  rfl

/-- The dg points are natural in the family. -/
theorem markedPoint_comp (c : M ⟶ K) (h' : SeesSubset (c ≫ P) (c ≫ z)) :
    markedPoint (c ≫ P) (c ≫ z) h' = c ≫ markedPoint P z h := by
  refine dgPoints_hom_ext ?_ ?_
  · rw [Category.assoc, markedPoint, markedPoint, dgPointFamily_points, dgPointFamily_points]
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (pullback.lift_fst _ _ _))).symm)
      refine Eq.trans ?_ (congrArg CommaMorphism.left (restrictToGraphs_natural h c _))
      exact restrictToGraphs_left_congr (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ _ _
        (Category.assoc _ _ _)
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (pullback.lift_snd _ _ _))).symm
  · rw [Category.assoc, markedPoint_algebra, markedPoint_algebra, Category.assoc]

/-- **With module output they are the restrictions of the local systems.** -/
theorem markedPoint_of_module (hP : HasModuleOutput (P ≫ dgPointTuples X W))
    (hz : z ≫ (markedRan X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k) :
    markedPoint P z h = moduleWith P hP z hz ≫ Prestack.dgPointsMap (markedEvaluation X W ι) := by
  let y := pullback.lift (moduleSystem P hP) z ((moduleSystem_proj P hP).trans hz.symm)
  have hz' : (z ≫ Prestack.Hom.points (markedRan.subset X ι)) ≫ (Prestack.ranSpace X).proj =
      (P ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [Category.assoc, Prestack.Hom.points_proj, hz]
  let y' := pullback.lift (moduleSystem P hP) (z ≫ Prestack.Hom.points (markedRan.subset X ι))
    ((moduleSystem_proj P hP).trans hz'.symm)
  have hy : y ≫ Prestack.Hom.points (Prestack.prod.map (𝟙 (localSystems X W))
      (markedRan.subset X ι)) = y' := pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((congrArg (y ≫ ·) (Category.comp_id _)).trans ((pullback.lift_fst _ _ _).trans
        (pullback.lift_fst _ _ _).symm))))
    ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm)))
  have e : y ≫ Prestack.Hom.points (markedEvaluation X W ι) = markedSystem P z h := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (congrArg Prestack.Hom.points
        (markedSpread.lift_toSpread _ _ _))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Prestack.Hom.points (LanglandsSpectral.ranEvaluation X W)) hy).trans ?_)))
      refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      exact congrArg CommaMorphism.left (comap_eq_restrictToGraphs hP h _
        (Over.homMk (U := Over.mk (z ≫ Prestack.Hom.points (markedRan.subset X ι))) y'
          (pullback.lift_snd _ _ _)) (pullback.lift_fst _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (congrArg Prestack.Hom.points
        (markedSpread.lift_toRan _ _ _))).trans ?_)
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have e' := dgPointFamily_map y (P ≫ pullback.snd _ _) ((pullback.lift_snd_assoc _ _ _ _).trans hz)
    (markedEvaluation X W ι) ((congrArg (· ≫ _) e).trans (markedSystem_proj P z h))
  refine dgPoints_hom_ext ?_ ?_
  · refine (dgPointFamily_points _ _ _).trans (e.symm.trans ?_)
    exact ((congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) e').trans
      (dgPointFamily_points _ _ _)).symm
  · exact (dgPointFamily_algebra _ _ _).trans ((congrArg (· ≫ Prestack.dgPoints.algebra _) e').trans
      (dgPointFamily_algebra _ _ _)).symm

section Tuples

variable {P} {τ : K ⟶ (tuplesDeRham X κ).points} (hτ : SeesGraph P τ)

include hτ in
/-- If the graphs of a tuple count, so do those of fewer entries. -/
theorem SeesGraph.diagonal (φ : ι → κ) :
    SeesGraph P (τ ≫ Prestack.Hom.points (tuplesDiagonal X φ)) :=
  SeesPoints.pushBase (T := (tuplesDeRham X ι).obj) (T' := (tuplesDeRham X κ).obj)
    (isDiscreteLeftFibration_tuplesDiagonal X φ) (incidenceRestrict X φ)
    (Prestack.Hom.points_proj (tuplesDiagonal X φ)) (incidenceRestrict_incidencePoint X φ) hτ

/-- **The dg points at fewer entries of tuples.** -/
theorem spreadPoint_diagonal (φ : ι → κ) :
    spreadPoint P (τ ≫ Prestack.Hom.points (tuplesDiagonal X φ)) (hτ.diagonal φ) =
      spreadPoint P τ hτ ≫ Prestack.dgPointsMap (spreadDiagonal X W φ) := by
  have e : spreadSystem P τ hτ ≫ Prestack.Hom.points (spreadDiagonal X W φ) =
      spreadSystem P (τ ≫ Prestack.Hom.points (tuplesDiagonal X φ)) (hτ.diagonal φ) :=
    congrArg CommaMorphism.left (restrictToGraphs_pushBase (T := (tuplesDeRham X ι).obj)
      (T' := (tuplesDeRham X κ).obj) (isDiscreteLeftFibration_tuplesDiagonal X φ)
      (incidenceRestrict X φ) (Prestack.Hom.points_proj (tuplesDiagonal X φ))
      (incidenceRestrict_incidencePoint X φ) hτ (hτ.diagonal φ) _ (targetRestrict X W φ)
      (pullback.lift_fst _ _ _))
  have e' := dgPointFamily_map _ _ (spreadSystem_proj P τ hτ) (spreadDiagonal X W φ)
    ((congrArg (· ≫ _) e).trans (spreadSystem_proj P _ (hτ.diagonal φ)))
  refine dgPoints_hom_ext ?_ ?_
  · refine (dgPointFamily_points _ _ _).trans (e.symm.trans ?_)
    exact ((congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) e').trans
      (dgPointFamily_points _ _ _)).symm
  · exact (dgPointFamily_algebra _ _ _).trans ((congrArg (· ≫ Prestack.dgPoints.algebra _) e').trans
      (dgPointFamily_algebra _ _ _)).symm

variable [Finite κ] [Nonempty κ]

variable (X κ) in
/-- The points of the curve of the incidences do not change on taking entries. -/
theorem incidencePullback_point : (incidencePullback X κ).left ≫ (incidencePoint X κ).left =
    pullback.fst _ _ ≫ (ranIncidencePoint X).left :=
  (congrArg (_ ≫ ·) (incidenceRange_ranIncidencePoint X κ).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ranIncidencePoint X).left)
      (isPullback_incidenceRange X κ).isoPullback_inv_fst))

include hτ in
/-- If the graphs of a tuple count, so do those of its set of entries. -/
theorem SeesGraph.tupleRange :
    SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) (P ≫ dgPointTuples X W)
      (τ ≫ Prestack.Hom.points (LanglandsSpectral.tupleRange X κ)) :=
  SeesPoints.pushBase (T := (Prestack.ranSpace X).obj) (T' := (tuplesDeRham X κ).obj)
    (isDiscreteLeftFibration_tupleRange X κ) (incidencePullback X κ)
    (Prestack.Hom.points_proj (LanglandsSpectral.tupleRange X κ))
    (incidencePullback_point X κ) hτ

variable (u : ι → κ)

include hτ in
/-- So do those of the set with marks. -/
theorem SeesGraph.tupleMarked :
    SeesSubset P (τ ≫ Prestack.Hom.points (SatakeTheory.tupleMarked X u)) := by
  have h := congrArg (τ ≫ ·) (congrArg Prestack.Hom.points (tupleMarked_subset X u))
  exact (congrArg (SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X)
    (P ≫ dgPointTuples X W)) ((Category.assoc _ _ _).trans h)).mpr hτ.tupleRange

/-- **The dg points at the sets of entries of tuples are those of the tuples.** -/
theorem markedPoint_tupleMarked :
    markedPoint P (τ ≫ Prestack.Hom.points (SatakeTheory.tupleMarked X u)) (hτ.tupleMarked u) =
      spreadPoint P τ hτ ≫ Prestack.dgPointsMap (spreadMarked X W u) := by
  have e : spreadSystem P τ hτ ≫ Prestack.Hom.points (spreadMarked X W u) =
      markedSystem P (τ ≫ Prestack.Hom.points (SatakeTheory.tupleMarked X u)) (hτ.tupleMarked u) := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (markedSpread.lift_toSpread _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
      refine (congrArg CommaMorphism.left (restrictToGraphs_pushBase
        (T := (Prestack.ranSpace X).obj) (T' := (tuplesDeRham X κ).obj)
        (isDiscreteLeftFibration_tupleRange X κ) (incidencePullback X κ)
        (Prestack.Hom.points_proj (LanglandsSpectral.tupleRange X κ))
        (incidencePullback_point X κ) hτ hτ.tupleRange _ (targetRange X W κ)
        (pullback.lift_fst _ _ _))).trans ?_
      exact restrictToGraphs_left_congr rfl ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·)
        (congrArg Prestack.Hom.points (tupleMarked_subset X u)))).symm _ _ _ _ rfl
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Prestack.Hom.points
        (markedSpread.lift_toRan _ _ _))).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
      exact (Category.assoc _ _ _).symm.trans (congrArg
        (· ≫ Prestack.Hom.points (SatakeTheory.tupleMarked X u)) (spreadSystem_tuples P τ hτ))
  have e' := dgPointFamily_map _ _ (spreadSystem_proj P τ hτ) (spreadMarked X W u)
    ((congrArg (· ≫ _) e).trans (markedSystem_proj P _ (hτ.tupleMarked u)))
  refine dgPoints_hom_ext ?_ ?_
  · refine (dgPointFamily_points _ _ _).trans (e.symm.trans ?_)
    exact ((congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) e').trans
      (dgPointFamily_points _ _ _)).symm
  · exact (dgPointFamily_algebra _ _ _).trans ((congrArg (· ≫ Prestack.dgPoints.algebra _) e').trans
      (dgPointFamily_algebra _ _ _)).symm

end Tuples

section Moves

variable {P} {P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
  (hP : IsMove (P ≫ pullback.fst _ _) (P' ≫ pullback.fst _ _))
  (hA : P ≫ pullback.snd _ _ = P' ≫ pullback.snd _ _)

include hP hA

/-- **The dg points at tuples do not change when spectral points are moved.** -/
theorem spreadPoint_of_isMove {τ : K ⟶ (tuplesDeRham X κ).points} (h : SeesGraph P τ)
    (h' : SeesGraph P' τ) : spreadPoint P τ h = spreadPoint P' τ h' := by
  refine dgPoints_hom_ext ?_ ((spreadPoint_algebra P τ h).trans
    (hA.trans (spreadPoint_algebra P' τ h').symm))
  refine (dgPointFamily_points _ _ _).trans (Eq.trans ?_ (dgPointFamily_points _ _ _).symm)
  exact congrArg CommaMorphism.left (hP.restrictToGraphs _ _ h h').symm

/-- **The dg points at finite subsets do not change when spectral points are moved.** -/
theorem markedPoint_of_isMove {z : K ⟶ (markedRan X ι).points} (h : SeesSubset P z)
    (h' : SeesSubset P' z) : markedPoint P z h = markedPoint P' z h' := by
  refine dgPoints_hom_ext ?_ ((markedPoint_algebra P z h).trans
    (hA.trans (markedPoint_algebra P' z h').symm))
  refine (dgPointFamily_points _ _ _).trans (Eq.trans ?_ (dgPointFamily_points _ _ _).symm)
  refine pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  exact congrArg CommaMorphism.left (hP.restrictToGraphs _ _ h h').symm

end Moves

end SatakeTheory

end
