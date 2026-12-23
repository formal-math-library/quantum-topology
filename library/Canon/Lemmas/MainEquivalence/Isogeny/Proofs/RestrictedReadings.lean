import Canon.Lemmas.MainEquivalence.Isogeny.SpectralPoints
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LabelSquares

/-!
# Restriction of sheaves read at marked labels

A map of prestacks `W ⟶ W'` composes with local systems.  So it composes with the local systems with
tuples that are read from spectral points over modules with marked labels, and restriction of
sheaves along it is natural in such readings.

## Main results

* `SatakeTheory.reading_pullback`: sections given by points, under a map of spaces of points.
* `MainEquivalence.toTuples_localSystemsWithTuplesMap`: the local systems with tuples of marks of
  composed spectral points.
* `MainEquivalence.tupleReading_spectralRestriction`: sheaves read at the marks.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsStatement SatakeTheory

noncomputable section

namespace SatakeTheory

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O}
  {B E W W' K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)}
  {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w}) {a : K ⟶ B} (f : W' ⟶ W) (hω : f ≫ ω = ω')

variable (g) in
/-- The points over the images of operations, under a map of spaces of points. -/
def imagePointsOver : imagePoints g ω' ⟶ imagePoints g ω :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f)
    (pullback.condition.trans ((congrArg (_ ≫ ·) hω.symm).trans (Category.assoc _ _ _).symm))

variable (hβ : f ≫ β = β') (h : HasOnePosition (g ⋙ π)) {ζ : imagePoints g ω ⟶ K}
  (hζ : ζ ≫ a = pullback.snd _ _ ≫ β)

include hβ hζ in
/-- The composed map lies over the base. -/
theorem imagePointsOver_base : (imagePointsOver g f hω ≫ ζ) ≫ a = pullback.snd _ _ ≫ β' := by
  rw [Category.assoc, hζ, imagePointsOver, pullback.lift_snd_assoc, Category.assoc, hβ]

/-- **Sections given by points, under a map of spaces of points.** -/
theorem reading_pullback :
    reading ω β p a h ζ hζ ≫ correspondenceFamily.pullback p f hω hβ =
      reading ω' β' p a h (imagePointsOver g f hω ≫ ζ) (imagePointsOver_base f hω hβ hζ) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  refine (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x.1 ≫ sectionsEvaluation p a) ?_)
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ ζ) (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (imageParts g _ ⋙
        SubOperation.toOperation _)) (pullback.lift_fst _ _ _)).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst _ _ _))).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (pullback.lift_snd _ _ _))))).symm
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ SubOperation.levelMap _) (pullback.lift_fst _ _ _))

end SatakeTheory

namespace MainEquivalence

open LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W W' : Prestack k}
  (r : W ⟶ W')

/-- The map of spectral points over dg algebras keeps their tuples. -/
theorem localSystemPointsMapDG_tuples :
    localSystemPointsMapDG X r ≫ dgPointTuples X W' = dgPointTuples X W :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) (Over.w (localSystemPointsMap X r))))

section Points

variable {K : SSet.{u + 1}}
  (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
  (hP : HasModuleOutput (P ≫ dgPointTuples X W))
  (hP' : HasModuleOutput ((P ≫ localSystemPointsMapDG X r) ≫ dgPointTuples X W'))

/-- The local systems of a family of composed spectral points. -/
theorem moduleSystem_localSystemsMap : moduleSystem (P ≫ localSystemPointsMapDG X r) hP' =
    moduleSystem P hP ≫ Prestack.Hom.points (localSystemsMap X r) := by
  have h₁ : moduleSystem (P ≫ localSystemPointsMapDG X r) hP' = (restrictToCurve hP (Over.homMk
      (U := Over.mk (P ≫ dgPointTuples X W)) (P ≫ pullback.fst _ _) (Category.assoc _ _ _) ≫
        localSystemPointsMap X r)).left := by
    refine restrictToCurve_left_congr ((Category.assoc _ _ _).trans
      (congrArg (P ≫ ·) (localSystemPointsMapDG_tuples r))) hP' hP _ _ ?_
    exact (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  exact h₁.trans (congrArg CommaMorphism.left (restrictToCurve_comp r hP _))

variable {ι : Type u} (z : K ⟶ (tuplesDeRham X ι).points)
  (hz : z ≫ (tuplesDeRham X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k)
  (hz' : z ≫ (tuplesDeRham X ι).proj =
    ((P ≫ localSystemPointsMapDG X r) ≫ pullback.snd _ _) ≫ toAnimated k)

/-- The local systems with tuples of a family of composed spectral points. -/
theorem moduleWith_localSystemsWithTuplesMap :
    moduleWith P hP z hz ≫ Prestack.dgPointsMap (localSystemsWithTuplesMap X r ι) =
      moduleWith (P ≫ localSystemPointsMapDG X r) hP' z hz' := by
  have e : pullback.lift (moduleSystem P hP) z ((moduleSystem_proj P hP).trans hz.symm) ≫
      Prestack.Hom.points (localSystemsWithTuplesMap X r ι) =
        pullback.lift (moduleSystem (P ≫ localSystemPointsMapDG X r) hP') z
          ((moduleSystem_proj _ hP').trans hz'.symm) := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      exact (moduleSystem_localSystemsMap r P hP hP').symm.trans (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  refine dgPoints_hom_ext ?_ ?_
  · refine (congrArg (· ≫ (Prestack.dgPoints _).ι ≫ fst _ _) (dgPointFamily_map _ _ _ _
      ((congrArg (· ≫ _) e).trans ((pullback.lift_snd_assoc _ _ _ _).trans hz)))).trans ?_
    exact (dgPointFamily_points _ _ _).trans (e.trans (moduleWith_points _ _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra
      (localSystemsWithTuplesMap X r ι))).trans ((moduleWith_algebra _ _ _ _).trans ?_))
    refine Eq.trans ?_ (moduleWith_algebra _ _ _ _).symm
    exact ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) (pullback.lift_snd _ _ _))).symm

end Points

variable {D : Type (u + 1)} [Category.{0} D] {ι : Type u}

/-- **The local systems with the tuples of marks** of composed spectral points. -/
theorem toTuples_localSystemsWithTuplesMap {g : D ⥤ HeckeActionOperad.{u + 1}}
    (m : ModuleMarks g ι) :
    m.toTuples X W ≫ Prestack.dgPointsMap (localSystemsWithTuplesMap X r ι) =
      imagePointsOver g (localSystemPointsMapDG X r) (localSystemPointsMapDG_toOperation X r) ≫
        m.toTuples X W' := by
  let c := imagePointsOver g (localSystemPointsMapDG X r) (localSystemPointsMapDG_toOperation X r)
  let s := pullback.snd (nerveMap (Operation.along g HeckeActionOperad.toFinPtd))
    (dgOperations X W)
  have hs : c ≫ pullback.snd _ _ = s ≫ localSystemPointsMapDG X r := pullback.lift_snd _ _ _
  have hq : (s ≫ localSystemPointsMapDG X r) ≫ dgPointTuples X W' = s ≫ dgPointTuples X W :=
    (Category.assoc _ _ _).trans (congrArg (s ≫ ·) (localSystemPointsMapDG_tuples r))
  have hP : HasModuleOutput ((c ≫ pullback.snd _ _) ≫ dgPointTuples X W') := by
    rw [Category.assoc]
    exact (m.hasModuleOutput X W').comp _
  have hP' : HasModuleOutput ((s ≫ localSystemPointsMapDG X r) ≫ dgPointTuples X W') := by
    rw [hq]
    exact m.hasModuleOutput X W
  refine (moduleWith_localSystemsWithTuplesMap r _ _ hP' _ _ ?_).trans
    ((comp_moduleWith _ _ _ _ _ hP ?_).trans (moduleWith_congr _ _ _ _ hs ?_)).symm
  · refine ((markedTuple_proj _ _).trans (ModuleMarks.imagePoints_algebras X W)).trans
      (congrArg (· ≫ toAnimated k) ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (pullback.lift_snd _ _ _))).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·)
      ((markedTuple_proj _ _).trans (ModuleMarks.imagePoints_algebras X W'))).trans rfl)
  · have key : ∀ {K : SSet.{u + 1}} {a a' : K ⟶ nerve (Operation (g ⋙ HeckeActionOperad.toFinPtd))}
        {q q' : K ⟶ (heckeTuples X).left} (_ : a = a') (_ : q = q')
        (h : a ≫ nerveMap (Operation.along g HeckeActionOperad.toFinPtd) =
          q ≫ (heckeTuples X).hom ≫ fst _ _)
        (h' : a' ≫ nerveMap (Operation.along g HeckeActionOperad.toFinPtd) =
          q' ≫ (heckeTuples X).hom ≫ fst _ _),
          markedTuple h m.outputMarks = markedTuple h' m.outputMarks := by
      rintro _ _ _ _ _ rfl rfl _ _
      rfl
    refine (comp_markedTuple _ _ _ ?_).trans (key (pullback.lift_fst _ _ _) ?_ _ _)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (ModuleMarks.imagePoints_operations X W')).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPointTuples X W') hs).trans hq)

/-- **Restriction of sheaves read at the marks.** -/
theorem tupleReading_spectralRestriction [CharZero k] {g : D ⥤ LabelledOperator.{u + 1}}
    (m : ModuleMarks (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke) ι) :
    m.tupleReading X W' ≫ spectralRestriction X r =
      Prestack.underlyingPullback (localSystemsWithTuplesMap X r ι) ▷ _ ≫
        m.tupleReading X W := by
  have h := toTuples_localSystemsWithTuplesMap (X := X) r m
  have hb : (m.toTuples X W ≫ Prestack.dgPointsMap (localSystemsWithTuplesMap X r ι)) ≫
      Prestack.dgPoints.algebra _ = pullback.snd _ _ ≫ dgAlgebrasOf X W :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra
      (localSystemsWithTuplesMap X r ι))).trans (m.toTuples_algebra X W))
  refine (reading_pullback (moduleFamilyProj k) (localSystemPointsMapDG X r)
    (localSystemPointsMapDG_toOperation X r) (pullback.lift_snd _ _ _) m.hasOnePosition
      (m.toTuples_algebra X W')).trans (Eq.trans ?_ (whiskerRight_reading (moduleFamilyProj k)
        m.hasOnePosition (Prestack.underlyingPullback (localSystemsWithTuplesMap X r ι)) rfl _
          (m.toTuples_algebra X W) hb).symm)
  congr 1
  exact h.symm

end MainEquivalence

end
