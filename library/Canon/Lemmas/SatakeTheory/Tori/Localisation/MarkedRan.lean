import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanRestriction
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSubsets

/-!
# The Ran space with marked points

The finite subsets of points of a curve that contain a tuple of marks form a prestack over the Ran
space and over the tuples.  The prestack of maps out of neighbourhoods of finite subsets restricts
to it, and local systems are restricted to these neighbourhoods.  A map `u : ι → κ` of labels sends
the tuples `x` with labels `κ` to their sets of entries with the marks `x ∘ u`, and the maps to the
terms at the Ran space become maps to those with marks.

## Main definitions

* `SatakeTheory.markedRan X ι`: the finite subsets with marks, with `markedRan.subset` and
  `markedRan.tuple`.
* `SatakeTheory.markedSpread X W ι`: the prestack `W_Ran` over it, with
  `SatakeTheory.markedEvaluation X W ι`.
* `SatakeTheory.tupleMarked X u`, `SatakeTheory.spreadMarked X W u`,
  `SatakeTheory.withTuplesMarked X W u`: the maps from the terms at tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (ι : Type u)

/-- The tuples of points are the de Rham prestack of their functor. -/
def tuplesMarks :
    tuplesDeRham X ι ≅ (functorDeRham k).obj (marks (Prestack.algebraPoints X) ι) :=
  have : IsIso ((Over.forget _).map (elementsToDeRham (tupleMarks X ι).hom)) :=
    isIso_elementsToDeRham (tupleMarks X ι).hom
  have h : IsIso (elementsToDeRham (tupleMarks X ι).hom) := isIso_of_reflects_iso _ (Over.forget _)
  ObjectProperty.isoMk _ (@asIso _ _ _ _ _ h)

/-- The Ran space with marked points: the finite subsets of points with a tuple of marks in them. -/
def markedRan : Prestack k :=
  (functorDeRham k).obj (subsetsWithMarks (Prestack.algebraPoints X) ι).toFunctor

namespace markedRan

/-- The finite subset. -/
def subset : markedRan X ι ⟶ Prestack.ranSpace X :=
  (functorDeRham k).map
    ((subsetsWithMarks (Prestack.algebraPoints X) ι).ι ≫ FunctorToTypes.prod.fst)

/-- The marks. -/
def tuple : markedRan X ι ⟶ tuplesDeRham X ι :=
  (functorDeRham k).map
    ((subsetsWithMarks (Prestack.algebraPoints X) ι).ι ≫ FunctorToTypes.prod.snd) ≫
      (tuplesMarks X ι).inv

end markedRan

/-- The prestack `W_Ran` over the Ran space with marked points. -/
def markedSpread : Prestack k :=
  ⟨Over.mk (pullback.snd (Prestack.Hom.points (ranSpreadProj X W))
      (Prestack.Hom.points (markedRan.subset X ι)) ≫ (markedRan X ι).proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
        (mappingFibration.leftFibrations_hom (S := (Prestack.ranSpace X).points)
          (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property)))
      (markedRan X ι).property⟩

namespace markedSpread

/-- Forgetting the marks. -/
def toSpread : markedSpread X W ι ⟶ ranSpread X W :=
  ObjectProperty.homMk (Over.homMk (pullback.fst (Prestack.Hom.points (ranSpreadProj X W))
    (Prestack.Hom.points (markedRan.subset X ι))) (by
      refine (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (ranSpreadProj X W)).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (markedRan.subset X ι)))))

/-- The finite subset with its marks. -/
def toRan : markedSpread X W ι ⟶ markedRan X ι :=
  ObjectProperty.homMk (Over.homMk (pullback.snd _ _) rfl)

/-- The prestack is the one over the Ran space, restricted. -/
theorem isPullback :
    IsPullback (Prestack.Hom.points (toSpread X W ι)) (Prestack.Hom.points (toRan X W ι))
      (Prestack.Hom.points (ranSpreadProj X W)) (Prestack.Hom.points (markedRan.subset X ι)) :=
  IsPullback.of_hasPullback _ _

variable {X W ι} in
/-- A map to the prestack from its two parts. -/
def lift {Y : Prestack k} (f : Y ⟶ ranSpread X W) (g : Y ⟶ markedRan X ι)
    (h : f ≫ ranSpreadProj X W = g ≫ markedRan.subset X ι) : Y ⟶ markedSpread X W ι :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (Prestack.Hom.points f) (Prestack.Hom.points g)
    (congrArg Prestack.Hom.points h)) ((pullback.lift_snd_assoc _ _ _ _).trans
      (Prestack.Hom.points_proj g)))

variable {X W ι} {Y : Prestack k} (f : Y ⟶ ranSpread X W) (g : Y ⟶ markedRan X ι)
  (h : f ≫ ranSpreadProj X W = g ≫ markedRan.subset X ι)

theorem lift_toSpread : lift f g h ≫ toSpread X W ι = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

theorem lift_toRan : lift f g h ≫ toRan X W ι = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

theorem hom_ext {a b : Y ⟶ markedSpread X W ι} (h₁ : a ≫ toSpread X W ι = b ≫ toSpread X W ι)
    (h₂ : a ≫ toRan X W ι = b ≫ toRan X W ι) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg Prestack.Hom.points h₁) (congrArg Prestack.Hom.points h₂)))

end markedSpread

/-- Restriction of local systems to the neighbourhoods of finite subsets with marks. -/
def markedEvaluation :
    Prestack.prod (localSystems X W) (markedRan X ι) ⟶ markedSpread X W ι :=
  markedSpread.lift (Prestack.prod.map (𝟙 _) (markedRan.subset X ι) ≫ ranEvaluation X W)
    (Prestack.prod.snd _ _) (by
      rw [Category.assoc, ranEvaluation_proj]
      exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _)))

/-- The local system and the marks. -/
def withMarks : Prestack.prod (localSystems X W) (markedRan X ι) ⟶ localSystemsWithTuples X W ι :=
  Prestack.prod.map (𝟙 _) (markedRan.tuple X ι)

/-- The tuple of points of a local system with a tuple. -/
def withTuplesTuple : localSystemsWithTuples X W ι ⟶ tuplesDeRham X ι :=
  ObjectProperty.homMk (Over.homMk (pullback.snd _ _) rfl)

section Tuples

variable {ι} {κ : Type u} [Finite κ] [Nonempty κ] (u : ι → κ)

/-- The set of entries of a tuple, with the marks that a map of labels chooses. -/
def marksRange : marks (Prestack.algebraPoints X) κ ⟶
    (subsetsWithMarks (Prestack.algebraPoints X) ι).toFunctor where
  app S := ↾fun x => ⟨((rangeMarks X κ).app S x, x ∘ u), Set.range_comp_subset_range u x⟩
  naturality S S' f := by
    ext x
    exact Subtype.ext (Prod.ext (Subtype.ext
      (Set.range_comp ((Prestack.algebraPoints X).map f) x)) rfl)

/-- The set of entries of a tuple of points, with the marks that a map of labels chooses. -/
def tupleMarked : tuplesDeRham X κ ⟶ markedRan X ι :=
  (tuplesMarks X κ).hom ≫ (functorDeRham k).map (marksRange X u)

theorem tupleMarked_subset : tupleMarked X u ≫ markedRan.subset X ι = tupleRange X κ := by
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg ((tuplesMarks X κ).hom ≫ ·) ((functorDeRham k).map_comp (marksRange X u)
    ((subsetsWithMarks (Prestack.algebraPoints X) ι).ι ≫ FunctorToTypes.prod.fst)).symm

/-- The prestack over tuples maps to the one over the Ran space with marked points. -/
def spreadMarked : spreadPrestack X W κ ⟶ markedSpread X W ι :=
  markedSpread.lift (spreadRange X W κ) (spreadProj X W κ ≫ tupleMarked X u) (by
    rw [Category.assoc, tupleMarked_subset]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_spreadRange X W κ).w))

/-- **The prestack over the Ran space with marked points restricts to those over tuples.** -/
theorem isPullback_spreadMarked :
    IsPullback (Prestack.Hom.points (spreadMarked X W u)) (Prestack.Hom.points (spreadProj X W κ))
      (Prestack.Hom.points (markedSpread.toRan X W ι)) (Prestack.Hom.points (tupleMarked X u)) := by
  refine IsPullback.of_right ?_ (congrArg Prestack.Hom.points (markedSpread.lift_toRan _ _ _))
    (markedSpread.isPullback X W ι)
  have h₁ := congrArg Prestack.Hom.points (tupleMarked_subset X u)
  have h₂ : Prestack.Hom.points (spreadMarked X W u) ≫
      Prestack.Hom.points (markedSpread.toSpread X W ι) = Prestack.Hom.points (spreadRange X W κ) :=
    congrArg Prestack.Hom.points (markedSpread.lift_toSpread _ _ _)
  rw [show Prestack.Hom.points (tupleMarked X u) ≫ Prestack.Hom.points (markedRan.subset X ι) = _
    from h₁, h₂]
  exact isPullback_spreadRange X W κ

/-- Local systems with a tuple, as local systems with a finite subset and marks. -/
def withTuplesMarked :
    localSystemsWithTuples X W κ ⟶ Prestack.prod (localSystems X W) (markedRan X ι) :=
  Prestack.prod.lift (forgetTuple X W κ) (withTuplesTuple X W κ ≫ tupleMarked X u)

/-- **Evaluation restricts to restriction to tuples.** -/
theorem restrictToTuple_spreadMarked :
    restrictToTuple X W κ ≫ spreadMarked X W u =
      withTuplesMarked X W u ≫ markedEvaluation X W ι := by
  refine markedSpread.hom_ext ?_ ?_
  · rw [Category.assoc, spreadMarked, markedSpread.lift_toSpread, Category.assoc, markedEvaluation,
      markedSpread.lift_toSpread, restrictToTuple_spreadRange, ← Category.assoc]
    refine congrArg (· ≫ ranEvaluation X W) ?_
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
    · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans (pullback.lift_fst _ _ _)
    · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (congrArg Prestack.Hom.points (tupleMarked_subset X u)))
  · rw [Category.assoc, spreadMarked, markedSpread.lift_toRan, Category.assoc, markedEvaluation,
      markedSpread.lift_toRan]
    refine Eq.trans ?_ (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (pullback.lift_snd _ _ _))).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ tupleMarked X u) ?_)
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w
      (mappingFibration.comap (tuplesDeRham X κ).proj (incidencePoint X κ) W.obj)))

/-- Local systems with a tuple are those with a finite subset and marks, restricted to tuples. -/
theorem isPullback_withTuplesMarked :
    IsPullback (Prestack.Hom.points (withTuplesMarked X W u))
      (Prestack.Hom.points (withTuplesTuple X W κ))
      (Prestack.Hom.points (Prestack.prod.snd (localSystems X W) (markedRan X ι)))
      (Prestack.Hom.points (tupleMarked X u)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (localSystems X W).proj (markedRan X ι).proj)
  rw [Prestack.Hom.points_proj (tupleMarked X u),
    show Prestack.Hom.points (withTuplesMarked X W u) ≫ pullback.fst _ _ = pullback.fst _ _ from
      pullback.lift_fst _ _ _]
  exact IsPullback.of_hasPullback (localSystems X W).proj (tuplesDeRham X κ).proj

/-- **Evaluation on tuples is evaluation on finite subsets with marks, restricted to tuples.** -/
theorem isPullback_restrictToTuple :
    IsPullback (Prestack.Hom.points (withTuplesMarked X W u))
      (Prestack.Hom.points (restrictToTuple X W κ)) (Prestack.Hom.points (markedEvaluation X W ι))
      (Prestack.Hom.points (spreadMarked X W u)) := by
  refine IsPullback.of_bot ?_ (congrArg Prestack.Hom.points
    (restrictToTuple_spreadMarked X W u)).symm (isPullback_spreadMarked X W u)
  rw [show Prestack.Hom.points (restrictToTuple X W κ) ≫ Prestack.Hom.points (spreadProj X W κ) =
      Prestack.Hom.points (withTuplesTuple X W κ) from Over.w
        (mappingFibration.comap (tuplesDeRham X κ).proj (incidencePoint X κ) W.obj),
    show Prestack.Hom.points (markedEvaluation X W ι) ≫ Prestack.Hom.points
      (markedSpread.toRan X W ι) = Prestack.Hom.points (Prestack.prod.snd _ _) from
        congrArg Prestack.Hom.points (markedSpread.lift_toRan _ _ _)]
  exact isPullback_withTuplesMarked X W u

variable {μ : Type u} [Finite μ] [Nonempty μ] {v : κ → μ}

/-- Diagonals of surjections do not change the set of entries with its marks. -/
theorem tuplesDiagonal_tupleMarked (hv : Function.Surjective v) :
    tuplesDiagonal X v ≫ tupleMarked X u = tupleMarked X (v ∘ u) := by
  let δ : marks (Prestack.algebraPoints X) μ ⟶ marks (Prestack.algebraPoints X) κ :=
    { app _ := ↾fun x => x ∘ v }
  have h : tuplesDiagonal X v ≫ (tuplesMarks X κ).hom =
      (tuplesMarks X μ).hom ≫ (functorDeRham k).map δ :=
    ObjectProperty.hom_ext _ (elementsToDeRham_naturality (tupleMarks X μ).hom
      (tupleMarks X κ).hom (tupleDiagonal X v) δ rfl)
  have e : δ ≫ marksRange X u = marksRange X (v ∘ u) := by
    ext S x
    exact Subtype.ext (Prod.ext (Subtype.ext (hv.range_comp x)) rfl)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    (congrArg ((tuplesMarks X μ).hom ≫ ·) ?_)))
  exact ((functorDeRham k).map_comp δ _).symm.trans (congrArg (functorDeRham k).map e)

/-- Local systems with a tuple and chosen marks commute with diagonals of surjections. -/
theorem tupleChange_withTuplesMarked (hv : Function.Surjective v) :
    tupleChange X W v ≫ withTuplesMarked X W u = withTuplesMarked X W (v ∘ u) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (congrArg Prestack.Hom.points (tuplesDiagonal_tupleMarked X u hv)))).trans ?_
    exact (pullback.lift_snd _ _ _).symm

end Tuples

end SatakeTheory

end
