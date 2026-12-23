import Canon.Lemmas.MainEquivalence.DegreeParts.MarkedSpread
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyEvaluation
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataSums
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadWeights
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Local systems near finite subsets with marks

A `W`-local system on `X` has restrictions to neighbourhoods of finite subsets with marks in them,
of tuples of points, and of distinct points some of which are marks.  They agree.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.familyEvaluation_restrictToMarks`: restriction to the marks.
* `MainEquivalence.distinctChosen`: distinct points some of which are marks.
* `MainEquivalence.exists_distinctEvaluation`: restriction to distinct points.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral FurtherNotions SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence SatakeTheory.Tori
open SatakeTheory.CoarseFunctor.SubsetFamily (onlyMarks relabelMarked chosenMarks)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {ι κ : Type u}

/-- Evaluation near the subsets of a family, over a base of the family. -/
theorem map_familyEvaluation_toRan (A : SubsetFamily X) {Y : Prestack k}
    (m : Y ⟶ (functorDeRham k).obj A.index) (r : Y ⟶ Prestack.ranSpace X)
    (h : m ≫ familyMap X A.subset = r) :
    (Prestack.prod.map (𝟙 _) m ≫ familyEvaluation X W A) ≫ spreadOver.toRan X W _ =
      Prestack.prod.map (𝟙 _) r ≫ ranEvaluation X W := by
  subst h
  refine (Category.assoc _ _ _).trans ((congrArg (Prestack.prod.map (𝟙 _) m ≫ ·)
    (familyEvaluation_toRan X W A)).trans ?_)
  rw [← Category.assoc]
  refine congrArg (· ≫ ranEvaluation X W) (Prestack.prod.hom_ext ?_ ?_)
  · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst, Prestack.prod.map_fst]
  · rw [Category.assoc, Prestack.prod.lift_snd, ← Category.assoc, Prestack.prod.map_snd,
      Prestack.prod.map_snd, Category.assoc]

theorem map_familyEvaluation_toBase (A : SubsetFamily X) {Y : Prestack k}
    (m : Y ⟶ (functorDeRham k).obj A.index) :
    (Prestack.prod.map (𝟙 _) m ≫ familyEvaluation X W A) ≫ spreadOver.toBase X W _ =
      Prestack.prod.snd _ _ ≫ m :=
  (Category.assoc _ _ _).trans ((congrArg (Prestack.prod.map (𝟙 _) m ≫ ·)
    (familyEvaluation_toBase X W A)).trans (Prestack.prod.map_snd _ _))

/-- Evaluation near marked finite subsets. -/
theorem familyEvaluation_marked_toRan :
    familyEvaluation X W (.markedSubsets X ι) ≫ spreadOver.toRan X W _ =
      Prestack.prod.map (𝟙 _) (markedRan.subset X ι) ≫ ranEvaluation X W := by
  refine (familyEvaluation_toRan X W _).trans (congrArg (· ≫ ranEvaluation X W) ?_)
  refine Prestack.prod.hom_ext ((Prestack.prod.lift_fst _ _).trans ?_)
    ((Prestack.prod.lift_snd _ _).trans (Prestack.prod.map_snd _ _).symm)
  exact ((Prestack.prod.map_fst _ _).trans (Category.comp_id _)).symm

/-- Evaluation near marked finite subsets keeps choices of marks. -/
theorem map_relabelMarks_familyEvaluation (φ : ι → κ) :
    Prestack.prod.map (𝟙 (localSystems X W)) (relabelMarks X φ) ≫
      familyEvaluation X W (.markedSubsets X ι) =
        familyEvaluation X W (.markedSubsets X κ) ≫ (spreads X W).map (relabelMarked φ) :=
  (familyEvaluation_map W (relabelMarked φ)).symm

variable (ι) [Finite ι] [Nonempty ι]

/-- Evaluation near the entries of tuples is restriction to tuples. -/
theorem restrictToTuple_tuplesSpreadIso_inv :
    restrictToTuple X W ι ≫ (tuplesSpreadIso X W ι).inv =
      Prestack.prod.map (𝟙 _) (tuplesMarks X ι).hom ≫ familyEvaluation X W (.tuples X ι) := by
  refine spreadOver.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (restrictToTuple X W ι ≫ ·)
      (tuplesSpreadIso_inv_toRan X W ι)).trans (restrictToTuple_spreadRange X W ι))).trans
        (Eq.trans ?_ (map_familyEvaluation_toRan X W (.tuples X ι) (tuplesMarks X ι).hom
          (tupleRange X ι) rfl).symm)
    refine congrArg (· ≫ ranEvaluation X W) (Prestack.prod.hom_ext ?_ ?_)
    · exact (withTuplesRange_fst X W ι).trans
        ((Prestack.prod.map_fst _ _).trans (Category.comp_id _)).symm
    · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  · exact ((Category.assoc _ _ _).trans ((congrArg (restrictToTuple X W ι ≫ ·)
      (tuplesSpreadIso_inv_toBase X W ι)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (tuplesMarks X ι).hom) (restrictToTuple_comp_spreadProj X W ι))))).trans
          (map_familyEvaluation_toBase X W (.tuples X ι) (tuplesMarks X ι).hom).symm

omit [Finite ι] [Nonempty ι] in
variable {ι} in
/-- Restriction to tuples keeps maps of labels. -/
theorem map_tuplesDiagonal_restrictToTuple (φ : ι → κ) :
    Prestack.prod.map (𝟙 (localSystems X W)) (tuplesDiagonal X φ) ≫ restrictToTuple X W ι =
      restrictToTuple X W κ ≫ spreadDiagonal X W φ :=
  (congrArg (· ≫ restrictToTuple X W ι) (tupleChange_eq_map X W φ)).symm.trans
    (restrictToTuple_spreadDiagonal X W φ).symm

/-- **Evaluation near marked subsets restricts to restriction to the marks.** -/
theorem familyEvaluation_restrictToMarks :
    familyEvaluation X W (.markedSubsets X ι) ≫ restrictToMarks X W ι =
      Prestack.prod.map (𝟙 _) (markedRan.tuple X ι) ≫ restrictToTuple X W ι := by
  have h : restrictToTuple X W ι = (Prestack.prod.map (𝟙 _) (tuplesMarks X ι).hom ≫
      familyEvaluation X W (.tuples X ι)) ≫ (tuplesSpreadIso X W ι).hom :=
    (Iso.comp_inv_eq _).mp (restrictToTuple_tuplesSpreadIso_inv X W ι)
  have h' : markedRan.tuple X ι ≫ (tuplesMarks X ι).hom =
      (functorDeRham k).map (onlyMarks (X := X) (ι := ι)).index :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuplesMarks X ι).inv_hom_id).trans
      (Category.comp_id _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesSpreadIso X W ι).hom)
    ((familyEvaluation_map W onlyMarks).trans ?_)).trans ((Category.assoc _ _ _).trans
      (congrArg (Prestack.prod.map (𝟙 _) (markedRan.tuple X ι) ≫ ·) h.symm)))
  exact (congrArg (· ≫ familyEvaluation X W (.tuples X ι)) (prodMap_of_comp _ h').symm).trans
    (Category.assoc _ _ _)

variable {ι} (v : ι → κ) [Finite κ] [Nonempty κ]

omit [Finite ι] [Nonempty ι] in
/-- The entries of a tuple of distinct points, with some of them as marks. -/
def distinctChosen : distinctSpread X W κ ⟶ (spreads X W).obj (.markedSubsets X ι) :=
  distinctSpreadInclusion X W κ ≫ (tuplesSpreadIso X W κ).inv ≫ (spreads X W).map (chosenMarks v)

omit [Finite ι] [Nonempty ι] in
theorem distinctChosen_toRan : distinctChosen X W v ≫ spreadOver.toRan X W _ =
    distinctSpreadInclusion X W κ ≫ spreadRange X W κ :=
  (Category.assoc _ _ _).trans (congrArg (distinctSpreadInclusion X W κ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg ((tuplesSpreadIso X W κ).inv ≫ ·)
      (spreads_map_toRan X W (chosenMarks v) rfl)).trans (tuplesSpreadIso_inv_toRan X W κ))))

theorem distinctChosen_restrictToMarks : distinctChosen X W v ≫ restrictToMarks X W ι =
    distinctSpreadInclusion X W κ ≫ spreadDiagonal X W v := by
  refine (Category.assoc _ _ _).trans (congrArg (distinctSpreadInclusion X W κ ≫ ·) ?_)
  rw [Category.assoc, Iso.inv_comp_eq, ← map_relabel_comp_tuplesSpreadIso, restrictToMarks,
    ← Category.assoc, ← Functor.map_comp]
  rfl

omit [Finite ι] [Nonempty ι] in
variable {W} in
theorem distinctSpreadMap_distinctChosen {W' : Prestack k} (f : W' ⟶ W) :
    distinctSpreadMap X f κ ≫ distinctChosen X W v =
      distinctChosen X W' v ≫ spreadOverMap X f (.markedSubsets X ι) := by
  have h : spreadMap X f κ ≫ (tuplesSpreadIso X W κ).inv =
      (tuplesSpreadIso X W' κ).inv ≫ spreadOverMap X f (.tuples X κ) := by
    rw [Iso.comp_inv_eq, Category.assoc, spreadOverMap_tuplesSpreadIso, Iso.inv_hom_id_assoc]
  have h' : spreadOverMap X f (.tuples X κ) ≫ (spreads X W).map (chosenMarks v) =
      (spreads X W').map (chosenMarks v) ≫ spreadOverMap X f (.markedSubsets X ι) :=
    ((spreadsMap X f).naturality _).symm
  rw [distinctChosen, distinctChosen, ← Category.assoc, distinctSpreadMap_inclusion, Category.assoc,
    ← Category.assoc (spreadMap X f κ), h, Category.assoc, h', Category.assoc, Category.assoc]

variable (κ) in
/-- **Restriction of local systems to the neighbourhoods of distinct points**, where some of them
are marks. -/
theorem exists_distinctEvaluation :
    ∃ e : Prestack.prod (localSystems X W) (distinctTuples X κ) ⟶ distinctSpread X W κ,
      e ≫ distinctSpreadInclusion X W κ =
        Prestack.prod.map (𝟙 _) (distinctInclusion X κ) ≫ restrictToTuple X W κ ∧
      ∀ {ι : Type u} (v : ι → κ), e ≫ distinctChosen X W v =
        Prestack.prod.map (𝟙 _) (distinctMarked X κ v) ≫
          familyEvaluation X W (.markedSubsets X ι) := by
  obtain ⟨e, -, he⟩ := exists_hom_of_isPullback
    (Prestack.subprestack.isPullback_map distinctPoints_closed (spreadProj X W κ))
    (Prestack.prod.snd (localSystems X W) (distinctTuples X κ))
    (Prestack.prod.map (𝟙 _) (distinctInclusion X κ) ≫ restrictToTuple X W κ) (by
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (restrictToTuple_comp_spreadProj X W κ)).trans (Prestack.prod.map_snd _ _))))
  refine ⟨e, he, fun {ι} v => ?_⟩
  have h : distinctInclusion X κ ≫ (tuplesMarks X κ).hom ≫
      (functorDeRham k).map (chosenMarks (X := X) v).index = distinctMarked X κ v := rfl
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesSpreadIso X W κ).inv ≫
    (spreads X W).map (chosenMarks v)) he).trans (Category.assoc _ _ _))).trans ?_
  refine (congrArg (Prestack.prod.map (𝟙 _) (distinctInclusion X κ) ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (spreads X W).map (chosenMarks v))
      (restrictToTuple_tuplesSpreadIso_inv X W κ)).trans ((Category.assoc _ _ _).trans
        (congrArg (Prestack.prod.map (𝟙 _) (tuplesMarks X κ).hom ≫ ·)
          (familyEvaluation_map W (chosenMarks v))))))).trans ?_
  refine Eq.trans (congrArg (Prestack.prod.map (𝟙 _) (distinctInclusion X κ) ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ familyEvaluation X W (.markedSubsets X ι))
      (prodMap_of_comp _ rfl)))) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ familyEvaluation X W (.markedSubsets X ι)) (prodMap_of_comp _ h)))

end MainEquivalence
