import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Unions
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedRan

/-!
# The spread prestacks of all subsets and of tuples

For the family of all finite subsets the spread prestack is `W_Ran`, and for the family of the sets
of entries of tuples with a fixed finite set of labels it is `W_{X^ι}`.

## Main definitions

* `SatakeTheory.CoarseFunctor.allSpreadIso`: all finite subsets.
* `SatakeTheory.CoarseFunctor.SubsetFamily.tuples ι`, `SatakeTheory.CoarseFunctor.tuplesSpreadIso`:
  the tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  FurtherNotions LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

theorem isIso_points_toRan :
    IsIso (Prestack.Hom.points (spreadOver.toRan X W
      (familyMap X (SubsetFamily.ofKind (X := X) ⊤).subset))) := by
  have h : IsIso (familyMap X (SubsetFamily.ofKind (X := X) ⊤).subset) :=
    inferInstanceAs (IsIso ((functorDeRham k).map (⊤ : Subfunctor (finiteSubsets
      (Prestack.algebraPoints X))).ι))
  have : IsIso (Prestack.Hom.points (familyMap X (SubsetFamily.ofKind (X := X) ⊤).subset)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map
      (familyMap X (SubsetFamily.ofKind (X := X) ⊤).subset)))
  exact (spreadOver.isPullback X W _).isIso_fst_of_isIso

/-- Over all finite subsets the spread prestack is `W_Ran`. -/
def allSpreadIso : (spreads X W).obj (.ofKind ⊤) ≅ ranSpread X W :=
  ObjectProperty.isoMk _ (Over.isoMk (@asIso _ _ _ _ _ (isIso_points_toRan X W))
    (Prestack.Hom.points_proj (spreadOver.toRan X W _)))

variable (ι : Type u) [Finite ι] [Nonempty ι]

/-- The sets of entries of tuples. -/
def SubsetFamily.tuples : SubsetFamily X :=
  ⟨marks (Prestack.algebraPoints X) ι, rangeMarks X ι⟩

/-- The points of `W_{X^ι}` are those of `W_Ran` over the tuples. -/
theorem isPullback_spreadRange_tuples :
    IsPullback (Prestack.Hom.points (spreadRange X W ι))
      (Prestack.Hom.points (spreadProj X W ι ≫ (tuplesMarks X ι).hom))
      (Prestack.Hom.points (ranSpreadProj X W))
      (Prestack.Hom.points (familyMap X (SubsetFamily.tuples X ι).subset)) := by
  have : IsIso (Prestack.Hom.points (tuplesMarks X ι).hom) :=
    ⟨Prestack.Hom.points (tuplesMarks X ι).inv,
      congrArg Prestack.Hom.points (tuplesMarks X ι).hom_inv_id,
      congrArg Prestack.Hom.points (tuplesMarks X ι).inv_hom_id⟩
  have h := (isPullback_spreadRange X W ι).paste_vert
    (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans rfl⟩ :
      IsPullback (Prestack.Hom.points (tupleRange X ι)) (Prestack.Hom.points (tuplesMarks X ι).hom)
        (𝟙 _) (Prestack.Hom.points (familyMap X (rangeMarks X ι))))
  rw [Category.comp_id] at h
  exact h

/-- Over the sets of entries of tuples the spread prestack is `W_{X^ι}`. -/
def tuplesSpreadIso : (spreads X W).obj (.tuples X ι) ≅ spreadPrestack X W ι :=
  (ObjectProperty.isoMk _ (Over.isoMk (isPullback_spreadRange_tuples X W ι).isoPullback
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (isPullback_spreadRange_tuples X W ι).isoPullback_hom_snd).trans
        (Prestack.Hom.points_proj (spreadProj X W ι ≫ (tuplesMarks X ι).hom)))))).symm

theorem tuplesSpreadIso_inv_toRan :
    (tuplesSpreadIso X W ι).inv ≫ spreadOver.toRan X W _ = spreadRange X W ι :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (isPullback_spreadRange_tuples X W ι).isoPullback_hom_fst)

theorem tuplesSpreadIso_inv_toBase :
    (tuplesSpreadIso X W ι).inv ≫ spreadOver.toBase X W _ =
      spreadProj X W ι ≫ (tuplesMarks X ι).hom :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (isPullback_spreadRange_tuples X W ι).isoPullback_hom_snd)

end SatakeTheory.CoarseFunctor

end
