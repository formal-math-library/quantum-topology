import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.LanglandsStatement.Whittaker.TupleCoproducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartSquares

/-!
# Slices at coproducts of charts as levels of tuples

Let `F : W ⟶ V` be a map of prestacks in groupoids and `b` a coproduct of the charts of the labels
of a simplex.  The dg points of `W` whose image has a map from `b` are those whose image has a tuple
of maps from these charts.  So descent along charts of `V` is descent along slices of `W`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.sliceChange F T b`: a map of sources, on slices;
* `SatakeTheory.CoarseFunctor.sliceLevel`, an isomorphism by
  `SatakeTheory.CoarseFunctor.isIso_sliceLevel`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (sliceTotal)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k] {W' W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- The points under the images of the dg points of a de Rham prestack. -/
abbrev imagePoints : (Prestack.dgPoints W.deRham : SSet.{u + 1}) ⟶ nerve V.obj :=
  classicalPoints W ≫ nerveMap F.toFunctor

variable {Λ : Type (u + 1)} (a : Λ → V.obj) {j : LabelledSimplex Λ} {b : V.obj}
  (ι : ∀ p, a (j.label p) ⟶ b)

/-- A map out of `b` gives a tuple of maps out of the charts. -/
def sliceTuple :
    (F.toFunctor ⋙ coyoneda.obj (op b)).Elements ⥤ (elementTuplesAt a j).Elements where
  obj x := ⟨F.obj x.1, (coproductTuples V a ι).app _ ⟨x.2⟩⟩
  map f := CategoryOfElements.homMk _ _ (F.map f.1)
    ((NatTrans.naturality_apply (coproductTuples V a ι) (F.map f.1) _).symm.trans
      (congrArg ((coproductTuples V a ι).app _) (ULift.ext _ _ f.2)))
  map_id x := CategoryOfElements.ext _ _ _ (F.map_id x.1)
  map_comp f g := CategoryOfElements.ext _ _ _ (F.map_comp f.1 g.1)

/-- The dg points of the slice at `b`, as dg points with a tuple. -/
def sliceLevel : (Prestack.dgPoints (sliceTotal F b).deRham : SSet.{u + 1}) ⟶
    (tupleSlices a (imagePoints F)).obj (op j) :=
  pullback.lift (Prestack.dgPointsMap (deRhamMap (elementsProj W _)))
    (classicalPoints (sliceTotal F b) ≫ nerveMap (sliceTuple F a ι))
    (by
      rw [reassoc_of% dgPointsMap_classicalPoints]
      rfl)

variable {ι}

/-- Out of a coproduct of the charts these are all the tuples. -/
theorem isPullback_sliceTuple
    (hι : ∀ {y : V.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p) :
    IsPullback (nerveMap (sliceTuple F a ι) :
        (nerve (F.toFunctor ⋙ coyoneda.obj (op b)).Elements : SSet.{u + 1}) ⟶ _)
      (nerveMap (CategoryOfElements.π _)) (nerveMap (CategoryOfElements.π _))
      (nerveMap F.toFunctor) := by
  have := isIso_coproductTuples V a ι hι
  have hb (v : V.obj) : Function.Bijective ((coproductTuples V a ι).app v) :=
    (isIso_iff_bijective _).1 inferInstance
  refine Vanishing.isPullback_of_vertices rfl
    (ReducedPoints.isDiscreteLeftFibration_elements_small _)
    (isDiscreteLeftFibration_nerveMap_π _) fun x y h => ?_
  change ComposableArrows (elementTuplesAt a j).Elements 0 at x
  change ComposableArrows W.obj 0 at y
  have h₀ : (x.obj 0).1 = F.obj (y.obj 0) :=
    congrArg (fun z : ComposableArrows V.obj 0 => z.obj 0) h
  obtain ⟨t, ht⟩ := exists_eq_elements (F := elementTuplesAt a j) h₀
  obtain ⟨f, rfl⟩ := (hb _).2 t
  refine ⟨ComposableArrows.mk₀ (⟨y.obj 0, f.down⟩ : (F.toFunctor ⋙ coyoneda.obj (op b)).Elements),
    ⟨ComposableArrows.ext₀ ht.symm, ComposableArrows.ext₀ rfl⟩, fun z hz => ?_⟩
  have key : ∀ e : (F.toFunctor ⋙ coyoneda.obj (op b)).Elements,
      (sliceTuple F a ι).obj e = ⟨_, (coproductTuples V a ι).app _ f⟩ → e.1 = y.obj 0 →
        e = ⟨y.obj 0, f.down⟩ := by
    rintro ⟨w, g⟩ h₁ (rfl : w = _)
    exact congrArg (Sigma.mk _) (congrArg ULift.down ((hb _).1 (eq_of_heq (Sigma.mk.inj h₁).2)))
  refine ComposableArrows.ext₀ (key _ ?_ ?_)
  · exact (congrArg (fun z : ComposableArrows (elementTuplesAt a j).Elements 0 => z.obj 0)
      hz.1).trans ht
  · exact congrArg (fun z : ComposableArrows W.obj 0 => z.obj 0) hz.2

/-- **The slice at a coproduct of the charts of a simplex is its level.** -/
theorem isIso_sliceLevel
    (hι : ∀ {y : V.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p) :
    IsIso (sliceLevel F a ι) := by
  have h := ((isPullback_dgPointsMap_classicalPoints (elementsProj W
    (F.toFunctor ⋙ coyoneda.obj (op b)))).paste_horiz (isPullback_sliceTuple F a hι)).flip
  have e : sliceLevel F a ι = h.isoPullback.hom := pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
    ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
  exact e ▸ h.isoPullback.isIso_hom

/-- The slice lies over its base. -/
theorem sliceLevel_base :
    sliceLevel F a ι ≫ (tupleSlicesBase a (imagePoints F)).app (op j) =
      Prestack.dgPointsMap (deRhamMap (elementsProj W _)) :=
  pullback.lift_fst _ _ _

section Change

variable (T : W'.toBasedCategory ⥤ᵇ W.toBasedCategory)

/-- Change of the source of a slice. -/
def sliceChange (b : V.obj) :
    (sliceTotal (T.comp F) b).toBasedCategory ⥤ᵇ (sliceTotal F b).toBasedCategory where
  toFunctor := elementsBaseMap T.toFunctor (F.toFunctor ⋙ coyoneda.obj (op b))
  w := congrArg (CategoryOfElements.π (T.toFunctor ⋙ F.toFunctor ⋙ coyoneda.obj (op b)) ⋙ ·) T.w

/-- It lies over the map of the sources. -/
theorem deRhamMap_sliceChange_comp (b : V.obj) :
    deRhamMap (sliceChange F T b) ≫ deRhamMap (elementsProj W _) =
      deRhamMap (elementsProj W' _) ≫ deRhamMap T :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

/-- The points under the images of dg points follow a map of the sources. -/
theorem dgPointsMap_imagePoints :
    Prestack.dgPointsMap (deRhamMap T) ≫ imagePoints F = imagePoints (T.comp F) :=
  dgPointsMap_classicalPoints T =≫ nerveMap F.toFunctor

/-- The levels follow a map of the sources. -/
theorem sliceLevel_change :
    sliceLevel (T.comp F) a ι ≫ (tupleSlicesMap a (imagePoints F)
        (Prestack.dgPointsMap (deRhamMap T)) _ (dgPointsMap_imagePoints F T)).app (op j) =
      Prestack.dgPointsMap (deRhamMap (sliceChange F T b)) ≫ sliceLevel F a ι := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((pullback.lift_fst _ _ _ =≫ _).trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg
      (Prestack.dgPointsMap (deRhamMap (sliceChange F T b)) ≫ ·) (sliceLevel_base F a))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg
      (Prestack.dgPointsMap (deRhamMap (sliceChange F T b)) ≫ ·) (pullback.lift_snd _ _ _))).symm)
    rw [reassoc_of% dgPointsMap_classicalPoints]
    rfl

end Change

end SatakeTheory.CoarseFunctor

end
