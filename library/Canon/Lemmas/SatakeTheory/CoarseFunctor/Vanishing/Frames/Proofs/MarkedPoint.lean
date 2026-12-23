import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies

/-!
# The finite subsets that contain a point, as finite subsets with this mark

Let `x` be a point of a curve `X`.  The finite subsets of `X` that contain `x` are those with marks
whose marks are all `x`.  So the prestack of maps out of their neighbourhoods is the fibre at `x` of
that over the finite subsets with marks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.pointMarked`: the subsets with the point as mark.
* `SatakeTheory.CoarseFunctor.FramedFamily.constantPoint`: the point as a tuple of points.
* `SatakeTheory.CoarseFunctor.FramedFamily.markPoint`: the maps from their neighbourhoods, with
  `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_markPoint`: they are the fibre.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsSpectral FurtherNotions
open DerivedGeometry.Prestack (algebraPoints)
open LanglandsStatement (tuplesDeRham)

noncomputable section

/-- The elements of a constant functor at a point are the objects. -/
theorem CategoryTheory.isIso_nerveMap_π_const_punit {C : Type (u + 1)} [Category.{u} C] :
    IsIso (nerveMap (CategoryOfElements.π ((Functor.const C).obj PUnit.{u + 1}))) :=
  let G : C ⥤ ((Functor.const C).obj PUnit.{u + 1}).Elements :=
    { obj := fun c => ⟨c, PUnit.unit⟩
      map := fun f => ⟨f, rfl⟩ }
  ⟨nerveMap G, rfl, rfl⟩

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k) (ι : Type u)

/-- The finite subsets with marks. -/
def SubsetFamily.marked (X : Over (Spec (CommRingCat.of k))) : SubsetFamily X where
  index := (subsetsWithMarks (algebraPoints X) ι).toFunctor
  subset := (subsetsWithMarks (algebraPoints X) ι).ι ≫ FunctorToTypes.prod.fst

namespace FramedFamily

variable (x : (algebraPoints X).sections)

/-- The subsets that contain the point, with this point as mark. -/
def pointMarked : (all x).obj ⟶ .marked ι X where
  index :=
    { app R := ↾fun S => ⟨(S.1, fun _ => x.1 R), Set.range_subset_iff.2 fun _ => S.2⟩
      naturality R R' f := by
        ext S
        exact Subtype.ext (Prod.ext rfl (funext fun _ => (x.2 f).symm)) }
  subset_le _ _ := subset_rfl

/-- The de Rham prestack of the point is the point. -/
def pointDeRham : (functorDeRham k).obj (point x).obj.index ≅ Prestack.point k :=
  have : IsIso (nerveMap (CategoryOfElements.π
      ((ReducedPoints.reducedAlgebras k).ι ⋙ (point x).obj.index))) :=
    isIso_nerveMap_π_const_punit
  ObjectProperty.isoMk _ (Over.isoMk (@asIso _ _ _ _ _
    (ReducedPoints.isPullback_functorDeRhamToReduced _).isIso_snd_of_isIso) (Category.comp_id _))

variable [Finite ι] [Nonempty ι]

/-- The point as a constant tuple of points. -/
def constantPoint : Prestack.point k ⟶ tuplesDeRham X ι :=
  (pointDeRham x).inv ≫ (functorDeRham k).map (pointTuple x ι).index ≫ (tuplesMarks X ι).inv

/-- The subsets that contain the point are those with marks whose marks are the point. -/
theorem isPullback_pointMarked_index : IsPullback (pointMarked ι x).index
    (toPoint (all x)).hom.index ((subsetsWithMarks (algebraPoints X) ι).ι ≫
      FunctorToTypes.prod.snd) (pointTuple x ι).index :=
  IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun _ _ h => Subtype.ext (congrArg (fun y => y.1.1) h.1), fun y _ h =>
      have h : y.1.2 = fun _ => x.1 R := h
      ⟨⟨y.1.1, y.2 ⟨Classical.arbitrary ι, congrFun h _⟩⟩, Subtype.ext (Prod.ext rfl h.symm), rfl⟩⟩

/-- The maps from neighbourhoods of the subsets that contain the point, with this point as mark. -/
def markPoint : (spreads X W).obj (all x).obj ⟶ markedSpread X W ι :=
  ((spreads X W).map (pointMarked ι x) :)

/-- **The subsets that contain the point** are the fibre of those with marks. -/
theorem isPullback_markPoint :
    IsPullback (markPoint W ι x).hom.left
      (Prestack.toPoint ((spreads X W).obj (all x).obj)).hom.left
      (markedSpread.toRan X W ι ≫ markedRan.tuple X ι).hom.left (constantPoint ι x).hom.left := by
  have h {Y Z : Prestack k} (i : Y ≅ Z) : IsIso (Prestack.Hom.points i.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map i.hom))
  have sq : IsPullback (Prestack.Hom.points ((functorDeRham k).map (pointTuple x ι).index))
      (Prestack.Hom.points (pointDeRham x).hom) (Prestack.Hom.points (tuplesMarks X ι).inv)
      (Prestack.Hom.points (constantPoint ι x)) :=
    @IsPullback.of_vert_isIso _ _ _ _ _ _ _ _ _ _ (h (pointDeRham x)) (h (tuplesMarks X ι).symm)
      ⟨congrArg Prestack.Hom.points ((pointDeRham x).hom_inv_id_assoc
        ((functorDeRham k).map (pointTuple x ι).index ≫ (tuplesMarks X ι).inv)).symm⟩
  have sq' := ((spreadOver.isPullback_shrink_toBase W (pointMarked ι x).index rfl
    (pointMarked ι x).subset_le).paste_vert
      (Prestack.isPullback_functorDeRham (isPullback_pointMarked_index ι x))).paste_vert sq
  have e := Prestack.toPoint_ext ((spreadOver.toBase X W (familyMap X (all x).obj.subset) ≫
    (functorDeRham k).map (toPoint (all x)).hom.index) ≫ (pointDeRham x).hom) (Prestack.toPoint _)
  rw [show Prestack.toPoint ((spreads X W).obj (all x).obj) = _ from e.symm]
  exact sq'

end FramedFamily

end SatakeTheory.CoarseFunctor

end
