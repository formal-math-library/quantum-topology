import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.PointValue

/-!
# Spread prestacks with a frame at a point

Let all subsets of a family contain a point `x` of the curve.  A map to `W` from the neighbourhood
of such a subset has a value at `x`, and a frame is a lift of this value along a left fibration
`E ⟶ W`.  The framed prestacks are again a strict functor of the family.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.liftedPrestacks`: prestacks over `W` pulled back to `E`, as a functor.
* `SatakeTheory.CoarseFunctor.isPullback_liftedPrestacks_map`
* `SatakeTheory.CoarseFunctor.ContainsPoint x`: the families of subsets that contain a point.
* `SatakeTheory.CoarseFunctor.framedSpreads`: the framed prestacks.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u}

section Lifted

variable [CommRing k] {J : Type*} [Category* J] {W E : Prestack k} (F : J ⥤ Prestack k)
  (v : F ⟶ (Functor.const J).obj W) (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- A map keeps the points of `W`. -/
theorem points_map_comp_app {i j} (f : i ⟶ j) :
    Prestack.Hom.points (F.map f) ≫ Prestack.Hom.points (v.app j) =
      Prestack.Hom.points (v.app i) :=
  congrArg Prestack.Hom.points ((v.naturality f).trans (Category.comp_id _))

/-- Prestacks over `W` with a lift of their points to `E`. -/
def liftedPrestacks : J ⥤ Prestack k where
  obj j := Prestack.strictPullback (v.app j) e he
  map f := ObjectProperty.homMk (Over.homMk (pullback.lift
    (pullback.fst _ _ ≫ Prestack.Hom.points (F.map f)) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (points_map_comp_app F v f)).trans
        pullback.condition)))
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (F.map f))))))
  map_id j := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg Prestack.Hom.points (F.map_id j))).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm)))
    ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)))
  map_comp f g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg Prestack.Hom.points (F.map_comp f g))).trans (Eq.symm ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))))))))
    ((pullback.lift_snd _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))))))

/-- Forgetting the lift. -/
def forgetFrame : liftedPrestacks F v e he ⟶ F where
  app j := Prestack.strictPullback.fst (v.app j) e he
  naturality _ _ _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- The lifted points. -/
def liftedPoint (j : J) : (liftedPrestacks F v e he).obj j ⟶ E :=
  Prestack.strictPullback.snd (v.app j) e he

variable {F}

/-- **A map of prestacks over `W` pulled back to `E` is a pullback of this map.** -/
theorem isPullback_forgetFrame {i j : J} (f : i ⟶ j) :
    IsPullback (Prestack.Hom.points ((liftedPrestacks F v e he).map f))
      (Prestack.Hom.points ((forgetFrame F v e he).app i))
      (Prestack.Hom.points ((forgetFrame F v e he).app j)) (Prestack.Hom.points (F.map f)) := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (Prestack.strictPullback.isPullback_points (v.app j) e he).flip
  rw [points_map_comp_app F v f, show Prestack.Hom.points ((liftedPrestacks F v e he).map f) ≫
    Prestack.Hom.points (Prestack.strictPullback.snd (v.app j) e he) = pullback.snd _ _ from
      pullback.lift_snd _ _ _]
  exact (Prestack.strictPullback.isPullback_points (v.app i) e he).flip

/-- **Pullback squares of prestacks over `W` pull back to `E`.** -/
theorem isPullback_liftedPrestacks_map {a b c d : J} {f : a ⟶ b} {g : a ⟶ c} {h : b ⟶ d}
    {l : c ⟶ d} (w : f ≫ h = g ≫ l)
    (sq : IsPullback (Prestack.Hom.points (F.map f)) (Prestack.Hom.points (F.map g))
      (Prestack.Hom.points (F.map h)) (Prestack.Hom.points (F.map l))) :
    IsPullback (Prestack.Hom.points ((liftedPrestacks F v e he).map f))
      (Prestack.Hom.points ((liftedPrestacks F v e he).map g))
      (Prestack.Hom.points ((liftedPrestacks F v e he).map h))
      (Prestack.Hom.points ((liftedPrestacks F v e he).map l)) := by
  let L := liftedPrestacks F v e he
  have big := (isPullback_forgetFrame v e he f).paste_vert sq
  refine IsPullback.of_bot ?_ (congrArg Prestack.Hom.points ((L.map_comp f h).symm.trans
    ((congrArg L.map w).trans (L.map_comp g l)))) (isPullback_forgetFrame v e he l)
  rw [(isPullback_forgetFrame v e he g).w, (isPullback_forgetFrame v e he h).w]
  exact big

end Lifted

variable [Field k] {X : Over (Spec (CommRingCat.of k))} (x : (Prestack.algebraPoints X).sections)

/-- The families of subsets that contain a point. -/
def ContainsPoint : ObjectProperty (SubsetFamily X) :=
  fun A => ∀ R n, x.1 R ∈ (A.subset.app R n).1

/-- A point marked at all indices. -/
def constantMark (N : CommAlgCat.{u} k ⥤ Type u) : N ⟶ Prestack.algebraPoints X where
  app R := ↾fun _ => x.1 R
  naturality _ _ f := by
    ext
    exact (x.2 f).symm

variable (W : Prestack k)

/-- The value at a point, for the subsets that contain it. -/
def pointValue :
    (ContainsPoint x).ι ⋙ spreads X W ⟶ (Functor.const _).obj W where
  app A := markValue A.obj (constantMark x _) A.property
  naturality A B f := (map_markValue f.hom (constantMark x _) B.property A.property).trans
    (Category.comp_id _).symm

variable {W} {E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- The spread prestacks with a frame at a point. -/
def framedSpreads : (ContainsPoint x).FullSubcategory ⥤ Prestack k :=
  liftedPrestacks ((ContainsPoint x).ι ⋙ spreads X W) (pointValue x W) e he

end SatakeTheory.CoarseFunctor

end
