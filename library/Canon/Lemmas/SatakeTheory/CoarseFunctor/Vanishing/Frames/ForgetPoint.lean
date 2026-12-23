import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ShrinkFibration

/-!
# Adding a framed point to finite subsets

Let `x` be a point of a curve.  Every family of finite subsets has a family of the same subsets
together with `x`, over which there are framed prestacks.  These map to the spread prestacks of the
given family, by forgetting the frame and the point.  This map is a left fibration, and it changes
base when the family changes but the subsets do not.  The framed prestacks also map to the spread
prestack of all finite subsets, by forgetting only the frame.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.withPoint`
* `SatakeTheory.CoarseFunctor.FramedFamily.forgetPoint`
* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_forgetPoint`
* `SatakeTheory.CoarseFunctor.FramedFamily.forgetAll`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections)

namespace FramedFamily

/-- The subsets of a family together with the point. -/
abbrev withPoint (B : SubsetFamily X) : FramedFamily x :=
  (point x).extend B

variable {B B' : SubsetFamily X}

/-- Adding the point is functorial. -/
def withPointMap (f : B ⟶ B') : withPoint x B ⟶ withPoint x B' :=
  ObjectProperty.homMk (SubsetFamily.union.lift SubsetFamily.union.fst
    (SubsetFamily.union.snd ≫ f))

variable {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Hom.points e))

/-- Forgetting the frame and the point. -/
def forgetPoint (B : SubsetFamily X) :
    (framedSpreads x e he).obj (withPoint x B) ⟶ (spreads X W).obj B :=
  (forgetFrame _ (pointValue x W) e he).app _ ≫ (spreads X W).map SubsetFamily.union.snd

/-- Forgetting the frame and the point is natural in the family. -/
theorem map_withPointMap_forgetPoint (f : B ⟶ B') :
    (framedSpreads x e he).map (withPointMap x f) ≫ forgetPoint x e he B' =
      forgetPoint x e he B ≫ (spreads X W).map f := by
  have h₁ : (framedSpreads x e he).map (withPointMap x f) ≫
      (forgetFrame _ (pointValue x W) e he).app (withPoint x B') =
      (forgetFrame _ (pointValue x W) e he).app (withPoint x B) ≫
        (spreads X W).map (withPointMap x f).hom :=
    (forgetFrame _ (pointValue x W) e he).naturality (withPointMap x f)
  have h₀ : (withPointMap x f).hom ≫ (SubsetFamily.union.snd : (withPoint x B').obj ⟶ B') =
      (SubsetFamily.union.snd : (withPoint x B).obj ⟶ B) ≫ f := rfl
  have h₂ := ((spreads X W).map_comp _ _).symm.trans
    ((congrArg (spreads X W).map h₀).trans ((spreads X W).map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- **Forgetting the frame and the point changes base** along maps of families that keep the
subsets. -/
theorem isPullback_forgetPoint (f : B ⟶ B') (hf : f.index ≫ B'.subset = B.subset) :
    IsPullback (Hom.points ((framedSpreads x e he).map (withPointMap x f)))
      (Hom.points (forgetPoint x e he B)) (Hom.points (forgetPoint x e he B'))
      (Hom.points ((spreads X W).map f)) := by
  have sq : IsPullback (withPointMap x f).hom.index
      (SubsetFamily.union.snd : (withPoint x B).obj ⟶ B).index
      (SubsetFamily.union.snd : (withPoint x B').obj ⟶ B').index f.index := by
    refine IsPullback.of_forall_isPullback_app fun R => ?_
    rw [Types.isPullback_iff]
    exact ⟨rfl, fun p q ⟨_, h⟩ => Prod.ext rfl h,
      fun p q h => ⟨(p.1, q), Prod.ext rfl h.symm, rfl⟩⟩
  have hsub : (withPointMap x f).hom.index ≫ (withPoint x B').obj.subset =
      (withPoint x B).obj.subset := by
    ext R p
    have h : B'.subset.app R (f.index.app R p.2) = B.subset.app R p.2 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hf R) p.2
    exact Subtype.ext (congrArg (fun S : (finiteSubsets (Prestack.algebraPoints X)).obj R =>
      ((point x).obj.subset.app R p.1).1 ∪ S.1) h)
  exact (isPullback_forgetFrame (pointValue x W) e he (withPointMap x f)).paste_vert
    (isPullback_spreads_map W sq hsub hf)

/-- A family of subsets maps to all finite subsets. -/
def toSubsets (A : SubsetFamily X) : A ⟶ .ofKind ⊤ :=
  SubsetFamily.toKind fun _ _ => Set.mem_univ _

/-- Forgetting the frame, for all subsets that contain the point. -/
def forgetAll : (framedSpreads x e he).obj (all x) ⟶ (spreads X W).obj (.ofKind ⊤) :=
  (forgetFrame _ (pointValue x W) e he).app (all x) ≫ (spreads X W).map (toSubsets _)

/-- Forgetting the frame, for a family of subsets that contain the point. -/
theorem map_toAll_forgetAll (A : FramedFamily x) :
    (framedSpreads x e he).map (toAll A) ≫ forgetAll x e he =
      (forgetFrame _ (pointValue x W) e he).app A ≫ (spreads X W).map (toSubsets A.obj) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((forgetFrame _ (pointValue x W) e he).naturality (toAll A))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((spreads X W).map_comp _ _).symm)))

end FramedFamily

end SatakeTheory.CoarseFunctor

end
