import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedFamily

/-!
# The indices of framed prestacks

The framed prestack over a family of finite subsets maps to the de Rham stack of the indices of the
family, naturally in the family.  It changes base along maps of families that keep the subsets.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.toIndex`, with
  `SatakeTheory.CoarseFunctor.FramedFamily.map_toIndex`.
* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_toIndex`: change of the base.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (Prestack.algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) {A B : FramedFamily x}

variable (A) in
/-- The index of a point of a framed prestack. -/
def toIndex : (framedSpreads x e he).obj A ⟶ (functorDeRham k).obj A.obj.index :=
  (forgetFrame _ (pointValue x W) e he).app A ≫ spreadOver.toBase X W (familyMap X A.obj.subset)

theorem map_toIndex (f : A ⟶ B) : (framedSpreads x e he).map f ≫ toIndex e he B =
    toIndex e he A ≫ (functorDeRham k).map f.hom.index :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ spreadOver.toBase X W _)
    ((forgetFrame _ (pointValue x W) e he).naturality f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (spreadOver.shrink_toBase W f.hom.index f.hom.subset_le)).trans
        (Category.assoc _ _ _).symm)))

/-- **Framed prestacks change base** along maps of families that keep the subsets. -/
theorem isPullback_toIndex (f : A ⟶ B) (hf : f.hom.index ≫ B.obj.subset = A.obj.subset) :
    IsPullback (Prestack.Hom.points ((framedSpreads x e he).map f))
      (Prestack.Hom.points (toIndex e he A)) (Prestack.Hom.points (toIndex e he B))
      (Prestack.Hom.points ((functorDeRham k).map f.hom.index)) :=
  (isPullback_forgetFrame (pointValue x W) e he f).paste_vert
    (spreadOver.isPullback_shrink_toBase W f.hom.index hf f.hom.subset_le)

end SatakeTheory.CoarseFunctor.FramedFamily

end
