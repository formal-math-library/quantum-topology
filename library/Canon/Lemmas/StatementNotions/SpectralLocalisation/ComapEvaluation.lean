import Canon.Lemmas.InfinityCat.MappingBaseChange

/-!
# Evaluation of restricted simplices of a mapping object

Let `s : S' ⟶ S` and let `N₁` over `S'` map to `N` over `S`.  The maps out of `N` restrict to `N₁`,
and the value of a restriction at a point of `N₁` is the value at its image in `N`.

## Main results

* `InfinityCat.mappingFibration.evalSimplex_comapSimplex`: for one simplex;
* `InfinityCat.mappingFibration.comap_evalMap`: for families of simplices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N W : Over S} {N₁ : Over S'}

/-- The value of a restricted simplex of a mapping object. -/
theorem evalSimplex_comapSimplex (g : (Over.map s).obj N₁ ⟶ N) {n : SimplexCategoryᵒᵖ}
    (σ : SSet.stdSimplex.obj n.unop ⟶ S') (x : MappingSimplex N W n) (h : σ ≫ s = x.base)
    (z : SSet.stdSimplex.obj n.unop ⟶ N₁.left) (hz : z ≫ N₁.hom = σ)
    (hz' : (z ≫ g.left) ≫ N.hom = x.base) :
    (pullback.fst W.hom s).app n (evalSimplex (comapSimplex s g σ x h) z hz) =
      evalSimplex x (z ≫ g.left) hz' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  have e : constantArrows S' ≫ (ihom (Δ[1] : SSet.{u})).map s = s ≫ constantArrows S := by
    rw [constantArrows, constantArrows, ← MonoidalClosed.curry_natural_right,
      ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
  have key : pullback.lift (𝟙 _) z (by simp [hz]) ≫ constantTriple N₁ σ ≫
        triplesAlong s g σ x.base h =
      pullback.lift (𝟙 _) (z ≫ g.left) (by simpa using hz'.symm) ≫ constantTriple N x.base := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
      simp only [triplesAlong, constantTriple, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [e, Category.id_comp, Category.id_comp, reassoc_of% h]
  refine Eq.trans ?_ ((congrArg (· ≫ x.map.left) key).trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (constantTriple N₁ σ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Restriction followed by evaluation is evaluation at the image. -/
theorem comap_evalMap (g : (Over.map s).obj N₁ ⟶ N) {A : SSet.{u}}
    (a : A ⟶ pullback (mappingFibration N W).hom s) (b : A ⟶ N₁.left)
    (h : (a ≫ (comap s g W).left) ≫ (mappingFibration N₁ ((Over.pullback s).obj W)).hom =
      b ≫ N₁.hom)
    (h' : (a ≫ pullback.fst _ _) ≫ (mappingFibration N W).hom = (b ≫ g.left) ≫ N.hom) :
    pullback.lift (a ≫ (comap s g W).left) b h ≫
        evalMap N₁ ((Over.pullback s).obj W) ≫ pullback.fst W.hom s =
      pullback.lift (a ≫ pullback.fst _ _) (b ≫ g.left) h' ≫ evalMap N W := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun q => ?_)
  let x : MappingSimplex N W n := (pullback.fst (mappingFibration N W).hom s).app n (a.app n q)
  have hx := pairBase_comp s (a.app n q)
  have hz : SSet.yonedaEquiv.symm (b.app n q) ≫ N₁.hom =
      SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n (a.app n q)) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h n) q).symm.trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (comap s g W)) n) (a.app n q)
  have hz' : (SSet.yonedaEquiv.symm (b.app n q) ≫ g.left) ≫ N.hom = x.base :=
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w g)).trans
      (Category.assoc _ _ _).symm)).trans ((congrArg (· ≫ s) hz).trans hx)
  refine Eq.trans ?_ ((evalSimplex_comapSimplex s g _ x hx _ hz hz').trans ?_)
  · refine congrArg ((pullback.fst W.hom s).app n)
      (evalSimplex_congr (h := pairRight_hom _) ?_ ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
        (a ≫ (comap s g W).left) b h) n) q
    · exact congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h) n) q)
  · refine (evalSimplex_congr (h := pairRight_hom _) ?_ ?_).symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h') n) q
    · refine Eq.trans (congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h') n) q)) ?_
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl

end InfinityCat.mappingFibration

end
