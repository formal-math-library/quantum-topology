import Canon.Lemmas.InfinityCat.MappingBaseChange

/-!
# Evaluation after a change of base of a mapping object

Let `s : S' ⟶ S` have unique lifts from the first vertex.  A simplex of the mapping object over
`S'`, pushed to `S` and evaluated, is evaluated over `S'` at the pair of the point and the simplex
of `S'`, and then sent by the map of targets.

## Main results

* `InfinityCat.mappingFibration.evalSimplex_pushSimplex`: for one simplex;
* `InfinityCat.mappingFibration.pushBase_evalMap`: for families of simplices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S S' : SSet.{u}} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s) {N W : Over S}
  {N' W' : Over S'} (g : (Over.pullback s).obj N ⟶ N') (w : (Over.map s).obj W' ⟶ W)

/-- The lift of a constant arrow is constant. -/
theorem constantTriple_liftedArrow {K : SSet.{u}} (σ : K ⟶ S') (z : K ⟶ N.left)
    (hz : 𝟙 K ≫ σ ≫ s = z ≫ N.hom) :
    pullback.lift (𝟙 K) z hz ≫ constantTriple N (σ ≫ s) ≫ liftedArrow hs N σ (σ ≫ s) rfl =
      σ ≫ constantArrows S' := by
  refine hs.arrows_hom_ext ?_ ?_
  · simp only [Category.assoc]
    rw [liftedArrow_source]
    simp only [constantTriple, Category.assoc, pullback.lift_fst_assoc, Category.id_comp,
      constantArrows_arrowSource, Category.comp_id]
  · have e : constantArrows S' ≫ (ihom (Δ[1] : SSet.{u})).map s = s ≫ constantArrows S := by
      rw [constantArrows, constantArrows, ← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
    simp only [liftedArrow, Category.assoc, hs.arrowsLift_map, pullback.lift_snd, e]
    simp only [constantTriple, pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp,
      Category.assoc]

/-- A pushed simplex has the value of the simplex at the pair, sent by the map of targets. -/
theorem evalSimplex_pushSimplex {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N' W' n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = x.base ≫ s)
    (hz' : (pullback.lift z x.base hz ≫ g.left) ≫ N'.hom = x.base) :
    evalSimplex (pushSimplex hs g w x) z hz =
      w.left.app n (evalSimplex (W := W') x (pullback.lift z x.base hz ≫ g.left) hz') := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
  refine congrArg SSet.yonedaEquiv ?_
  have hz'' : 𝟙 _ ≫ x.base ≫ s = z ≫ N.hom := (Category.id_comp _).trans hz.symm
  have key : pullback.lift (𝟙 _) z hz'' ≫ constantTriple N (x.base ≫ s) ≫
        triplesLift hs g x.base (x.base ≫ s) rfl =
      pullback.lift (𝟙 _) (pullback.lift z x.base hz ≫ g.left)
          ((Category.id_comp _).trans hz'.symm) ≫ constantTriple N' x.base := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · simp only [triplesLift, constantTriple, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [triplesLift, Category.assoc, pullback.lift_fst, pullback.lift_snd]
      rw [constantTriple_liftedArrow hs]
      simp only [constantTriple, pullback.lift_snd, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [triplesLift, Category.assoc, pullback.lift_snd]
      simp only [constantTriple, pullback.lift_snd]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_))
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
      · simp only [Category.assoc, pullback.lift_snd]
        have h := constantTriple_liftedArrow hs x.base z hz''
        simp only [constantTriple] at h
        rw [reassoc_of% h, constantArrows_arrowTarget, Category.comp_id]
  change pullback.lift (𝟙 _) z hz'' ≫ constantTriple N (x.base ≫ s) ≫
    triplesLift hs g x.base _ rfl ≫ x.map.left ≫ w.left = _
  rw [reassoc_of% key]
  simp only [Category.assoc]

/-- Evaluation after the change of base, on families of simplices. -/
theorem pushBase_evalMap {A : SSet.{u}} (a : A ⟶ (mappingFibration N' W').left)
    (b : A ⟶ pullback N.hom s) (h₁ : a ≫ (mappingFibration N' W').hom = b ≫ pullback.snd N.hom s)
    (h : (a ≫ (pushBase hs g w).left) ≫ (mappingFibration N W).hom =
      (b ≫ pullback.fst N.hom s) ≫ N.hom)
    (h' : a ≫ (mappingFibration N' W').hom = (b ≫ g.left) ≫ N'.hom) :
    pullback.lift (a ≫ (pushBase hs g w).left) (b ≫ pullback.fst N.hom s) h ≫ evalMap N W =
      pullback.lift a (b ≫ g.left) h' ≫ evalMap N' W' ≫ w.left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun q => ?_)
  let x : MappingSimplex N' W' n := a.app n q
  let β := SSet.yonedaEquiv.symm (b.app n q)
  have hb : β ≫ pullback.snd N.hom s = x.base := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) q).symm
  have hz : (β ≫ pullback.fst N.hom s) ≫ N.hom = x.base ≫ s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb]
  have hz' : (pullback.lift (β ≫ pullback.fst N.hom s) x.base hz ≫ g.left) ≫ N'.hom = x.base :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w g)).trans (pullback.lift_snd _ _ _))
  have e : β = pullback.lift (β ≫ pullback.fst N.hom s) x.base hz := by
    refine pullback.hom_ext (pullback.lift_fst _ _ _).symm ?_
    exact hb.trans (pullback.lift_snd _ _ _).symm
  refine Eq.trans ?_ ((evalSimplex_pushSimplex hs g w x (β ≫ pullback.fst N.hom s) hz hz').trans ?_)
  · refine evalSimplex_congr (h := pairRight_hom _) ?_ (SSet.yonedaEquiv.injective ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
        (a ≫ (pushBase hs g w).left) (b ≫ pullback.fst N.hom s) h) n) q
    · rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h) n) q
  · refine congrArg (w.left.app n) (evalSimplex_congr (h' := pairRight_hom _) ?_ ?_)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ h') n) q).symm
    · rw [← e]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ h') n) q).symm

end InfinityCat.mappingFibration

end
