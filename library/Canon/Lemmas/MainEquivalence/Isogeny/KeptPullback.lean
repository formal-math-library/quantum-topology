import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex

/-!
# Pullback of families on correspondences and restriction to some of the colours

Restriction to some of the colours of a family on correspondences commutes with pullback along maps
of spaces over the operations.

## Main results

* `InfinityCat.keep_comp_pullback`
* `InfinityCat.pullback_comp_keep`: where the spaces over the kept colours stay the same, the
  pullback is not seen after restriction.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} {n : ℕ} (ι : PositionEmbedding Φ π π')
  {B E W₁ W₂ W₁' W₂' : SSet.{w}} {ω₁ : W₁ ⟶ nerve (Operation π)} {ω₂ : W₂ ⟶ nerve (Operation π)}
  {ω₁' : W₁' ⟶ nerve (Operation π')} {ω₂' : W₂' ⟶ nerve (Operation π')} {β₁ : W₁ ⟶ B}
  {β₂ : W₂ ⟶ B} {β₁' : W₁' ⟶ B} {β₂' : W₂' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  {α₁ : pullback (nerveMap (KeptOperation.toKept ι)) ω₁' ⟶ W₁}
  {α₂ : pullback (nerveMap (KeptOperation.toKept ι)) ω₂' ⟶ W₂}
  (hω₁ : α₁ ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hω₂ : α₂ ≫ ω₂ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ₁ : α₁ ≫ β₁ = pullback.snd _ _ ≫ β₁') (hβ₂ : α₂ ≫ β₂ = pullback.snd _ _ ≫ β₂')
  {g : W₁ ⟶ W₂} (hg : g ≫ ω₂ = ω₁) (hgβ : g ≫ β₂ = β₁) {g' : W₁' ⟶ W₂'} (hg' : g' ≫ ω₂' = ω₁')
  (hgβ' : g' ≫ β₂' = β₁')

/-- The map of the points over the operations with kept output. -/
def keptPointsMap : pullback (nerveMap (KeptOperation.toKept ι)) ω₁' ⟶
    pullback (nerveMap (KeptOperation.toKept ι)) ω₂' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g')
    (by rw [Category.assoc, hg']; exact pullback.condition)

theorem partPoints.map_toKept (σ : ComposableArrows O n) :
    partPoints.map g' hg' (σ ⋙ Φ) ≫ partPoints.toKept ι σ =
      partPoints.toKept ι σ ≫ keptPointsMap ι hg' := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, partPoints.toKept, keptPointsMap, partPoints.toKept,
      pullback.lift_fst, pullback.lift_fst, pullback.lift_fst, partPoints.map,
      pullback.lift_fst_assoc]
  · rw [Category.assoc, Category.assoc, partPoints.toKept, keptPointsMap, partPoints.toKept,
      pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc, partPoints.map,
      pullback.lift_snd]

theorem partPoints.map_keep (h : keptPointsMap ι hg' ≫ α₂ = α₁ ≫ g) (σ : ComposableArrows O n) :
    partPoints.map g' hg' (σ ⋙ Φ) ≫ partPoints.keep ι α₂ hω₂ σ =
      partPoints.keep ι α₁ hω₁ σ ≫ partPoints.map g hg σ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, partPoints.keep_fst, partPoints.map,
      pullback.lift_fst_assoc, partPoints.map, pullback.lift_fst, partPoints.keep_fst]
  · rw [Category.assoc, Category.assoc, partPoints.keep_snd, ← Category.assoc,
      partPoints.map_toKept, Category.assoc, h, partPoints.map, pullback.lift_snd,
      reassoc_of% partPoints.keep_snd ι α₁ hω₁ σ]

/-- **Restriction to some of the colours commutes with pullback.** -/
theorem keep_comp_pullback (h : keptPointsMap ι hg' ≫ α₂ = α₁ ≫ g) :
    correspondenceFamily.keep ι p α₂ hω₂ hβ₂ ≫ correspondenceFamily.pullback p g' hg' hgβ' =
      correspondenceFamily.pullback p g hg hgβ ≫ correspondenceFamily.keep ι p α₁ hω₁ hβ₁ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CorrespondenceSimplex.mk_congr ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x.2.1) (partPoints.map_keep ι hω₁ hω₂ hg hg' h x.1)).trans
      (Category.assoc _ _ _))) _ _

theorem partPoints.keep_comp_map {α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁' ⟶ W₂}
    (hα : α ≫ ω₂ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι)) (h : α₁ ≫ g = α)
    (σ : ComposableArrows O n) :
    partPoints.keep ι α₁ hω₁ σ ≫ partPoints.map g hg σ = partPoints.keep ι α hα σ := by
  subst h
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, partPoints.map, pullback.lift_fst, partPoints.keep_fst, partPoints.keep_fst]
  · rw [Category.assoc, partPoints.map, pullback.lift_snd, partPoints.keep_snd,
      reassoc_of% partPoints.keep_snd ι α₁ hω₁ σ]

/-- **Pullback followed by restriction to colours whose spaces stay the same.** -/
theorem pullback_comp_keep {α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁' ⟶ W₂}
    (hα : α ≫ ω₂ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hαβ : α ≫ β₂ = pullback.snd _ _ ≫ β₁') (h : α₁ ≫ g = α) :
    correspondenceFamily.pullback p g hg hgβ ≫ correspondenceFamily.keep ι p α₁ hω₁ hβ₁ =
      correspondenceFamily.keep ι p α hα hαβ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CorrespondenceSimplex.mk_congr ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.2.1) (partPoints.keep_comp_map ι hω₁ hg hα h x.1))) _ _

end InfinityCat
