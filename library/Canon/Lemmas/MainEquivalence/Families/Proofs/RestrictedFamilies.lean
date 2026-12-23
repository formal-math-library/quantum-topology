import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.BaseChangeHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts

/-!
# Maps of families and their objects over operators

A map of families over a functor of operators restricts objects over some operators to objects over
their values.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictBase`: the restriction of objects.
* `SatakeTheory.MainEquivalence.restrictBase_baseChangeHo`: as a map of families.
* `SatakeTheory.MainEquivalence.isIso_mapPulledFamily`: isomorphisms of restrictions.
-/

universe u

open CategoryTheory Limits SSet InfinityCat SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

/-- A map of objects over a base change is an isomorphism if both of its parts are. -/
theorem CategoryTheory.Functor.BaseChange.isIso_of_isIso {𝒟 𝒮 𝒳 : Type*} [Category* 𝒟]
    [Category* 𝒮] [Category* 𝒳] {κ : 𝒟 ⥤ 𝒮} {P : 𝒳 ⥤ 𝒮} {x y : BaseChange κ P} (f : x ⟶ y)
    (h : IsIso f.base) (h' : IsIso f.total) : IsIso f := by
  have : P.IsHomLift (κ.mapIso (asIso f.base)).hom (asIso f.total).hom := f.isHomLift
  exact ⟨⟨CategoryTheory.inv f.base, CategoryTheory.inv f.total,
      IsHomLift.inv_lift_inv P (κ.mapIso (asIso f.base)) (asIso f.total)⟩,
    BaseChange.Hom.ext (IsIso.hom_inv_id _) (IsIso.hom_inv_id _),
    BaseChange.Hom.ext (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)⟩

namespace SatakeTheory.MainEquivalence

/-- Maps of fibre products commute with maps of one factor if the maps of this factor do. -/
theorem pullbackLift_comp_lift {𝒞 : Type*} [Category* 𝒞] [HasPullbacks 𝒞]
    {Z B B' A A' E E' : 𝒞} {f : Z ⟶ B} {f' : Z ⟶ B'} {p : A ⟶ B} {p₁ : E ⟶ B} {p' : A' ⟶ B'}
    {p₁' : E' ⟶ B'} (i : A ⟶ E) (m : A ⟶ A') (i' : A' ⟶ E') (m₁ : E ⟶ E') (h₁ h₂ h₃ h₄)
    (h : i ≫ m₁ = m ≫ i') :
    pullback.lift (f := f) (g := p₁) (pullback.fst f p) (pullback.snd f p ≫ i) h₁ ≫
        pullback.lift (f := f') (g := p₁') (pullback.fst f p₁) (pullback.snd f p₁ ≫ m₁) h₂ =
      pullback.lift (f := f') (g := p') (pullback.fst f p) (pullback.snd f p ≫ m) h₃ ≫
        pullback.lift (f := f') (g := p₁') (pullback.fst f' p') (pullback.snd f' p' ≫ i') h₄ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, pullback.lift_fst,
      pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, h,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]

variable {D S S' : Type u} [Category.{0} D] [Category.{0} S] [Category.{0} S'] {A A' : SSet.{u}}
  {p : A ⟶ nerve S} {p' : A' ⟶ nerve S'} {C : S ⥤ S'} {m : A ⟶ A'} (hm : m ≫ p' = p ≫ nerveMap C)
  (κ : D ⥤ S)

/-- The map of the base changes of two families. -/
@[reducible] def mapPulledFamily : pullback (nerveMap κ) p ⟶ pullback (nerveMap (κ ⋙ C)) p' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ m) (by
    rw [Category.assoc, hm, ← pullback.condition_assoc]
    rfl)

include hm in
/-- Restrictions lie over the values of the functor. -/
theorem isHomLift_mapHo {s t : S} {g : s ⟶ t} {a b} {φ : a ⟶ b}
    (hφ : (indexFunctor p).IsHomLift g φ) :
    (indexFunctor p').IsHomLift (C.map g) ((mapHo m).map φ) := by
  have : (mapHo m ⋙ indexFunctor p').IsHomLift (C.map g) φ := by
    rw [mapHo_comp_indexFunctor_eq hm]
    subst_hom_lift (indexFunctor p) g φ
    exact IsHomLift.map (indexFunctor p ⋙ C) φ
  exact isHomLift_map_of_comp _ _ _ _

/-- **The restriction of objects** over some operators. -/
def restrictBase : BaseChange κ (indexFunctor p) ⥤ BaseChange (κ ⋙ C) (indexFunctor p') :=
  BaseChange.lift (κ ⋙ C) (indexFunctor p') (BaseChange.toBase _ _)
    (BaseChange.toTotal _ _ ⋙ mapHo m) fun f => isHomLift_mapHo hm f.isHomLift

variable (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration p')

/-- **Restriction as a map of families.** -/
theorem restrictBase_baseChangeHo : restrictBase hm κ ⋙ baseChangeHo (κ ⋙ C) hp' =
    baseChangeHo κ hp ⋙ mapHo (mapPulledFamily hm κ) := by
  refine comp_baseChangeHo _ hp' ?_ ?_
  · refine Eq.trans ?_ (congrArg (baseChangeHo κ hp ⋙ ·)
      ((SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor
        (pullback.lift_fst _ _ _)))).symm
    exact (baseChangeHo_comp_index _ hp).symm
  · refine Eq.trans ?_ (congrArg (baseChangeHo κ hp ⋙ ·) ((mapHo_comp _ _).symm.trans
      ((congrArg mapHo (pullback.lift_snd _ _ _)).trans (mapHo_comp _ _)))).symm
    exact congrArg (· ⋙ mapHo m) (baseChangeHo_comp_mapHo _ hp).symm

include hp' in
/-- An arrow over an isomorphism is an isomorphism in the base change of the second family if it is
one in this family. -/
theorem isIso_mapPulledFamily {x y : BaseChange κ (indexFunctor p)} (f : x ⟶ y) (hf : IsIso f.base)
    (h : IsIso ((mapHo m).map f.total)) :
    IsIso ((baseChangeHo κ hp ⋙ mapHo (mapPulledFamily hm κ)).map f) := by
  rw [← restrictBase_baseChangeHo hm κ hp hp']
  have := BaseChange.isIso_of_isIso ((restrictBase hm κ).map f) hf h
  exact Functor.map_isIso (baseChangeHo (κ ⋙ C) hp') ((restrictBase hm κ).map f)

end SatakeTheory.MainEquivalence

end
