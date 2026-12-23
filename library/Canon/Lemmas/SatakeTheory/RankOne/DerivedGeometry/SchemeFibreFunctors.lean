import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.DerivedGeometry.SchemeFibreSlice
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.SegalInverse
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.MonoidalPullback

/-!
# Derived functors and the symmetric monoidal categories over schemes

In a family over schemes and pointed finite sets the underlying infinity-category of the
simplices over a scheme `X` is `D(X)`.  Through this identification a symmetric monoidal pullback
gives a derived pullback and a tensor product gives a derived tensor product.

## Main results

* `AlgebraicGeometry.Scheme.exists_schemeUnderlyingIso`: the identification.
* `AlgebraicGeometry.Scheme.IsSymMonPullback.isDerivedPullback`: derived pullbacks.
* `AlgebraicGeometry.Scheme.isDerivedTensor_of_isTensorProduct`: derived tensor products.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  (q : E ⟶ operatorBase P)

/-- The slice over a scheme takes the `n` points to the scheme with `n` points. -/
theorem operatorSlice_app_pt (X : P.FullSubcategory) (n : ℕ) :
    (operatorSlice X).app _ (NFin.pt n) = operatorBase.pt X n :=
  ComposableArrows.ext₀ rfl

/-- The underlying infinity-category of the simplices over `X` is `D(X)`. -/
theorem exists_schemeUnderlyingIso (X : P.FullSubcategory) :
    ∃ j : (underlying (schemeFibreProj q X) : SSet.{u + 1}) ≅ (familyValue q X : SSet.{u + 1}),
      j.hom ≫ (familyValue q X).ι =
        (underlying (schemeFibreProj q X)).ι ≫ (schemeFibre q X).ι :=
  exists_fibre_iso_of_isPullback (isPullback_schemeFibreProj q X) (operatorSlice_app_pt X 1)

variable {q} {X Y : P.FullSubcategory}
  {j : (underlying (schemeFibreProj q X) : SSet.{u + 1}) ≅ (familyValue q X : SSet.{u + 1})}
  (hj : j.hom ≫ (familyValue q X).ι =
    (underlying (schemeFibreProj q X)).ι ≫ (schemeFibre q X).ι)

include hj

/-- A symmetric monoidal pullback restricts to a derived pullback. -/
theorem IsSymMonPullback.isDerivedPullback
    {j' : (underlying (schemeFibreProj q Y) : SSet.{u + 1}) ≅ (familyValue q Y : SSet.{u + 1})}
    (hj' : j'.hom ≫ (familyValue q Y).ι =
      (underlying (schemeFibreProj q Y)).ι ≫ (schemeFibre q Y).ι)
    {f : Y ⟶ X} {G : (schemeFibre q X : SSet.{u + 1}) ⟶ schemeFibre q Y}
    (hG : IsSymMonPullback q f G) :
    IsFamilyPullback q f (j.inv ≫ underlyingMap G hG.1 ≫ j'.hom) := by
  obtain ⟨h, h₀, h₁, hs, hp, hc⟩ := hG.2
  have hι : G ≫ (schemeFibre q Y).ι = ι₁ ≫ h := h₁.symm
  let g := j.inv ≫ (underlying (schemeFibreProj q X)).ι
  have hg : g ≫ (schemeFibre q X).ι = (familyValue q X).ι := by
    rw [Category.assoc, ← hj, Iso.inv_hom_id_assoc]
  refine ⟨g ▷ Δ[1] ≫ h, ⟨?_, fun v => ?_⟩, ?_, ?_⟩
  · refine operatorBase.hom_ext ?_ ?_
    · have e : SSet.yonedaEquiv.symm (operatorBase.edge f (𝟙 (FinPtd.of 1))).edge ≫
          operatorBase.toSchemes = SSet.yonedaEquiv.symm
            (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge := by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      simp only [Category.assoc, hs, whiskerRight_snd_assoc, e]
    · have e : SSet.yonedaEquiv.symm (operatorBase.edge f (𝟙 (FinPtd.of 1))).edge ≫
          operatorBase.toFinPointed = (SSet.const (NFin.pt 1) : Δ[1] ⟶ NFin.{u + 1}) := by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const_edge]
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      simp only [Category.assoc, hp, e, whiskerRight_fst_assoc, g]
      rw [fibre_ι_comp, comp_const, comp_const, comp_const]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀, hg]
  · simp only [ι₁_comp_assoc, Category.assoc, hj', underlyingMap_ι_assoc, hι, g]

/-- A tensor product of the simplices over `X` is a derived tensor product. -/
theorem isDerivedTensor_of_isTensorProduct (hq : IsCoCartesianFibration q)
    (hX : IsSymmetricMonoidal (schemeFibreProj q X))
    {T : (underlying (schemeFibreProj q X) : SSet.{u + 1}) ⊗
      (underlying (schemeFibreProj q X) : SSet.{u + 1}) ⟶
        (underlying (schemeFibreProj q X) : SSet.{u + 1})}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, schemeFibreProj q X, hX⟩ T) :
    IsFamilyTensor q X ((j.inv ⊗ₘ j.inv) ≫ T ≫ j.hom) := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (isPullback_schemeFibreProj q X)
    (operatorSlice_app_pt X 2)
  have key : ∀ {A : (fibre (schemeFibreProj q X) (NFin.pt 2) : SSet.{u + 1}) ⟶
      underlying (schemeFibreProj q X)} (f : Edge (NFin.pt.{u + 1} 2) (NFin.pt 1))
      (α : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1), f.edge = ComposableArrows.mk₁ α →
      IsAssociatedFunctor (schemeFibreProj q X) f A →
        IsAssociatedFunctor q (operatorBase.edge (𝟙 X) α) (e.inv ≫ A ≫ j.hom) := by
    intro A f α hα hA
    refine exists_isAssociatedFunctor_app_of_isPullback (isPullback_schemeFibreProj q X) hq f
      (operatorBase.edge (𝟙 X) α) ?_ e he j hj (operatorSlice_app_pt X 2)
      (operatorSlice_app_pt X 1) hA
    rw [hα]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨e.inv ≫ F ≫ j.hom, fun i => e.inv ≫ G i ≫ j.hom,
    key _ (FinPtd.fold 2) rfl hF, fun i => key _ (FinPtd.rho 2 i) rfl (hG i), ?_⟩
  have h := (hFG.comp_right j.hom).comp_left e.inv
  have e' : lift (e.inv ≫ G 0 ≫ j.hom) (e.inv ≫ G 1 ≫ j.hom) ≫ (j.inv ⊗ₘ j.inv) ≫ T ≫ j.hom =
      e.inv ≫ (lift (G 0) (G 1) ≫ T) ≫ j.hom := by
    have hc : ∀ i, (e.inv ≫ G i ≫ j.hom) ≫ j.inv = e.inv ≫ G i := fun i => by
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [lift_map_assoc, hc, hc, Category.assoc, comp_lift_assoc]
  exact e'.symm ▸ h

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

end
