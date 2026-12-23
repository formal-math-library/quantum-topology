/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.GenericProducts
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreDegrees
import Canon.Lemmas.SatakeTheory.PushforwardCup

/-!
# Gysin classes of a product with a variety

Let `s : E ⟶ T` be a closed immersion, `Γs` a fundamental family of it and `Γ` one of the closed
immersion `s × id : E × Y ⟶ T × Y`. Gysin classes along `Γ` of external products are external
products of Gysin classes along `Γs`, followed by a map, as the two families `Γ` and `Γs ⊠ 1` differ
by an endomorphism of the structure module, which is central.

## Main results

* `SatakeTheory.exists_gysin_product_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsSatake ClassicalLanglands.ProperComparison

namespace SatakeTheory

section Abstract

universe t w v v₀ v₁ v₁' v₂ u' u₀ u₁ u₁' u₂

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] [EnoughInjectives C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u'} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀] [EnoughInjectives D₀]
  (j : C₁₀ ⥤ C₁) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (j' : D₀ ⥤ D) [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  {X : C₁} {O₀ M : C₁₀} {Y Y' : C₂} (γ : ∀ c, Ext.{w} X (j.obj O₀) c)
  (ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y) [IsIso (ν.app O₀)]
  (μ : B₀.obj M ⋙ j' ⟶ B.obj (j.obj M)) (hμ : μ.app Y = ν.app M) [IsIso (μ.app Y')]
  {P : D₀} {A : D} (eP : P ⟶ (B₀.obj O₀).obj Y) [IsIso eP] (eA : A ⟶ (B.obj X).obj Y)
  (θ : 𝟭 D₀ ⟶ 𝟭 D₀)

include hμ in
/-- A Gysin class of a product is the product of a Gysin class followed by a map. -/
theorem exists_gysin_eq_gradedPost_productClasses (x : ∀ n, Ext.{w} O₀ M n)
    (y : ∀ n, Ext.{w} Y Y' n) : ∃ φ, gradedComp (gradedPost (gradedPre eA (gradedPost
        (gradedPost (gradedMap (B.flip.obj Y) γ) (inv (ν.app O₀))) (j'.map (inv eP))))
          (j'.map (θ.app P))) (gradedMap j' (gradedPre eP (productClasses k B₀ O₀ M Y Y' x y))) =
      gradedPost (gradedPre eA (productClasses k B X (j.obj M) Y Y'
        (gradedComp γ (gradedMap j x)) y)) φ := by
  refine ⟨inv (μ.app Y') ≫ j'.map (θ.app _), ?_⟩
  have hθ : ∀ z : ∀ n, Ext.{w} P ((B₀.obj M).obj Y') n,
      gradedPre (θ.app P) z = gradedPost z (θ.app _) := fun z => funext fun n =>
    (comp_app_eq_app_comp θ (z n)).symm
  have h₁ : ∀ w : ∀ n, Ext.{w} ((B.obj X).obj Y) (j'.obj ((B₀.obj M).obj Y')) n,
      gradedPost (gradedPre eA (gradedPost w (μ.app Y'))) (inv (μ.app Y') ≫ j'.map (θ.app _)) =
        gradedPost (gradedPre eA w) (j'.map (θ.app _)) := fun w => by
    rw [gradedPre_gradedPost, gradedPost_gradedPost, IsIso.hom_inv_id_assoc, gradedPre_gradedPost]
  rw [← gradedPost_productClasses_gradedComp j j' B B₀ γ ν μ hμ x y, h₁, gradedPost_gradedComp,
    ← gradedMap_gradedPre, hθ, gradedMap_gradedPost, gradedComp_gradedPost, gradedPre_gradedComp,
    gradedPost_gradedComp, ← gradedMap_gradedPre, gradedPre_gradedPre, IsIso.inv_hom_id,
    gradedPre_id]

variable (p : ObjectProperty C₁₀) (q : ObjectProperty C₂)
  (hexists : ∃ ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y, ∀ L, p L → IsIso (ν.app L) ∧
    ∃ μ : B₀.obj L ⋙ j' ⟶ B.obj (j.obj L), μ.app Y = ν.app L ∧ ∀ Z, q Z → IsIso (μ.app Z))
  (hO₀ : p O₀) (hM : p M) (hY' : q Y')
  (hγ : ∀ a : ∀ n, Ext.{w} X (j.obj O₀) n, ∃ x, gradedComp γ (gradedMap j x) = a)
  (hsurj : Function.Surjective (TensorProduct.lift (productClasses k B X (j.obj O₀) Y Y)))
  (Deg : (∀ n, Ext.{w} ((B.obj X).obj Y) (j'.obj P) n) → Prop)
  (hDeg : ∀ ε : (B.obj (j.obj O₀)).obj Y ⟶ j'.obj ((B₀.obj O₀).obj Y),
    (∀ g : O₀ ⟶ O₀, (B.map (j.map g)).app Y ≫ ε = ε ≫ j'.map ((B₀.map g).app Y)) →
    (∀ g : Y ⟶ Y, (B.obj (j.obj O₀)).map g ≫ ε = ε ≫ j'.map ((B₀.obj O₀).map g)) →
      Deg (gradedPost (gradedPost (gradedMap (B.flip.obj Y) γ) ε) (j'.map (inv eP))))
  (Γ : ∀ n, Ext.{w} A (j'.obj P) n)
  (hΓ : ∀ Γ₁, Deg Γ₁ → (∀ x, ∃ w : ∀ n, Ext.{w} P P n, gradedComp Γ₁ (gradedMap j' w) = x) →
    ∃ θ : 𝟭 D₀ ⟶ 𝟭 D₀, Γ = gradedPost (gradedPre eA Γ₁) (j'.map (θ.app P)))

include hexists hO₀ hM hY' hγ hsurj hDeg hΓ in
omit [IsIso (ν.app O₀)] [IsIso (μ.app Y')] in
/-- When a family `Γ` agrees, after a central map, with every family of the product of the kind
`Deg` which is onto, its Gysin classes of products are products of Gysin classes, followed by a
map. -/
theorem exists_gysin_eq_gradedPost_productClasses_of_degree (x : ∀ n, Ext.{w} O₀ M n)
    (y : ∀ n, Ext.{w} Y Y' n) :
    ∃ φ, gradedComp Γ (gradedMap j' (gradedPre eP (productClasses k B₀ O₀ M Y Y' x y))) =
      gradedPost (gradedPre eA (productClasses k B X (j.obj M) Y Y'
        (gradedComp γ (gradedMap j x)) y)) φ := by
  obtain ⟨ν, hν⟩ := hexists
  obtain ⟨_, μ₀, hμ₀, -⟩ := hν O₀ hO₀
  obtain ⟨-, μ, hμ, hμY⟩ := hν M hM
  have := hμY Y' hY'
  have hd := hDeg (inv (ν.app O₀))
    (fun g => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (ν.naturality g).symm)
    (fun g => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← hμ₀]
      exact (μ₀.naturality g).symm)
  obtain ⟨θ, rfl⟩ := hΓ _ hd (exists_gradedComp_gradedPost_map_eq j' (inv eP)
    (exists_gradedComp_external_eq j j' B B₀ γ ν μ₀ hμ₀ hγ hsurj))
  exact exists_gysin_eq_gradedPost_productClasses j j' B B₀ γ ν μ hμ eP eA θ x y

end Abstract

attribute [local instance] SheafOfModules.hasExt smooth_prodVariety quasiCompact_prodVariety

variable {k : Type u} [Field k]

/-- A family of degree `e` after a map has degree `e`. -/
theorem gradedPre_mem_degreeClasses {X : Over (Spec (CommRingCat.of k))}
    {A A' L : SheafOfModules.{u} (differentialOperatorSheaf X)} [Smooth X.hom] {e : ℤ}
    {x : ∀ n, Ext.{u} A L n} (hx : x ∈ degreeClasses e A L) (w : A' ⟶ A) :
    gradedPre w x ∈ degreeClasses e A' L := by
  rw [mem_degreeClasses_iff, degreeProjection_gradedPre, mem_degreeClasses_iff.1 hx]

variable [CharZero k] [IsAlgClosed k] {E T₁ Y : SmoothVariety k}
  (s : E ⟶ T₁) [IsClosedImmersion (toSchemeHom s)]
  [Smooth E.obj.hom] [Smooth T₁.obj.hom] [Smooth Y.obj.hom]
  [Smooth (E.obj ⨯ Y.obj).hom] [Smooth (T₁.obj ⨯ Y.obj).hom]
  [PreservesFiniteLimits (pushforwardDModule s.hom)]
  [PreservesFiniteColimits (pushforwardDModule s.hom)]
  [PreservesFiniteLimits (pushforwardDModule (prod.map s.hom (𝟙 Y.obj)))]
  [PreservesFiniteColimits (pushforwardDModule (prod.map s.hom (𝟙 Y.obj)))]
  {Γs : ∀ c, Ext.{u} (structureModule T₁.obj)
    ((pushforwardDModule s.hom).obj (structureModule E.obj)) c}
  (hs : HasFibreDegrees s.hom Γs)
  (hΓs : ∀ a : ∀ c, Ext.{u} (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)) c,
    ∃ x, gradedComp Γs (gradedMap (pushforwardDModule s.hom) x) = a)
  {Γ : ∀ c, Ext.{u} (structureModule (T₁.obj ⨯ Y.obj))
    ((pushforwardDModule (prod.map s.hom (𝟙 Y.obj))).obj (structureModule (E.obj ⨯ Y.obj))) c}
  (hΓ : HasFibreDegrees (prod.map s.hom (𝟙 Y.obj)) Γ)
  (eP : structureModule (E.obj ⨯ Y.obj) ⟶
    ((externalProduct E.obj Y.obj).obj (structureModule E.obj)).obj (structureModule Y.obj))
  [IsIso eP]
  (eA : structureModule (T₁.obj ⨯ Y.obj) ⟶
    ((externalProduct T₁.obj Y.obj).obj (structureModule T₁.obj)).obj (structureModule Y.obj))
  [IsIso eA]

set_option maxHeartbeats 1600000 in
-- the instances on the classes of the products are compared by unfolding
include hs hΓs hΓ in
/-- **Gysin classes of external products** are external products of Gysin classes, followed by a
map. -/
theorem exists_gysin_product_eq
    {M : SheafOfModules.{u} (differentialOperatorSheaf E.obj)}
    {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (hM : IsHolonomicDModule M) (hB : IsHolonomicDModule B)
    (x : ∀ n, Ext.{u} (structureModule E.obj) M n) (y : ∀ n, Ext.{u} (structureModule Y.obj) B n) :
    ∃ φ, gradedComp Γ (gradedMap (pushforwardDModule (prod.map s.hom (𝟙 Y.obj))) (gradedPre eP
        (productClasses k (externalProduct E.obj Y.obj) (structureModule E.obj) M
          (structureModule Y.obj) B x y))) =
      gradedPost (gradedPre eA (productClasses k (externalProduct T₁.obj Y.obj)
        (structureModule T₁.obj) ((pushforwardDModule s.hom).obj M) (structureModule Y.obj) B
          (gradedComp Γs (gradedMap (pushforwardDModule s.hom) x)) y)) φ := by
  have := E.property.2.2
  have := Y.property.2.2
  have : CompactSpace E.obj.left := compactSpace_of_quasiCompact E.obj
  have : CompactSpace Y.obj.left := compactSpace_of_quasiCompact Y.obj
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf E.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (E.obj ⨯ Y.obj))
  have : QuasiCompact (E.obj ⨯ Y.obj).hom := quasiCompact_prodVariety E Y
  have : CompactSpace (E.obj ⨯ Y.obj).left :=
    (quasiCompact_iff_compactSpace (E.obj ⨯ Y.obj).hom).1 inferInstance
  have hsO : IsHolonomicDModule ((pushforwardDModule s.hom).obj (structureModule E.obj)) :=
    letI : ∀ X : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      fun _ => HasDerivedCategory.standard _
    isHolonomicDModule_pushforward s isHolonomicDModule_structureModule
  refine exists_gysin_eq_gradedPost_productClasses_of_degree (pushforwardDModule s.hom)
    (pushforwardDModule (prod.map s.hom (𝟙 Y.obj))) (externalProduct T₁.obj Y.obj)
    (externalProduct E.obj Y.obj) Γs eP eA IsHolonomicDModule IsHolonomicDModule
    (exists_externalProduct_pushforward_natTrans (Y := Y) s) isHolonomicDModule_structureModule hM
    hB hΓs (bijective_lift_productClasses (X := T₁) (Y := Y)
      (A := (pushforwardDModule s.hom).obj (structureModule E.obj)) (B := structureModule Y.obj)
      hsO.1.1 isHolonomicDModule_structureModule.1.1).2
    (fun Γ => ∀ D : ℕ, gradedPost Γ ((pushforwardDModule (prod.map s.hom (𝟙 Y.obj))).map
      ((clopenProjection (differentialOperatorSheaf (E.obj ⨯ Y.obj))
        (isClosed_dimensionLocus' _ D)).app (structureModule (E.obj ⨯ Y.obj)))) ∈
          degreeClasses (-(D : ℤ)) _ _)
    (fun ε h₁ h₂ D => gradedPost_map_dimensionLocus_mem_degreeClasses
      (pushforwardDModule (prod.map s.hom (𝟙 Y.obj))) (inv eP)
      (gradedPost_external_dimensionLocus_mem_degreeClasses (pushforwardDModule s.hom)
        (pushforwardDModule (prod.map s.hom (𝟙 Y.obj))) (externalProduct T₁.obj Y.obj)
        externalProduct_map_clopenProjection_app externalProduct_obj_map_clopenProjection
        (externalProduct E.obj Y.obj) externalProduct_map_clopenProjection_app
        externalProduct_obj_map_clopenProjection (structureModule Y.obj) ε h₁ h₂
        (γ := Γs) (fun m => by rw [clopenProjection_app_structureModule]; exact hs m) D)) Γ
    (fun Γ₁ h₁ h₂ => ?_) x y
  have hd : HasFibreDegrees (prod.map s.hom (𝟙 Y.obj)) (gradedPre eA Γ₁) := fun D => by
    have h := h₁ D
    rw [clopenProjection_app_structureModule] at h
    rw [gradedPre_gradedPost]
    exact gradedPre_mem_degreeClasses h eA
  obtain ⟨a, ha⟩ := exists_eq_gradedPost hd hΓ fun z => by
    obtain ⟨w, hw⟩ := h₂ (gradedPre (inv eA) z)
    exact ⟨w, by rw [gradedPre_gradedComp, hw, gradedPre_gradedPre, IsIso.hom_inv_id, gradedPre_id]⟩
  obtain ⟨θ, rfl⟩ := exists_natTrans_app_structureModule a
  exact ⟨θ, ha⟩

end SatakeTheory

end
