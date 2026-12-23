import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Sheaves on an open part of a site

A property `P` of the objects of a site that passes along every morphism `X ⟶ Y` from `Y` to `X`
belongs to an open part of the site. The restriction of sheaves of modules to this part has both
adjoints, the extension by zero and the direct image.

## Main results

* `WebsterWilliamson.mono_counit_app`: the extension by zero of the restriction of a sheaf is a
  subsheaf.
* `WebsterWilliamson.isIso_counit`: the restriction of the direct image of a sheaf is the sheaf.
-/

universe v

open CategoryTheory Limits Opposite

namespace WebsterWilliamson

variable {C : Type*} [Category* C] {P : ObjectProperty C} (hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X)
  {R : Type v} [Ring R]

include hP

/-- A map of presheaves of modules on an open part extends to an injective presheaf. -/
theorem exists_whiskerLeft_eq {F G : Cᵒᵖ ⥤ ModuleCat.{v} R} (hG : Injective G)
    (φ : P.ι.op ⋙ F ⟶ P.ι.op ⋙ G) : ∃ ψ : F ⟶ G, Functor.whiskerLeft P.ι.op ψ = φ := by
  classical
  -- the presheaf of the sections over the open part
  let N (X : Cᵒᵖ) : Submodule R (F.obj X) := ⨆ _ : P X.unop, ⊤
  have hN {X : Cᵒᵖ} (h : P X.unop) (x : F.obj X) : x ∈ N X := by
    simp [N, h]
  have hN' {X : Cᵒᵖ} (h : ¬ P X.unop) {x : F.obj X} (hx : x ∈ N X) : x = 0 := by
    simpa [N, h] using hx
  have hNf {X Y : Cᵒᵖ} (f : X ⟶ Y) : N X ≤ (N Y).comap (F.map f).hom := fun x hx ↦ by
    by_cases h : P X.unop
    · exact hN (hP f.unop h) _
    · rw [hN' h hx]
      exact zero_mem _
  let F' : Cᵒᵖ ⥤ ModuleCat.{v} R :=
    { obj X := .of R (N X)
      map f := ModuleCat.ofHom ((F.map f).hom.restrict (hNf f)) }
  let i : F' ⟶ F := { app X := ModuleCat.ofHom (N X).subtype }
  let g : F' ⟶ G :=
    { app X := if h : P X.unop then i.app X ≫ φ.app (op ⟨X.unop, h⟩) else 0
      naturality X Y f := by
        by_cases h : P X.unop
        · have h' := hP f.unop h
          rw [dif_pos h, dif_pos h']
          have e := φ.naturality (X := op ⟨X.unop, h⟩) (Y := op ⟨Y.unop, h'⟩)
            (ObjectProperty.homMk f.unop).op
          ext x
          exact ConcreteCategory.congr_hom e x.1
        · rw [dif_neg h, zero_comp]
          ext x
          have hx : x = 0 := Subtype.ext (hN' h x.2)
          rw [hx, map_zero, map_zero] }
  have : Mono i := by
    have (X : Cᵒᵖ) : Mono (i.app X) := (ModuleCat.mono_iff_injective _).2 (N X).injective_subtype
    exact NatTrans.mono_of_mono_app i
  refine ⟨Injective.factorThru g i, ?_⟩
  ext X x
  have h := congr_arg (fun t ↦ t.app (op X.unop.1)) (Injective.comp_factorThru g i)
  have h' : g.app (op X.unop.1) = i.app _ ≫ φ.app X := dif_pos X.unop.2
  exact ConcreteCategory.congr_hom (h.trans h') ⟨x, hN X.unop.2 x⟩

variable {J : GrothendieckTopology C} {K : GrothendieckTopology P.FullSubcategory}
  [P.ι.IsContinuous K J] [HasSheafify J (ModuleCat.{v} R)]
  [EnoughInjectives (Sheaf J (ModuleCat.{v} R))]
  [(P.ι.sheafPushforwardContinuous (ModuleCat.{v} R) K J).IsRightAdjoint]

/-- The extension by zero of the restriction of a sheaf to an open part is a subsheaf. -/
theorem mono_counit_app (F : Sheaf J (ModuleCat.{v} R)) :
    Mono ((P.ι.sheafAdjunctionContinuous (ModuleCat.{v} R) K J).counit.app F) := by
  let adj := P.ι.sheafAdjunctionContinuous (ModuleCat.{v} R) K J
  let S := (P.ι.sheafPullback (ModuleCat.{v} R) K J).obj
    ((P.ι.sheafPushforwardContinuous (ModuleCat.{v} R) K J).obj F)
  let φ := adj.homEquiv _ _ (Injective.ι S)
  obtain ⟨ψ, hψ⟩ := exists_whiskerLeft_eq hP
    (Injective.injective_of_adjoint (sheafificationAdjunction J (ModuleCat.{v} R))
      (Injective.under S)) φ.hom
  let ψ' : F ⟶ Injective.under S := ⟨ψ⟩
  have h : (P.ι.sheafPushforwardContinuous (ModuleCat.{v} R) K J).map ψ' = φ :=
    ObjectProperty.hom_ext _ hψ
  have h' : adj.counit.app F ≫ ψ' = Injective.ι S := by
    rw [← (adj.homEquiv _ _).symm_apply_apply (Injective.ι S), Adjunction.homEquiv_counit]
    exact (adj.counit.naturality ψ').symm.trans (congr_arg
      (fun t ↦ (P.ι.sheafPullback (ModuleCat.{v} R) K J).map t ≫ adj.counit.app _) h)
  have := Injective.ι_mono S
  exact mono_of_mono_fac h'

variable [P.ι.IsCocontinuous K J]
  [∀ F : P.FullSubcategoryᵒᵖ ⥤ ModuleCat.{v} R, P.ι.op.HasPointwiseRightKanExtension F]

omit hP [HasSheafify J (ModuleCat.{v} R)] [EnoughInjectives (Sheaf J (ModuleCat.{v} R))]
  [(P.ι.sheafPushforwardContinuous (ModuleCat.{v} R) K J).IsRightAdjoint] in
/-- The restriction to an open part of the direct image of a sheaf is the sheaf. -/
instance isIso_counit : IsIso (P.ι.sheafAdjunctionCocontinuous (ModuleCat.{v} R) K J).counit := by
  have h (F : P.FullSubcategoryᵒᵖ ⥤ ModuleCat.{v} R) :
      IsIso ((P.ι.op.ranAdjunction (ModuleCat.{v} R)).counit.app F) := inferInstance
  have (F : Sheaf K (ModuleCat.{v} R)) :
      IsIso ((P.ι.sheafAdjunctionCocontinuous (ModuleCat.{v} R) K J).counit.app F) := by
    refine (isIso_iff_of_reflects_iso _ (sheafToPresheaf K (ModuleCat.{v} R))).1 ?_
    have := h F.obj
    rwa [← P.ι.sheafAdjunctionCocontinuous_counit_app_hom (ModuleCat.{v} R) K J F] at this
  exact NatIso.isIso_of_isIso_app _

end WebsterWilliamson
