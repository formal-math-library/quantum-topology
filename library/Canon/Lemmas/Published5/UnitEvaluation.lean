/-
Evaluation of module functors at the unit object commutes with the two outer actions.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.Published5.FreeModuleFunctor
import Canon.Lemmas.Published5.ModuleFunctorPointwise
import Canon.Published5.CocontinuousModuleFunctor.Bimodule

/-!
# Evaluation at the unit object as a bimodule functor

Let `C` be a tensor category in the presentable setting and `N` a `C`–`E`-bimodule category. On the
category `Fun_C(C, N)` of module functors the tensor category `C` acts from the left by
`(c ⊙ₗ F) c' = F (c' ⊗ c)` and `E` acts from the right by `(F ⊙ᵣ e) c' = F c' ⊙ᵣ e`.

* `Published5.CocontinuousModuleFunctor.evalUnitBimoduleFunctor N`: the functor `F ↦ F 𝟙` from
  `Fun_C(C, N)` to `N` as a functor of `C`–`E`-bimodule categories, with the isomorphisms
  `F (𝟙 ⊗ c) ≅ F (c ⊗ 𝟙) ≅ c ⊙ₗ F 𝟙` on the left and identities on the right.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {C E : TensCat k}

namespace CocontinuousModuleFunctor

variable {N : BimodCatB C E}

/-- The isomorphisms `F (𝟙 ⊗ c) ≅ F (c ⊗ 𝟙) ≅ c ⊙ₗ F 𝟙` for a module functor `F` on a tensor
category. -/
def evalUnitLineator (c : C.carrier) (F : CocontinuousModuleFunctor (BimodCatB.regular C) N) :
    F.functor.obj (𝟙_ C.carrier ⊗ c) ≅ c ⊙ₗ F.functor.obj (𝟙_ C.carrier) :=
  F.functor.mapIso (λ_ c ≪≫ (ρ_ c).symm) ≪≫
    (Functor.LeftLinear.μₗIso F.functor c (𝟙_ C.carrier)).symm

/-- The isomorphism `F (𝟙 ⊗ c) ≅ c ⊙ₗ F 𝟙` as a composite of morphisms. -/
@[simp]
theorem evalUnitLineator_hom (c : C.carrier)
    (F : CocontinuousModuleFunctor (BimodCatB.regular C) N) :
    (evalUnitLineator c F).hom =
      F.functor.map ((λ_ c).hom ≫ (ρ_ c).inv) ≫ δₗ F.functor c (𝟙_ C.carrier) :=
  rfl

variable (N) in
/-- The functor `F ↦ F 𝟙` from `Fun_C(C, N)` to `N` as a functor of `C`–`E`-bimodule categories. -/
noncomputable def evalUnitBimoduleFunctor :
    TensorCat.BimoduleFunctor k C.carrier E.carrier
      (CocontinuousModuleFunctor (BimodCatB.regular C) N) N.carrier where
  toFunctor := evalUnit N
  leftLinear := TensorCat.leftLinearOfLineator _ (fun c F => evalUnitLineator c F)
    (fun {c c'} f F => by
      change (natTrans (f ⊵ₗ F)).app (𝟙_ C.carrier) ≫ (evalUnitLineator c' F).hom =
        (evalUnitLineator c F).hom ≫ f ⊵ₗ F.functor.obj (𝟙_ C.carrier)
      have h := δₗ_naturality_left F.functor f (𝟙_ C.carrier)
      rw [natTrans_actionHomLeft_app, evalUnitLineator_hom, evalUnitLineator_hom, Category.assoc,
        ← h]
      change F.functor.map (𝟙_ C.carrier ◁ f) ≫ F.functor.map ((λ_ c').hom ≫ (ρ_ c').inv) ≫ _ =
        F.functor.map ((λ_ c).hom ≫ (ρ_ c).inv) ≫ F.functor.map (f ▷ 𝟙_ C.carrier) ≫ _
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      simp)
    (fun c {F F'} η => by
      change (natTrans (c ⊴ₗ η)).app (𝟙_ C.carrier) ≫ (evalUnitLineator c F').hom =
        (evalUnitLineator c F).hom ≫ c ⊴ₗ (natTrans η).app (𝟙_ C.carrier)
      have h := isLeftModuleTransformation η c (𝟙_ C.carrier)
      rw [natTrans_actionHomRight_app, evalUnitLineator_hom, evalUnitLineator_hom, Category.assoc,
        h]
      exact ((natTrans η).naturality_assoc _ _).symm)
    (fun c c' F => by
      change (evalUnitLineator (c ⊗ c') F).hom ≫ (αₗ c c' (F.functor.obj (𝟙_ C.carrier))).hom =
        (natTrans (αₗ c c' F).hom).app (𝟙_ C.carrier) ≫ (evalUnitLineator c (c' ⊙ₗ F)).hom ≫
          c ⊴ₗ (evalUnitLineator c' F).hom
      have h₁ := δₗ_associativity F.functor c c' (𝟙_ C.carrier)
      have h₂ := δₗ_naturality_right F.functor c ((λ_ c').hom ≫ (ρ_ c').inv)
      rw [natTrans_actionAssocIso_hom_app, evalUnitLineator_hom, evalUnitLineator_hom,
        evalUnitLineator_hom, Category.assoc, h₁, MonoidalLeftAction.actionHomRight_comp]
      change F.functor.map ((λ_ (c ⊗ c')).hom ≫ (ρ_ (c ⊗ c')).inv) ≫
          F.functor.map (α_ c c' (𝟙_ C.carrier)).hom ≫ δₗ F.functor c (c' ⊗ 𝟙_ C.carrier) ≫
            c ⊴ₗ δₗ F.functor c' (𝟙_ C.carrier) =
        F.functor.map (α_ (𝟙_ C.carrier) c c').inv ≫
          (F.functor.map (((λ_ c).hom ≫ (ρ_ c).inv) ▷ c') ≫
            F.functor.map (α_ c (𝟙_ C.carrier) c').hom ≫ δₗ F.functor c (𝟙_ C.carrier ⊗ c')) ≫
              c ⊴ₗ F.functor.map ((λ_ c').hom ≫ (ρ_ c').inv) ≫ c ⊴ₗ δₗ F.functor c' (𝟙_ C.carrier)
      rw [Category.assoc, Category.assoc, ← reassoc_of% h₂, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      refine congrArg (F.functor.map · ≫ _) ?_
      change ((λ_ (c ⊗ c')).hom ≫ (ρ_ (c ⊗ c')).inv) ≫ (α_ c c' (𝟙_ C.carrier)).hom =
        (((α_ (𝟙_ C.carrier) c c').inv ≫ ((λ_ c).hom ≫ (ρ_ c).inv) ▷ c') ≫
          (α_ c (𝟙_ C.carrier) c').hom) ≫ c ◁ ((λ_ c').hom ≫ (ρ_ c').inv)
      simp)
    (fun F => by
      change (evalUnitLineator (𝟙_ C.carrier) F).hom ≫ (λₗ (F.functor.obj (𝟙_ C.carrier))).hom =
        (natTrans (λₗ[C.carrier] F).hom).app (𝟙_ C.carrier)
      have h := δₗ_unitality_hom (C := C.carrier) F.functor (𝟙_ C.carrier)
      rw [natTrans_actionUnitIso_hom_app, evalUnitLineator_hom, Category.assoc, h,
        ← Functor.map_comp]
      refine congrArg F.functor.map ?_
      change ((λ_ (𝟙_ C.carrier)).hom ≫ (ρ_ (𝟙_ C.carrier)).inv) ≫ (λ_ (𝟙_ C.carrier)).hom =
        (ρ_ (𝟙_ C.carrier)).hom
      simp [unitors_equal])
  rightLinear := TensorCat.rightLinearOfLineator _
    (fun F e => Iso.refl (F.functor.obj (𝟙_ C.carrier) ⊙ᵣ e))
    (fun F {e e'} f => by
      change (natTrans (F ⊴ᵣ f)).app (𝟙_ C.carrier) ≫ 𝟙 _ =
        𝟙 _ ≫ F.functor.obj (𝟙_ C.carrier) ⊴ᵣ f
      simp)
    (fun {F F'} η e => by
      change (natTrans (η ⊵ᵣ e)).app (𝟙_ C.carrier) ≫ 𝟙 _ =
        𝟙 _ ≫ (natTrans η).app (𝟙_ C.carrier) ⊵ᵣ e
      simp)
    (fun F e e' => by
      change 𝟙 _ ≫ (αᵣ (F.functor.obj (𝟙_ C.carrier)) e e').hom =
        (natTrans (αᵣ F e e').hom).app (𝟙_ C.carrier) ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ e'
      rw [natTrans_rightActionAssocIso_hom_app]
      simp)
    (fun F => by
      change 𝟙 _ ≫ (ρᵣ (F.functor.obj (𝟙_ C.carrier))).hom =
        (natTrans (ρᵣ[E.carrier] F).hom).app (𝟙_ C.carrier)
      rw [natTrans_rightActionUnitIso_hom_app, Category.id_comp])
  isRightExactLinear :=
    (isCocontinuousLinear_evaluation (BimodCatB.regular C) N (𝟙_ C.carrier)).isRightExactLinear
  middle c F e := by
    change (natTrans (TensorCat.BimoduleCategory.middleAssocIso c F e).hom).app (𝟙_ C.carrier) ≫
        (evalUnitLineator c (F ⊙ᵣ e)).hom ≫ c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ (evalUnitLineator c F).hom ⊵ᵣ e ≫
        (TensorCat.BimoduleCategory.middleAssocIso c (F.functor.obj (𝟙_ C.carrier)) e).hom
    rw [natTrans_middleAssocIso_hom_app, evalUnitLineator_hom, MonoidalLeftAction.actionHomRight_id]
    change 𝟙 (F.functor.obj (𝟙_ C.carrier ⊗ c) ⊙ᵣ e) ≫
        (F.functor.map ((λ_ c).hom ≫ (ρ_ c).inv) ⊵ᵣ e ≫ δₗ F.functor c (𝟙_ C.carrier) ⊵ᵣ e ≫
          (TensorCat.BimoduleCategory.middleAssocIso c (F.functor.obj (𝟙_ C.carrier)) e).hom) ≫
            𝟙 _ =
      𝟙 _ ≫ (F.functor.map ((λ_ c).hom ≫ (ρ_ c).inv) ≫ δₗ F.functor c (𝟙_ C.carrier)) ⊵ᵣ e ≫
        (TensorCat.BimoduleCategory.middleAssocIso c (F.functor.obj (𝟙_ C.carrier)) e).hom
    simp only [Category.id_comp, Category.comp_id, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]

end CocontinuousModuleFunctor

end Published5
