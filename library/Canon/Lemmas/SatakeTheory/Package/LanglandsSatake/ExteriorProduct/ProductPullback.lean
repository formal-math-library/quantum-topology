import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Pullback

/-!
# The inverse image of an external product along a product with a factor

For `f : X ⟶ Y` the inverse image along `f × 1` of `M ⊠ B` is `f^* M ⊠ B`, naturally in `M`.

## Main results

* `LanglandsSatake.nonempty_tensorModules_transferPullback_iso`
* `LanglandsSatake.nonempty_externalProduct_transferPullback_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry HomologicalComplex ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Curry

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {A' : Type u₃}
  [Category.{v₃} A'] {C : Type u₄} [Category.{v₄} C] {C' : Type u₅} [Category.{v₅} C']

/-- A functor commuting with a product, and with both factors, commutes with the product in one
variable. -/
theorem nonempty_sectL_prod_comp_iso {p : A ⥤ C} {q : B ⥤ C} {τ : C × C ⥤ C} {g : C ⥤ C'}
    {F : A ⥤ A'} {p' : A' ⥤ C'} {q' : B ⥤ C'} {τ' : C' × C' ⥤ C'} {G : A ⥤ B ⥤ C}
    {G' : A' ⥤ B ⥤ C'} (hG : G = Functor.curry.obj (p.prod q ⋙ τ))
    (hG' : G' = Functor.curry.obj (p'.prod q' ⋙ τ')) (θ : τ ⋙ g ≅ g.prod g ⋙ τ')
    (α : p ⋙ g ≅ F ⋙ p') (β : q ⋙ g ≅ q') (b : B) :
    Nonempty (G.flip.obj b ⋙ g ≅ F ⋙ G'.flip.obj b) := by
  subst hG hG'
  refine ⟨NatIso.ofComponents (fun a => θ.app (p.obj a, q.obj b) ≪≫
    τ'.mapIso (Iso.prod (α.app a) (β.app b))) fun {a a'} h => ?_⟩
  have hθ := θ.hom.naturality (Prod.mkHom (p.map h) (q.map (𝟙 b)))
  simp only [Functor.comp_map] at hθ
  simp only [Functor.comp_map, Functor.flip_obj_map, Functor.curry_obj_map_app, Functor.prod_map,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, hθ, Category.assoc, Category.assoc, ← τ'.map_comp, ← τ'.map_comp]
  refine congrArg (fun e => θ.hom.app _ ≫ τ'.map e) (Prod.ext (α.hom.naturality h) ?_)
  simp

end Curry

variable {k : Type u} [Field k] {X Y Z T : Over (Spec (CommRingCat.of k))}

variable [CharZero k]

/-- **Inverse images commute with tensor products over the functions**, naturally in both. -/
theorem nonempty_tensorModules_transferPullback_iso [Smooth Y.hom] [Smooth Z.hom] (g : Z ⟶ Y) :
    Nonempty (tensorModules Y ⋙ (transferBimodule g).sheafTensorOnSheaves ≅
      (transferBimodule g).sheafTensorOnSheaves.prod (transferBimodule g).sheafTensorOnSheaves ⋙
        tensorModules Z) :=
  ⟨tensorModulesPullbackIso g⟩

variable [Smooth Y.hom] [Smooth T.hom] (B : SheafOfModules.{u} (differentialOperatorSheaf T))

/-- **The inverse image of `M ⊠ B` along `f × 1` is `f^* M ⊠ B`**, naturally in `M`. -/
theorem nonempty_externalProduct_transferPullback_iso [Smooth X.hom] [Smooth (Y ⨯ T).hom]
    [Smooth (X ⨯ T).hom] (f : X ⟶ Y) :
    Nonempty ((externalProduct Y T).flip.obj B ⋙
        (transferBimodule (prod.map f (𝟙 T))).sheafTensorOnSheaves ≅
      (transferBimodule f).sheafTensorOnSheaves ⋙ (externalProduct X T).flip.obj B) := by
  obtain ⟨θ⟩ := nonempty_tensorModules_transferPullback_iso (prod.map f (𝟙 T))
  exact nonempty_sectL_prod_comp_iso externalProduct_eq externalProduct_eq θ
    (transferPullbackCompIso (prod.map f (𝟙 T)) (prod.fst : Y ⨯ T ⟶ Y) ≪≫
      transferPullbackCongr (prod.map_fst f (𝟙 T)) ≪≫
        (transferPullbackCompIso (prod.fst : X ⨯ T ⟶ X) f).symm)
    (transferPullbackCompIso (prod.map f (𝟙 T)) (prod.snd : Y ⨯ T ⟶ T) ≪≫
      transferPullbackCongr ((prod.map_snd f (𝟙 T)).trans (Category.comp_id _))) B

end SatakePackage.LanglandsSatake

end
