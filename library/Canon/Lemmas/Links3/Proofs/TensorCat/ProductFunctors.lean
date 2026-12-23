import Canon.Bridge.Proofs.TensorCat.TC.BimoduleProduct

/-!
# Deligne products of bimodule functors

For bimodule categories that are Deligne products, the proofs present a bimodule functor as the
product of two others by `Canon.BimoduleFunctor.ExternalProduct`.  These data are the isomorphisms
through which the official notion `TensorCat.SubThreeCat.IsProductTransformation` compares a functor
with a product, and the products of transformations are the same.

## Main results

* `Published3.Links.ProductFunctors.externalProductEquiv`: the data correspond one to one.
* `Published3.Links.ProductFunctors.isExternalTransformation_iff`: the products of transformations.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat TensorCat.SubThreeCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace Published3.Links.ProductFunctors

universe w

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B} {P P' : FinBimodCat k A B}
  {E : FinBimodCat.ExternalProduct M N TA TB P} {E' : FinBimodCat.ExternalProduct M' N' TA TB P'}
  {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : P ⟶ P'}

/-- The comparison isomorphisms of a product of bimodule functors. -/
def comparison
    (h : Canon.BimoduleFunctor.ExternalProduct E.toOther E'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H)) : ProductComparison E E' F G H :=
  fun m n ↦ h.iso.app (m, n)

/-- The comparison isomorphisms of a product of bimodule functors present it as a product. -/
theorem isProductVia
    (h : Canon.BimoduleFunctor.ExternalProduct E.toOther E'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H)) : IsProductVia E E' F G H (comparison h) := by
  refine ⟨fun {m m' n n'} f g ↦ h.iso.hom.naturality (Prod.mkHom f g), fun a₁ a₂ m n ↦ ?_,
    fun m n b₁ b₂ ↦ ?_⟩
  · have hl : μₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
        H.toFunctor.map (E.leftIso a₁ a₂ m n).inv ≫ (comparison h (a₁ ⊙ₗ m) (a₂ ⊙ₗ n)).hom =
      TA.functor.obj (a₁, a₂) ⊴ₗ (comparison h m n).hom ≫
        (E'.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)).inv ≫
          (E'.functor.map (μₗ F.toFunctor a₁ m)).app (a₂ ⊙ₗ G.toFunctor.obj n) ≫
            (E'.functor.obj (F.toFunctor.obj (a₁ ⊙ₗ m))).map (μₗ G.toFunctor a₂ n) :=
      h.leftAction (a₁, a₂) (m, n)
    rw [← cancel_epi (μₗ H.toFunctor (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n) ≫
      H.toFunctor.map (E.leftIso a₁ a₂ m n).inv), Category.assoc, Category.assoc, reassoc_of% hl,
      ← Functor.map_comp_assoc]
    simp only [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  · have hr : μᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
        H.toFunctor.map (E.rightIso m n b₁ b₂).inv ≫ (comparison h (m ⊙ᵣ b₁) (n ⊙ᵣ b₂)).hom =
      (comparison h m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂) ≫
        (E'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂).inv ≫
          (E'.functor.map (μᵣ F.toFunctor m b₁)).app (G.toFunctor.obj n ⊙ᵣ b₂) ≫
            (E'.functor.obj (F.toFunctor.obj (m ⊙ᵣ b₁))).map (μᵣ G.toFunctor n b₂) :=
      h.rightAction (m, n) (b₁, b₂)
    rw [← cancel_epi (μᵣ H.toFunctor ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂)) ≫
      H.toFunctor.map (E.rightIso m n b₁ b₂).inv), Category.assoc, Category.assoc, reassoc_of% hr,
      ← Functor.map_comp_assoc]
    simp only [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ]
    simp

/-- **Products of bimodule functors agree**: the data of the proofs are the isomorphisms through
which the official notion presents a bimodule functor as a product. -/
def externalProductEquiv :
    Canon.BimoduleFunctor.ExternalProduct E.toOther E'.toOther (toOtherFunctor F)
        (toOtherFunctor G) (toOtherFunctor H) ≃
      {e : ProductComparison E E' F G H // IsProductTransformation E E' e e (𝟙 F) (𝟙 G) (𝟙 H)} where
  toFun h := ⟨comparison h, isProductVia h, isProductVia h, fun m n ↦ by
    change 𝟙 _ ≫ _ = _ ≫ (E'.functor.map (𝟙 _)).app _ ≫ (E'.functor.obj _).map (𝟙 _)
    simp⟩
  invFun e := e.2.1.toOther
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Products of bimodule transformations agree**, for given presentations of the functors as
products. -/
theorem isExternalTransformation_iff
    (h : Canon.BimoduleFunctor.ExternalProduct E.toOther E'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H))
    (h₁ : Canon.BimoduleFunctor.ExternalProduct E.toOther E'.toOther (toOtherFunctor F₁)
      (toOtherFunctor G₁) (toOtherFunctor H₁)) (α : F ⟶ F₁) (β : G ⟶ G₁) (γ : H ⟶ H₁) :
    h.IsExternalTransformation h₁ (toOtherTransformation α) (toOtherTransformation β)
        (toOtherTransformation γ) ↔
      IsProductTransformation E E' (comparison h) (comparison h₁) α β γ :=
  ⟨fun e ↦ ⟨isProductVia h, isProductVia h₁, fun m n ↦ e (m, n)⟩, fun e m ↦ e.2.2 m.1 m.2⟩

end Published3.Links.ProductFunctors
