import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairMiddleTarget

/-!
# Actions of composites that translate pairs componentwise

For centred bimodules `M` and `N` and a balanced functor out of them over the middle braided
category, an action of a composite of the sources, or of the targets, on the target category that
translates the values on balanced pairs componentwise, compatibly with the middle isomorphism.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction
  fstLeftAction sndLeftAction fstRightAction sndRightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  (γ : CentralAlgebraComposition C₁ C₂ X) (γ' : CentralAlgebraComposition D₁ D₂ Y)
  (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  (B : BalancedFunctor k A₂.carrier M.carrier N.carrier P)

namespace CenteredBimodule

section Sources

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [MonoidalLeftAction X.carrier P]

/-- A cocontinuous action of a composite of the sources extending the componentwise translations of
balanced pairs. -/
structure SourceTranslations where
  cocontinuous (x : X.carrier) : IsCocontinuousLinear k (MonoidalLeftAction.actionLeft P x)
  cocontinuous' (z : P) : IsCocontinuousLinear k (MonoidalLeftAction.actionRight X.carrier z)
  /-- The comparison on the value at a pair. -/
  iso (p : C₁.carrier × C₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    γ.proj.obj p ⊙ₗ (BalancedPair.extend B).obj y ≅
      (BalancedPair.extend B).obj (BalancedPair.ComponentwiseData.act p y)
  iso_naturality (p : C₁.carrier × C₂.carrier)
      {y z : BalancedPair k A₂.carrier M.carrier N.carrier} (f : y ⟶ z) :
    γ.proj.obj p ⊴ₗ (BalancedPair.extend B).map f ≫ (iso p z).hom =
      (iso p y).hom ≫ (BalancedPair.extend B).map ((sourcePairData M N).map p f)
  iso_naturality_left {p q : C₁.carrier × C₂.carrier} (φ : p ⟶ q)
      (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    γ.proj.map φ ⊵ₗ (BalancedPair.extend B).obj y ≫ (iso q y).hom =
      (iso p y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.pair (φ.1 ⊵ₗ y.fst) (φ.2 ⊵ₗ y.snd) :
          BalancedPair.ComponentwiseData.act p y ⟶ BalancedPair.ComponentwiseData.act q y)
  iso_tensor (p q : C₁.carrier × C₂.carrier)
      (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    δ γ.proj p q ⊵ₗ (BalancedPair.extend B).obj y ≫
        (αₗ (γ.proj.obj p) (γ.proj.obj q) _).hom ≫ γ.proj.obj p ⊴ₗ (iso q y).hom ≫
          (iso p (BalancedPair.ComponentwiseData.act q y)).hom =
      (iso (p ⊗ q) y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.pair (αₗ p q y.fst).hom (αₗ p q y.snd).hom :
          BalancedPair.ComponentwiseData.act (p ⊗ q) y ⟶
            BalancedPair.ComponentwiseData.act p (BalancedPair.ComponentwiseData.act q y))
  iso_unit (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    η γ.proj ⊵ₗ (BalancedPair.extend B).obj y ≫
        (MonoidalLeftAction.actionUnitIso (C := X.carrier) _).hom =
      (iso (𝟙_ _) y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.pair (λₗ y.fst).hom (λₗ y.snd).hom :
          BalancedPair.ComponentwiseData.act (𝟙_ (C₁.carrier × C₂.carrier)) y ⟶ y)
  iso_middle (a : A₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    γ.middle.hom.app a ⊵ₗ (BalancedPair.extend B).obj y ≫
        (iso ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier) y).hom =
      (iso (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) y).hom ≫
        (BalancedPair.extend B).map (sourceMiddle M N a y)

end Sources

section Targets

variable [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
    (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  [MonoidalRightAction Y.carrier P]

/-- A cocontinuous right action of a composite of the targets extending the componentwise
translations of balanced pairs. -/
structure TargetTranslations where
  cocontinuous (x : Y.carrier) : IsCocontinuousLinear k (MonoidalRightAction.actionRight P x)
  cocontinuous' (z : P) : IsCocontinuousLinear k (MonoidalRightAction.actionLeft Y.carrier z)
  /-- The comparison on the value at a pair. -/
  iso (q : D₁.carrier × D₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (BalancedPair.extend B).obj y ⊙ᵣ γ'.proj.obj q ≅
      (BalancedPair.extend B).obj (BalancedPair.ComponentwiseData.act (mop q) y)
  iso_naturality (q : D₁.carrier × D₂.carrier)
      {y z : BalancedPair k A₂.carrier M.carrier N.carrier} (f : y ⟶ z) :
    (BalancedPair.extend B).map f ⊵ᵣ γ'.proj.obj q ≫ (iso q z).hom =
      (iso q y).hom ≫ (BalancedPair.extend B).map ((targetPairData M N).map (mop q) f)
  iso_naturality_right {p q : D₁.carrier × D₂.carrier} (φ : p ⟶ q)
      (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (BalancedPair.extend B).obj y ⊴ᵣ γ'.proj.map φ ≫ (iso q y).hom =
      (iso p y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.pair (φ.mop ⊵ₗ y.fst) (φ.mop ⊵ₗ y.snd) :
          BalancedPair.ComponentwiseData.act (mop p) y ⟶
            BalancedPair.ComponentwiseData.act (mop q) y)
  iso_tensor (p q : D₁.carrier × D₂.carrier)
      (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (BalancedPair.extend B).obj y ⊴ᵣ δ γ'.proj p q ≫
        (αᵣ _ (γ'.proj.obj p) (γ'.proj.obj q)).hom ≫ (iso p y).hom ⊵ᵣ γ'.proj.obj q ≫
          (iso q (BalancedPair.ComponentwiseData.act (mop p) y)).hom =
      (iso (p ⊗ q) y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.pair (αₗ (mop q) (mop p) y.fst).hom (αₗ (mop q) (mop p) y.snd).hom :
          BalancedPair.ComponentwiseData.act (mop (p ⊗ q)) y ⟶
            BalancedPair.ComponentwiseData.act (mop q)
              (BalancedPair.ComponentwiseData.act (mop p) y))
  iso_unit (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (BalancedPair.extend B).obj y ⊴ᵣ η γ'.proj ≫
        (MonoidalRightAction.actionUnitIso (C := Y.carrier) _).hom =
      (iso (𝟙_ _) y).hom ≫ (BalancedPair.extend B).map
        (BalancedPair.pair (λₗ y.fst).hom (λₗ y.snd).hom :
          BalancedPair.ComponentwiseData.act (𝟙_ (D₁.carrier × D₂.carrier)ᴹᵒᵖ) y ⟶ y)
  iso_middle (a : A₂.carrier) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (BalancedPair.extend B).obj y ⊴ᵣ γ'.middle.hom.app a ≫
        (iso ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier) y).hom =
      (iso (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier) y).hom ≫
        (BalancedPair.extend B).map (targetMiddle M N a y)

end Targets

end CenteredBimodule

end Canon
