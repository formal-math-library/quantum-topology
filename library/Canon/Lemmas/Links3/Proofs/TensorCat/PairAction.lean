import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Actions

/-!
# The action on the first halves of balanced pairs

The proofs construct composites of bimodule categories from balanced pairs `(m, n)`, on which the
outer tensor category `A` acts through the first half.  In an official composite, with the product
`m ⊠ n` of a pair, this is the left action of `A`, through the lineators of the composite.

## Main definitions

* `Published3.Links.PairAction.productMap`: the product of a morphism of balanced pairs.
* `Published3.Links.PairAction.actFstIso`: the product of `(a ⊙ₗ m, n)` is `a ⊙ₗ (m ⊠ n)`.

## Main result

* `Published3.Links.PairAction.productMap_actFstMap`: these isomorphisms are natural for all
  morphisms of balanced pairs.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat Canon.BalancedPair
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace Published3.Links.PairAction

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : FinBimodCat.Composite M N P)
  (a : A.carrier) {x y : Canon.BalancedPair k B.carrier M.carrier N.carrier}

/-- The product `m ⊠ n` of a balanced pair in a composite. -/
abbrev product (x : Canon.BalancedPair k B.carrier M.carrier N.carrier) : P.carrier :=
  (c.functor.functor.obj x.fst).obj x.snd

/-- The product of a morphism of balanced pairs. -/
def productMap : (x ⟶ y) →ₗ[k] (product c x ⟶ product c y) :=
  extendMap c.functor.toOther x y

theorem productMap_homMk (b : B.carrier) (f : x.fst ⟶ y.fst ⊙ᵣ b) (g : b ⊙ₗ x.snd ⟶ y.snd) :
    productMap c (homMk b f g) = (c.functor.functor.map f).app x.snd ≫
      (c.functor.balancing y.fst b x.snd).hom ≫ (c.functor.functor.obj y.fst).map g :=
  extendMap_homMk _ _ _ _

/-- **Acting on the first half** of a balanced pair is acting on its product in a composite. -/
def actFstIso (x : Canon.BalancedPair k B.carrier M.carrier N.carrier) :
    product c (actFst a x) ≅ a ⊙ₗ product c x where
  hom := δₗ (c.functor.functor.flip.obj x.snd) a x.fst
  inv := μₗ (c.functor.functor.flip.obj x.snd) a x.fst
  hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _
  inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _

/-- The isomorphisms `(a ⊙ₗ m) ⊠ n ≅ a ⊙ₗ (m ⊠ n)` are natural for the morphisms of balanced pairs,
on which `a` acts through the first half. -/
theorem productMap_actFstMap (p : x ⟶ y) :
    productMap c (x := actFst a x) (y := actFst a y) (actFstMap a p) ≫ (actFstIso c a y).hom =
      (actFstIso c a x).hom ≫ a ⊴ₗ productMap c p := by
  obtain ⟨_, _, _⟩ := Canon.BimoduleCategory.left_actionLeft (k := k) (D := C.carrier)
    (M := P.carrier) a
  refine LinearMap.congr_fun (f := Linear.rightComp k _ (actFstIso c a y).hom ∘ₗ
    productMap c (x := actFst a x) (y := actFst a y) ∘ₗ actFstMap a)
    (g := Linear.leftComp k _ (actFstIso c a x).hom ∘ₗ
      Functor.mapLinearMap k (MonoidalLeftAction.actionLeft P.carrier a) ∘ₗ productMap c)
    (linearMap_ext fun b f g => ?_) p
  have h₁ := c.isBimoduleBalanced.1 a y.fst g
  have h₂ := c.isBimoduleBalanced.2.2.2.1 a y.fst b x.snd
  have h₃ := δₗ_naturality_right (c.functor.functor.flip.obj x.snd) a f
  have h₄ : (c.functor.functor.map (BimoduleCategory.middleAssocIso a y.fst b).inv).app x.snd ≫
      (c.functor.functor.map (BimoduleCategory.middleAssocIso a y.fst b).hom).app x.snd = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  change productMap c (x := actFst a x) (y := actFst a y) (actFstMap a (homMk b f g)) ≫
    (actFstIso c a y).hom = (actFstIso c a x).hom ≫ a ⊴ₗ productMap c (homMk b f g)
  rw [actFstMap_homMk, productMap_homMk, productMap_homMk]
  simp only [MonoidalLeftAction.actionHomRight_comp, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]
  refine (congrArg _ (congrArg _ (congrArg _ h₁))).trans ?_
  rw [reassoc_of% h₂]
  refine (congrArg _ ((reassoc_of% h₄) _)).trans ?_
  exact (reassoc_of% h₃) _

end Published3.Links.PairAction
