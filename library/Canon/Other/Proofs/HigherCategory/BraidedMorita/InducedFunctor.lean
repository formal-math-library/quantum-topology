import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HigherProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition

/-!
# Composites and products of functors of centred bimodules

A pair of functors of centred bimodules induces functors between vertical composites, between
horizontal composites and between products. We say when a functor is the induced one: on pure
tensors it is the pair, compatibly with the balancing and the actions.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]

section Vertical

variable {A B : BraidedTensorCat.{w, v, u} k} {C D E : CentralAlgebra A B}
  {M M' : CenteredBimodule C D} {N N' : CenteredBimodule D E} {P P' : CenteredBimodule C E}

/-- A comparison, on pure tensors, of a functor `H` between vertical composites with the pair of
`F` and `G`: natural isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` that commute with the balancings and
with both outer actions.

-/
structure VerticalComparison
    (T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier)
    (T' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
      P'.carrier)
    (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N')
    (H : CenteredBimodule.Hom P P') where
  /-- The isomorphisms. -/
  iso (m : M.carrier) (n : N.carrier) :
    H.functor.toFunctor.obj ((T.toFunctor.obj m).obj n) ≅
      (T'.toFunctor.obj (F.functor.toFunctor.obj m)).obj (G.functor.toFunctor.obj n)
  /-- They are natural in both variables. -/
  naturality {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂) :
    H.functor.toFunctor.map ((T.toFunctor.map f).app n₁ ≫ (T.toFunctor.obj m₂).map g) ≫
        (iso m₂ n₂).hom =
      (iso m₁ n₁).hom ≫ (T'.toFunctor.map (F.functor.toFunctor.map f)).app _ ≫
        (T'.toFunctor.obj _).map (G.functor.toFunctor.map g)
  /-- They commute with the balancings. -/
  balance (m : M.carrier) (d : D.carrier) (n : N.carrier) :
    H.functor.toFunctor.map (T.balance m d n).hom ≫ (iso m (d ⊙ₗ n)).hom ≫
        (T'.toFunctor.obj _).map (Functor.OplaxLeftLinear.δₗ G.functor.toFunctor d n) =
      (iso (m ⊙ᵣ d) n).hom ≫
        (T'.toFunctor.map (Functor.OplaxRightLinear.δᵣ F.functor.toFunctor m d)).app _ ≫
          (T'.balance (F.functor.toFunctor.obj m) d (G.functor.toFunctor.obj n)).hom
  /-- They commute with the left action. -/
  leftAction (c : C.carrier) (m : M.carrier) (n : N.carrier) :
    μₗ H.functor.toFunctor c _ ≫ H.functor.toFunctor.map (T.leftIso c m n).hom ≫
        (iso (c ⊙ₗ m) n).hom =
      c ⊴ₗ (iso m n).hom ≫ (T'.leftIso c _ _).hom ≫
        (T'.toFunctor.map (μₗ F.functor.toFunctor c m)).app _
  /-- They commute with the right action. -/
  rightAction (m : M.carrier) (n : N.carrier) (e : E.carrier) :
    μᵣ H.functor.toFunctor _ e ≫ H.functor.toFunctor.map (T.rightIso m n e).hom ≫
        (iso m (n ⊙ᵣ e)).hom =
      (iso m n).hom ⊵ᵣ e ≫ (T'.rightIso _ _ e).hom ≫
        (T'.toFunctor.obj _).map (μᵣ G.functor.toFunctor n e)

/-- The transformation `ζ` between functors of vertical composites is the one that `η` and `θ`
induce: on pure tensors it is `η ⊠ θ` through the comparisons `φ` and `φ'`.

-/
def VerticalComparison.Intertwines
    {T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
    {T' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
      P'.carrier}
    {F F' : CenteredBimodule.Hom M M'} {G G' : CenteredBimodule.Hom N N'}
    {H H' : CenteredBimodule.Hom P P'} (φ : VerticalComparison T T' F G H)
    (φ' : VerticalComparison T T' F' G' H') (η : BimoduleTransformation F.functor F'.functor)
    (θ : BimoduleTransformation G.functor G'.functor)
    (ζ : BimoduleTransformation H.functor H'.functor) : Prop :=
  ∀ (m : M.carrier) (n : N.carrier),
    ζ.toNatTrans.app ((T.toFunctor.obj m).obj n) ≫ (φ'.iso m n).hom =
      (φ.iso m n).hom ≫ (T'.toFunctor.map (η.toNatTrans.app m)).app _ ≫
        (T'.toFunctor.obj _).map (θ.toNatTrans.app n)

/-- `H` is the functor between vertical composites induced by `F` and `G`: some natural
isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` commute with the balancings and with both outer actions.

-/
def IsVerticallyInduced
    (T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier)
    (T' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
      P'.carrier)
    (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N')
    (H : CenteredBimodule.Hom P P') : Prop :=
  Nonempty (VerticalComparison T T' F G H)

end Vertical

section Horizontal

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M M' : CenteredBimodule C₁ D₁} {N N' : CenteredBimodule C₂ D₂} {Z Z' : CenteredBimodule X Y}

/-- A comparison, on pure tensors, of a functor `H` between horizontal composites with the pair
of `F` and `G`: natural isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` that commute with the balancings and
with the componentwise actions.

-/
structure HorizontalComparison (h : HorizontalComposition γ γ' M N Z)
    (h' : HorizontalComposition γ γ' M' N' Z') (F : CenteredBimodule.Hom M M')
    (G : CenteredBimodule.Hom N N') (H : CenteredBimodule.Hom Z Z') where
  /-- The isomorphisms. -/
  iso (m : M.carrier) (n : N.carrier) :
    H.functor.toFunctor.obj ((h.toFunctor.obj m).obj n) ≅
      (h'.toFunctor.obj (F.functor.toFunctor.obj m)).obj (G.functor.toFunctor.obj n)
  /-- They are natural in both variables. -/
  naturality {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂) :
    H.functor.toFunctor.map ((h.toFunctor.map f).app n₁ ≫ (h.toFunctor.obj m₂).map g) ≫
        (iso m₂ n₂).hom =
      (iso m₁ n₁).hom ≫ (h'.toFunctor.map (F.functor.toFunctor.map f)).app _ ≫
        (h'.toFunctor.obj _).map (G.functor.toFunctor.map g)
  /-- They commute with the balancings. -/
  balance (m : M.carrier) (a : A₂.carrier) (n : N.carrier) :
    H.functor.toFunctor.map (h.balance m a n).hom ≫
        (iso m ((C₂.central.left.obj a).1 ⊙ₗ n)).hom ≫
          (h'.toFunctor.obj _).map
            (Functor.OplaxLeftLinear.δₗ G.functor.toFunctor (C₂.central.left.obj a).1 n) =
      (iso (m ⊙ᵣ (D₁.central.right.obj a).1) n).hom ≫
        (h'.toFunctor.map
          (Functor.OplaxRightLinear.δᵣ F.functor.toFunctor m (D₁.central.right.obj a).1)).app _ ≫
          (h'.balance (F.functor.toFunctor.obj m) a (G.functor.toFunctor.obj n)).hom
  /-- They commute with the left action of pairs. -/
  leftAction (p : C₁.carrier × C₂.carrier) (m : M.carrier) (n : N.carrier) :
    μₗ H.functor.toFunctor (γ.proj.obj p) _ ≫ H.functor.toFunctor.map (h.leftIso p m n).hom ≫
        (iso (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
      γ.proj.obj p ⊴ₗ (iso m n).hom ≫ (h'.leftIso p _ _).hom ≫
        (h'.toFunctor.map (μₗ F.functor.toFunctor p.1 m)).app _ ≫
          (h'.toFunctor.obj _).map (μₗ G.functor.toFunctor p.2 n)
  /-- They commute with the right action of pairs. -/
  rightAction (m : M.carrier) (n : N.carrier) (q : D₁.carrier × D₂.carrier) :
    μᵣ H.functor.toFunctor _ (γ'.proj.obj q) ≫ H.functor.toFunctor.map (h.rightIso m n q).hom ≫
        (iso (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
      (iso m n).hom ⊵ᵣ γ'.proj.obj q ≫ (h'.rightIso _ _ q).hom ≫
        (h'.toFunctor.map (μᵣ F.functor.toFunctor m q.1)).app _ ≫
          (h'.toFunctor.obj _).map (μᵣ G.functor.toFunctor n q.2)

/-- The transformation `ζ` between functors of horizontal composites is the one that `η` and `θ`
induce: on pure tensors it is `η ⊠ θ` through the comparisons `φ` and `φ'`.

-/
def HorizontalComparison.Intertwines {h : HorizontalComposition γ γ' M N Z}
    {h' : HorizontalComposition γ γ' M' N' Z'} {F F' : CenteredBimodule.Hom M M'}
    {G G' : CenteredBimodule.Hom N N'} {H H' : CenteredBimodule.Hom Z Z'}
    (φ : HorizontalComparison h h' F G H) (φ' : HorizontalComparison h h' F' G' H')
    (η : BimoduleTransformation F.functor F'.functor)
    (θ : BimoduleTransformation G.functor G'.functor)
    (ζ : BimoduleTransformation H.functor H'.functor) : Prop :=
  ∀ (m : M.carrier) (n : N.carrier),
    ζ.toNatTrans.app ((h.toFunctor.obj m).obj n) ≫ (φ'.iso m n).hom =
      (φ.iso m n).hom ≫ (h'.toFunctor.map (η.toNatTrans.app m)).app _ ≫
        (h'.toFunctor.obj _).map (θ.toNatTrans.app n)

/-- `H` is the functor between horizontal composites induced by `F` and `G`: some natural
isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` commute with the balancings and with the componentwise
actions.

-/
def IsHorizontallyInduced (h : HorizontalComposition γ γ' M N Z)
    (h' : HorizontalComposition γ γ' M' N' Z') (F : CenteredBimodule.Hom M M')
    (G : CenteredBimodule.Hom N N') (H : CenteredBimodule.Hom Z Z') : Prop :=
  Nonempty (HorizontalComparison h h' F G H)

end Horizontal

section Product

variable {A A' B B' PA PB : BraidedTensorCat.{w, v, u} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}
  {π : CentralAlgebraProduct πA πB C D E} {π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁}
  {M M' : CenteredBimodule C C₁} {N N' : CenteredBimodule D D₁} {Z Z' : CenteredBimodule E E₁}

/-- A comparison, on pure tensors, of a functor `H` between products with the pair of `F` and
`G`: natural isomorphisms `H (m ⊠ n) ≅ F m ⊠ G n` that commute with the componentwise actions.

-/
structure ProductComparison (b : CenteredBimoduleProduct π π₁ M N Z)
    (b' : CenteredBimoduleProduct π π₁ M' N' Z') (F : CenteredBimodule.Hom M M')
    (G : CenteredBimodule.Hom N N') (H : CenteredBimodule.Hom Z Z') where
  /-- The isomorphisms. -/
  iso (m : M.carrier) (n : N.carrier) :
    H.functor.toFunctor.obj (b.box.obj (m, n)) ≅
      b'.box.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n)
  /-- They are natural in both variables. -/
  naturality {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂) :
    H.functor.toFunctor.map (b.box.map (f ×ₘ g)) ≫ (iso m₂ n₂).hom =
      (iso m₁ n₁).hom ≫
        b'.box.map (F.functor.toFunctor.map f ×ₘ G.functor.toFunctor.map g)
  /-- They commute with the left action of pairs. -/
  leftAction (p : C.carrier × D.carrier) (m : M.carrier) (n : N.carrier) :
    μₗ H.functor.toFunctor (π.box.obj p) _ ≫ H.functor.toFunctor.map (b.leftIso p m n).hom ≫
        (iso (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
      π.box.obj p ⊴ₗ (iso m n).hom ≫ (b'.leftIso p _ _).hom ≫
        b'.box.map (μₗ F.functor.toFunctor p.1 m ×ₘ μₗ G.functor.toFunctor p.2 n)
  /-- They commute with the right action of pairs. -/
  rightAction (m : M.carrier) (n : N.carrier) (q : C₁.carrier × D₁.carrier) :
    μᵣ H.functor.toFunctor _ (π₁.box.obj q) ≫ H.functor.toFunctor.map (b.rightIso m n q).hom ≫
        (iso (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
      (iso m n).hom ⊵ᵣ π₁.box.obj q ≫ (b'.rightIso _ _ q).hom ≫
        b'.box.map (μᵣ F.functor.toFunctor m q.1 ×ₘ μᵣ G.functor.toFunctor n q.2)

/-- The transformation `ζ` between functors of products is the product of `η` and `θ`: on pure
tensors it is `η ⊠ θ` through the comparisons `φ` and `φ'`.

-/
def ProductComparison.Intertwines {b : CenteredBimoduleProduct π π₁ M N Z}
    {b' : CenteredBimoduleProduct π π₁ M' N' Z'} {F F' : CenteredBimodule.Hom M M'}
    {G G' : CenteredBimodule.Hom N N'} {H H' : CenteredBimodule.Hom Z Z'}
    (φ : ProductComparison b b' F G H) (φ' : ProductComparison b b' F' G' H')
    (η : BimoduleTransformation F.functor F'.functor)
    (θ : BimoduleTransformation G.functor G'.functor)
    (ζ : BimoduleTransformation H.functor H'.functor) : Prop :=
  ∀ (m : M.carrier) (n : N.carrier),
    ζ.toNatTrans.app (b.box.obj (m, n)) ≫ (φ'.iso m n).hom =
      (φ.iso m n).hom ≫ b'.box.map (η.toNatTrans.app m ×ₘ θ.toNatTrans.app n)

/-- `H` is the product of the functors `F` and `G`: some natural isomorphisms
`H (m ⊠ n) ≅ F m ⊠ G n` commute with the componentwise actions.

-/
def IsProductFunctor (b : CenteredBimoduleProduct π π₁ M N Z)
    (b' : CenteredBimoduleProduct π π₁ M' N' Z') (F : CenteredBimodule.Hom M M')
    (G : CenteredBimodule.Hom N N') (H : CenteredBimodule.Hom Z Z') : Prop :=
  Nonempty (ProductComparison b b' F G H)

end Product

end Canon
