import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition

/-!
# Horizontal composites of bimodule functors and transformations

Composition of bimodule categories is functorial: bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'`
give a bimodule functor between composites of `M`, `N` and of `M'`, `N'`, determined up to
isomorphism by its restriction along the universal balanced functor. It is recorded as a
relation, like composition itself.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

namespace Canon

universe w v₁ v₂ v₃ v u₁ u₂ u₃ u

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {M' : Type u} [Category.{v} M'] [Abelian M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {N' : Type u} [Category.{v} N'] [Abelian N'] [Linear k N']
  [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BimoduleCategory k D E N']
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  {P' : Type u} [Category.{v} P'] [Abelian P'] [Linear k P']
  [MonoidalLeftAction C P'] [MonoidalRightAction E P'] [BimoduleCategory k C E P']

/-- Data exhibiting `H : P ⟶ P'` as the horizontal composite of `F : M ⟶ M'` and `G : N ⟶ N'`,
the functor that they induce between the relative tensor products `B : M × N ⟶ P` and
`B' : M' × N' ⟶ P'`: both are universal, and a natural isomorphism `H (B m n) ≅ B' (F m) (G n)`
commutes with the balancings and with the comparisons of the outer actions. This determines `H` up
to isomorphism.


-/
structure BimoduleFunctor.HorizontalComposite
    (B : BimoduleBalancedFunctor k C D E M N P) (B' : BimoduleBalancedFunctor k C D E M' N' P')
    (F : BimoduleFunctor k C D M M') (G : BimoduleFunctor k D E N N')
    (H : BimoduleFunctor k C E P P') where
  /-- The source `P` is the relative tensor product of `M` and `N`. -/
  source_isRelativeTensor : B.toBalancedFunctor.IsRelativeTensor
  /-- The target `P'` is the relative tensor product of `M'` and `N'`. -/
  target_isRelativeTensor : B'.toBalancedFunctor.IsRelativeTensor
  /-- The comparison on an object `B m n`. -/
  iso (m : M) (n : N) :
    H.toFunctor.obj ((B.toFunctor.obj m).obj n) ≅
      (B'.toFunctor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)
  /-- It is natural in the object of `M`. -/
  naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    H.toFunctor.map ((B.toFunctor.map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ (B'.toFunctor.map (F.toFunctor.map f)).app (G.toFunctor.obj n)
  /-- It is natural in the object of `N`. -/
  naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    H.toFunctor.map ((B.toFunctor.obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ (B'.toFunctor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g)
  /-- It commutes with the balancings. -/
  balance (m : M) (d : D) (n : N) :
    H.toFunctor.map (B.balance m d n).hom ≫ (iso m (d ⊙ₗ n)).hom =
      (iso (m ⊙ᵣ d) n).hom ≫
        (B'.toFunctor.map (δᵣ F.toFunctor m d)).app (G.toFunctor.obj n) ≫
          (B'.balance (F.toFunctor.obj m) d (G.toFunctor.obj n)).hom ≫
            (B'.toFunctor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n)
  /-- It commutes with the comparisons of the outer left action. -/
  leftAction (c : C) (m : M) (n : N) :
    μₗ H.toFunctor c ((B.toFunctor.obj m).obj n) ≫ H.toFunctor.map (B.leftIso c m n).hom ≫
        (iso (c ⊙ₗ m) n).hom =
      c ⊴ₗ (iso m n).hom ≫
        (B'.leftIso c (F.toFunctor.obj m) (G.toFunctor.obj n)).hom ≫
          (B'.toFunctor.map (μₗ F.toFunctor c m)).app (G.toFunctor.obj n)
  /-- It commutes with the comparisons of the outer right action. -/
  rightAction (m : M) (n : N) (e : E) :
    μᵣ H.toFunctor ((B.toFunctor.obj m).obj n) e ≫ H.toFunctor.map (B.rightIso m n e).hom ≫
        (iso m (n ⊙ᵣ e)).hom =
      (iso m n).hom ⊵ᵣ e ≫
        (B'.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) e).hom ≫
          (B'.toFunctor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n e)

/-- The transformation `ζ` is the horizontal composite of `η` and `θ`: on an object `B m n` it is
`B' (η m) (θ n)`, read through the two comparisons.

-/
def BimoduleFunctor.HorizontalComposite.IsHorizontalTransformation
    {B : BimoduleBalancedFunctor k C D E M N P} {B' : BimoduleBalancedFunctor k C D E M' N' P'}
    {F F₁ : BimoduleFunctor k C D M M'} {G G₁ : BimoduleFunctor k D E N N'}
    {H H₁ : BimoduleFunctor k C E P P'}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H)
    (h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁)
    (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) : Prop :=
  ∀ (m : M) (n : N),
    ζ.toNatTrans.app ((B.toFunctor.obj m).obj n) ≫ (h₁.iso m n).hom =
      (h.iso m n).hom ≫ (B'.toFunctor.map (η.toNatTrans.app m)).app (G.toFunctor.obj n) ≫
        (B'.toFunctor.obj (F₁.toFunctor.obj m)).map (θ.toNatTrans.app n)

end Canon
