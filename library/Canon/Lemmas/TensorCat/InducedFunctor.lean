/-
The relation between a pair of bimodule functors and a functor that they induce, with
respect to two balanced functors.
-/
import Canon.TensorCat.Balanced
import Canon.TensorCat.BimoduleFunctor

/-!
# The functor induced by a pair of bimodule functors, for arbitrary balanced functors

Let `b : M × N → P` and `b' : M' × N' → P'` be balanced functors between bimodule
categories over the same monoidal categories `A`, `B`, `C`, whose functors of one variable
are linear for the outer actions (`CategoryTheory.Functor.LeftLinear`,
`CategoryTheory.Functor.RightLinear`), and let `F : M → M'` and `G : N → N'` be bimodule
functors. `TensorCat.IsInducedFunctor b b' F G H` states of a bimodule functor `H : P → P'`
that `H (b (m, n)) ≅ b' (F m, G n)`, compatibly with all the structure;
`TensorCat.IsInducedFunctorIso b b' F G H e` states it of given isomorphisms `e`.

For the universal balanced functors of two presentations of composites of finite bimodule
categories these are the relations `TensorCat.FinBimodCat.Composite.IsInduced` and
`TensorCat.FinBimodCat.Composite.IsInducedIso`, which describe the horizontal composite of
two bimodule functors. The form for arbitrary balanced functors is used to verify these
relations in examples, where the balanced functors are not bundled as composites.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']

/-- The isomorphisms `e m n : H (b (m, n)) ≅ b' (F m, G n)` exhibit the bimodule functor
`H : P → P'` as induced by the bimodule functors `F : M → M'` and `G : N → N'`, with respect
to balanced functors `b : M × N → P` and `b' : M' × N' → P'` whose functors of one variable
are linear for the outer actions of `A` and `C`:
* `e` is natural in `m` and `n`;
* `e` takes the balancing of `b` to that of `b'`: moving `β` across inside `b` and then
  pulling it out of `G` is the same as pulling it out of `F` and then moving it across
  inside `b'`;
* `e` takes the left lineators of `b` and `H` to those of `F` and `b'`;
* `e` takes the right lineators of `b` and `H` to those of `G` and `b'`.

All lineators are Mathlib's `δₗ` and `δᵣ`: those of `b` and `b'` are the lineators of the
functors `b (-, n)` and `b (m, -)`. -/
def IsInducedFunctorIso (b : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
    (b' : BalancedFunctor k B M' N' P')
    [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
    [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
    (F : BimoduleFunctor k A B M M') (G : BimoduleFunctor k B C N N')
    (H : BimoduleFunctor k A C P P')
    (e : ∀ (m : M) (n : N),
      H.toFunctor.obj ((b.functor.obj m).obj n) ≅
        (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) : Prop :=
  (∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
    H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (e m' n').hom =
      (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
        (b'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)) ∧
  (∀ (m : M) (β : B) (n : N),
    H.toFunctor.map (b.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) =
      (e (m ⊙ᵣ β) n).hom ≫
        (b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom) ∧
  (∀ (a : A) (m : M) (n : N),
    H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
        δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫ (a ⊴ₗ (e m n).hom) =
      (e (a ⊙ₗ m) n).hom ≫
        (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)) ∧
  ∀ (m : M) (n : N) (c : C),
    H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
        δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫ ((e m n).hom ⊵ᵣ c) =
      (e m (n ⊙ᵣ c)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) c

/-- The bimodule functor `H : P → P'` is induced by the bimodule functors `F : M → M'` and
`G : N → N'`, with respect to balanced functors `b : M × N → P` and `b' : M' × N' → P'`
whose functors of one variable are linear for the outer actions of `A` and `C`: there are
isomorphisms `e m n : H (b (m, n)) ≅ b' (F m, G n)`, natural in `m` and `n`, that take the
balancing of `b` to that of `b'`, the left lineators of `b` and `H` to those of `F` and
`b'`, and the right lineators of `b` and `H` to those of `G` and `b'`
(`TensorCat.IsInducedFunctorIso`).

The balanced functors are not required to be universal; when `b` is a relative Deligne
tensor product and `P'` is abelian, the underlying functor of `H` is determined up to
isomorphism. -/
def IsInducedFunctor (b : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
    (b' : BalancedFunctor k B M' N' P')
    [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
    [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
    (F : BimoduleFunctor k A B M M') (G : BimoduleFunctor k B C N N')
    (H : BimoduleFunctor k A C P P') : Prop :=
  ∃ e : ∀ (m : M) (n : N),
      H.toFunctor.obj ((b.functor.obj m).obj n) ≅
        (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n),
    IsInducedFunctorIso b b' F G H e

end TensorCat
