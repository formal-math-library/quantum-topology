/-
The isomorphisms exhibiting a bimodule functor as an associator of composition.
-/
import Canon.TensorCat.BimoduleAssociator

/-!
# Associator isomorphisms

The relation `TensorCat.IsAssociator bP bX bQ bY a` asks for isomorphisms
`e m n x : a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` satisfying five conditions. To compose
an associator with other functors one has to name these isomorphisms.

* `TensorCat.IsAssociatorIso bP bX bQ bY a e`: the family `e` satisfies the five conditions
  of `TensorCat.IsAssociator`.
* `TensorCat.IsAssociator.exists_isAssociatorIso`: an associator has such a family.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

/-- The isomorphisms `e m n x : a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` exhibit the bimodule
functor `a` as an associator: they are natural in the three variables, they take the
balancings over `B` and over `C` of the two sides to each other, and they take the left and
the right lineators of the two sides to each other. These are the five conditions on the
isomorphisms of `TensorCat.IsAssociator`. -/
def IsAssociatorIso (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K X)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bQ : BalancedFunctor k C N K Q)
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    (bY : BalancedFunctor k B M Q Y)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    (a : BimoduleFunctor k A D X Y)
    (e : ∀ (m : M) (n : N) (x : K),
      a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) : Prop :=
  (∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ≫ (e m' n' x').hom =
        (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h)) ∧
    (∀ (m : M) (β : B) (n : N) (x : K),
      a.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫
          (e m (β ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
        (e (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom) ∧
    (∀ (m : M) (n : N) (γ : C) (x : K),
      a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫
          (e m n (γ ⊙ₗ x)).hom =
        (e m (n ⊙ᵣ γ) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom) ∧
    (∀ (α : A) (m : M) (n : N) (x : K),
      a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ a.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (α ⊴ₗ (e m n x).hom) =
        (e (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m) ∧
    ∀ (m : M) (n : N) (x : K) (d : D),
      a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            ((e m n x).hom ⊵ᵣ d) =
        (e m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
  {a : BimoduleFunctor k A D X Y}

/-- An associator comes with isomorphisms `a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))`
satisfying the five conditions of `TensorCat.IsAssociatorIso`. -/
theorem IsAssociator.exists_isAssociatorIso (h : IsAssociator bP bX bQ bY a) :
    ∃ e, IsAssociatorIso bP bX bQ bY a e :=
  h.2.2.2.2

end TensorCat
