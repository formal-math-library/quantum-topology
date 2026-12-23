/-
The two functors of two variables that compare the two ways of bracketing a triple relative
Deligne tensor product.
-/
import Canon.TensorCat.Balanced
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Re-bracketing functors of a triple relative Deligne tensor product

Let `bP : M × N → P` and `bY : M × Q → Y` be balanced over `B` and let `bX : P × K → X` and
`bQ : N × K → Q` be balanced over `C`, so that `X` plays the role of `(M ⊠ N) ⊠ K` and `Y`
that of `M ⊠ (N ⊠ K)`. The associativity equivalence `X ≃ Y` and its inverse are induced by
two balanced functors of two variables,

* `R : P × K → Y`, with `R (m ⊠ n, x) ≅ m ⊠ (n ⊠ x)` (`TensorCat.IsRightBracketing`), and
* `R' : M × Q → X`, with `R' (m, n ⊠ x) ≅ (m ⊠ n) ⊠ x` (`TensorCat.IsLeftBracketing`).

This file states what it means for given isomorphisms `ψ` to exhibit `R` and `R'` as these
functors: naturality in the three variables and compatibility with the balancings over `B`
and over `C`. The functors `n ↦ bP (m, n)` are right `C`-linear and the functors
`n ↦ bQ (n, x)` are left `B`-linear, in the sense of Mathlib; their lineators enter the
balancings of `(m, n) ↦ bY (m, bQ (n, x))` over `B` and of `(n, x) ↦ bX (bP (m, n), x)`
over `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
variable {B C : Type u} [Category.{v} B] [MonoidalCategory B] [Category.{v} C]
  [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction C K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalRightAction C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction B Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]

variable (bP : BalancedFunctor k B M N P) [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  (bX : BalancedFunctor k C P K X)
  (bQ : BalancedFunctor k C N K Q) [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  (bY : BalancedFunctor k B M Q Y)

/-- The isomorphisms `ψ m n x : R (bP (m, n), x) ≅ bY (m, bQ (n, x))` exhibit the
`C`-balanced functor `R : P × K → Y` as the functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)`:
* `ψ` is natural in `m`, in `n` and in `x`;
* `ψ` takes the balancing of `bP` over `B` to the balancing of `bY` followed by the left
  lineator of `bQ`;
* `ψ` takes the right lineator of `bP` followed by the balancing of `R` over `C` to the
  balancing of `bQ`. -/
def IsRightBracketing (R : BalancedFunctor k C P K Y)
    (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) : Prop :=
  (∀ {m m' : M} (f : m ⟶ m') (n : N) (x : K),
    (R.functor.map ((bP.functor.map f).app n)).app x ≫ (ψ m' n x).hom =
      (ψ m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x)) ∧
  (∀ (m : M) {n n' : N} (g : n ⟶ n') (x : K),
    (R.functor.map ((bP.functor.obj m).map g)).app x ≫ (ψ m n' x).hom =
      (ψ m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.map g).app x)) ∧
  (∀ (m : M) (n : N) {x x' : K} (h : x ⟶ x'),
    (R.functor.obj ((bP.functor.obj m).obj n)).map h ≫ (ψ m n x').hom =
      (ψ m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.obj n).map h)) ∧
  (∀ (m : M) (β : B) (n : N) (x : K),
    (R.functor.map (bP.balancing m β n).hom).app x ≫ (ψ m (β ⊙ₗ n) x).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
      (ψ (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom) ∧
  ∀ (m : M) (n : N) (γ : C) (x : K),
    (R.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
        (R.balancing ((bP.functor.obj m).obj n) γ x).hom ≫ (ψ m n (γ ⊙ₗ x)).hom =
      (ψ m (n ⊙ᵣ γ) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom

/-- The isomorphisms `ψ m n x : R (m, bQ (n, x)) ≅ bX (bP (m, n), x)` exhibit the
`B`-balanced functor `R : M × Q → X` as the functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x`:
* `ψ` is natural in `m`, in `n` and in `x`;
* `ψ` takes the balancing of `R` over `B` followed by the inverse left lineator of `bQ` to
  the balancing of `bP`;
* `ψ` takes the balancing of `bQ` over `C` to the right lineator of `bP` followed by the
  balancing of `bX`. -/
def IsLeftBracketing (R : BalancedFunctor k B M Q X)
    (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj m).obj ((bQ.functor.obj n).obj x) ≅
      (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) : Prop :=
  (∀ {m m' : M} (f : m ⟶ m') (n : N) (x : K),
    (R.functor.map f).app ((bQ.functor.obj n).obj x) ≫ (ψ m' n x).hom =
      (ψ m n x).hom ≫ (bX.functor.map ((bP.functor.map f).app n)).app x) ∧
  (∀ (m : M) {n n' : N} (g : n ⟶ n') (x : K),
    (R.functor.obj m).map ((bQ.functor.map g).app x) ≫ (ψ m n' x).hom =
      (ψ m n x).hom ≫ (bX.functor.map ((bP.functor.obj m).map g)).app x) ∧
  (∀ (m : M) (n : N) {x x' : K} (h : x ⟶ x'),
    (R.functor.obj m).map ((bQ.functor.obj n).map h) ≫ (ψ m n x').hom =
      (ψ m n x).hom ≫ (bX.functor.obj ((bP.functor.obj m).obj n)).map h) ∧
  (∀ (m : M) (β : B) (n : N) (x : K),
    (R.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
        (R.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫ (ψ m (β ⊙ₗ n) x).hom =
      (ψ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x) ∧
  ∀ (m : M) (n : N) (γ : C) (x : K),
    (R.functor.obj m).map (bQ.balancing n γ x).hom ≫ (ψ m n (γ ⊙ₗ x)).hom =
      (ψ m (n ⊙ᵣ γ) x).hom ≫ (bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
        (bX.balancing ((bP.functor.obj m).obj n) γ x).hom

end TensorCat
