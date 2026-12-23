/-
Lax comparisons of the two bracketings of three balanced functors, and dual pairings of
finite bimodule categories.
-/
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.TC.Adjunction

/-!
# Dual pairings of finite bimodule categories

Let `M` be a finite bimodule category from `A` to `B` and `N` one from `B` to `A`. In the
3-category of finite tensor categories `N` is a left adjoint of the 1-morphism `M` when
there are a unit `B ⟶ N ⊠ M` and a counit `M ⊠ N ⟶ A` with invertible zigzags
(`TensorCat.FinBimodCat.Adjunction`). A counit is induced by a balanced functor
`M × N → A`; a unit is a functor into a relative Deligne tensor product and cannot be given
on the objects `n ⊠ m`. For Douglas, Schommer-Pries and Snyder, Proposition 3.2.1, `N` is
the category of module functors `M → A`, the counit is evaluation and the unit comes from
the identification of `N ⊠ M` with the module endofunctors of `M`. Here the same data is
recorded without functor categories, as two pairings, two comparison maps and four families
of adjunctions:

* a pairing `hom : M × N → A` that is balanced over `B`, the internal morphism objects;
* a pairing `cohom : N × M → B` that is balanced over `A`; the unit is then a right adjoint
  of the bimodule functor that `cohom` induces on `N ⊠ M`;
* maps `hom (m, n) ⊙ₗ m' ⟶ m ⊙ᵣ cohom (n, m')` and
  `n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'`, compatible with all the structure;
* for every `n` an object `rep n` of `M` with adjunctions `- ⊙ₗ rep n ⊣ hom (-, n)` and
  `cohom (-, rep n) ⊣ - ⊙ₗ n`, and for every `m` an object `corep m` of `N` with adjunctions
  `corep m ⊙ᵣ - ⊣ hom (m, -)` and `cohom (corep m, -) ⊣ m ⊙ᵣ -`, whose units and counits
  are tied to the lineators and to the comparison maps.

## Main definitions

* `TensorCat.IsLaxAssociator`, `TensorCat.IsColaxAssociator`: a family of morphisms, not
  necessarily invertible, between the two bracketings `bX (bP (m, n), x)` and
  `bY (m, bQ (n, x))` of four balanced functors into the same bimodule category is natural
  and compatible with the two balancings and the two outer lineators. With isomorphisms
  this is `TensorCat.IsAssociator` for the identity functor.
* `TensorCat.FinBimodCat.DualPairing M N`: the pairings, comparison maps and adjunctions
  above.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

section Relation

variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]

/-- The morphisms `t m n x : bX (bP (m, n), x) ⟶ bY (m, bQ (n, x))` compare the two ways of
composing the balanced functors `bP : M × N → P`, `bX : P × K → X`, `bQ : N × K → Q` and
`bY : M × Q → X`, whose functors of one variable are linear for the outer actions:
* `t` is natural in `m`, `n` and `x`;
* `t` takes the balancing over `B`, which on the left is that of `bP` and on the right is
  that of `bY` followed by the left lineator of `bQ`, from one side to the other;
* `t` takes the balancing over `C`, which on the left is the right lineator of `bP` followed
  by the balancing of `bX` and on the right is the balancing of `bQ`, from one side to the
  other;
* `t` takes the left lineators of `bP` and `bX` to the left lineator of `bY`;
* `t` takes the right lineator of `bX` to the right lineators of `bQ` and `bY`.

These are the conditions of `TensorCat.IsAssociator` on its isomorphisms, for the identity
functor of `X`, asked of morphisms that need not be invertible. -/
def IsLaxAssociator (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K X)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bQ : BalancedFunctor k C N K Q)
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    (bY : BalancedFunctor k B M Q X)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    (t : ∀ (m : M) (n : N) (x : K),
      (bX.functor.obj ((bP.functor.obj m).obj n)).obj x ⟶
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) : Prop :=
  (∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
      ((bX.functor.map ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ≫ t m' n' x' =
        t m n x ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h)) ∧
    (∀ (m : M) (β : B) (n : N) (x : K),
      (bX.functor.map (bP.balancing m β n).hom).app x ≫ t m (β ⊙ₗ n) x ≫
          (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
        t (m ⊙ᵣ β) n x ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom) ∧
    (∀ (m : M) (n : N) (γ : C) (x : K),
      ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫ t m n (γ ⊙ₗ x) =
        t m (n ⊙ᵣ γ) x ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom) ∧
    (∀ (α : A) (m : M) (n : N) (x : K),
      ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫ (α ⊴ₗ t m n x) =
        t (α ⊙ₗ m) n x ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m) ∧
    ∀ (m : M) (n : N) (x : K) (d : D),
      δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (t m n x ⊵ᵣ d) =
        t m n (x ⊙ᵣ d) ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d

/-- The morphisms `t m n x : bY (m, bQ (n, x)) ⟶ bX (bP (m, n), x)` compare the two ways of
composing the balanced functors `bP : M × N → P`, `bX : P × K → X`, `bQ : N × K → Q` and
`bY : M × Q → X`, in the direction opposite to `TensorCat.IsLaxAssociator`: `t` is natural
in the three variables and compatible with the balancings over `B` and over `C` and with
the left and right lineators. With `μₗ` the inverse of the left lineator of `bQ`, these are
the conditions satisfied by the inverses of the isomorphisms of an associator. -/
def IsColaxAssociator (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K X)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bQ : BalancedFunctor k C N K Q)
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    (bY : BalancedFunctor k B M Q X)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    (t : ∀ (m : M) (n : N) (x : K),
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x) ⟶
        (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) : Prop :=
  (∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
      ((bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h)) ≫
          t m' n' x' =
        t m n x ≫
          (bX.functor.map ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ∧
    (∀ (m : M) (β : B) (n : N) (x : K),
      t (m ⊙ᵣ β) n x ≫ (bX.functor.map (bP.balancing m β n).hom).app x =
        (bY.balancing m β ((bQ.functor.obj n).obj x)).hom ≫
          (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫ t m (β ⊙ₗ n) x) ∧
    (∀ (m : M) (n : N) (γ : C) (x : K),
      t m (n ⊙ᵣ γ) x ≫ (bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
          (bX.balancing ((bP.functor.obj m).obj n) γ x).hom =
        (bY.functor.obj m).map (bQ.balancing n γ x).hom ≫ t m n (γ ⊙ₗ x)) ∧
    (∀ (α : A) (m : M) (n : N) (x : K),
      t (α ⊙ₗ m) n x ≫ (bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n) =
        δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m ≫ (α ⊴ₗ t m n x)) ∧
    ∀ (m : M) (n : N) (x : K) (d : D),
      t m n (x ⊙ᵣ d) ≫ δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d =
        (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d ≫ (t m n x ⊵ᵣ d)

end Relation

namespace FinBimodCat

variable {A B : FinTensorCat.{w, v, u} k}

/-- A dual pairing between finite bimodule categories `M`, from `A` to `B`, and `N`, from `B`
to `A`: the data from which `N` is a left adjoint of `M` among the 1-morphisms of the
3-category of finite tensor categories.
* `hom : M × N → A`, a balanced functor of bimodule categories over `B`, and
  `cohom : N × M → B`, a balanced functor of bimodule categories over `A`;
* `assoc m n m' : hom (m, n) ⊙ₗ m' ⟶ m ⊙ᵣ cohom (n, m')`, a lax comparison of the two
  bracketings of `M × N × M → M`, and `coassoc n m n' : n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'`,
  a comparison of the two bracketings of `N × M × N → N` in the other direction;
* for every object `n` of `N` an object `rep n` of `M` and adjunctions
  `- ⊙ₗ rep n ⊣ hom (-, n)`, between `A` and `M`, whose counit commutes with the left
  lineators, and `cohom (-, rep n) ⊣ - ⊙ₗ n`, between `N` and `B`, whose unit at `n'` is
  `n' ≅ n' ⊙ᵣ 𝟙 ⟶ n' ⊙ᵣ hom (rep n, n) ⟶ cohom (n', rep n) ⊙ₗ n`, the unit of the first
  adjunction at the unit object followed by `coassoc`;
* for every object `m` of `M` an object `corep m` of `N` and adjunctions
  `corep m ⊙ᵣ - ⊣ hom (m, -)`, between `A` and `N`, whose counit commutes with the right
  lineators, and `cohom (corep m, -) ⊣ m ⊙ᵣ -`, between `M` and `B`, whose unit at `m'` is
  `m' ≅ 𝟙 ⊙ₗ m' ⟶ hom (m, corep m) ⊙ₗ m' ⟶ m ⊙ᵣ cohom (corep m, m')`, the unit of the first
  adjunction at the unit object followed by `assoc`.

The action functors are the unit laws `Composite.leftUnit` and `Composite.rightUnit`. -/
structure DualPairing (M : FinBimodCat k A B) (N : FinBimodCat k B A) where
  /-- The pairing `(m, n) ↦ hom (m, n)` with values in `A`, balanced over `B`. -/
  hom : BalancedFunctor k B.carrier M.carrier N.carrier (regular A).carrier
  /-- For every `n` the functor `m ↦ hom (m, n)` commutes with the left actions of `A`. -/
  homLeftLinear : ∀ n : N.carrier, Functor.LeftLinear (hom.functor.flip.obj n) A.carrier
  /-- For every `m` the functor `n ↦ hom (m, n)` commutes with the right actions of `A`. -/
  homRightLinear : ∀ m : M.carrier, Functor.RightLinear (hom.functor.obj m) A.carrier
  /-- The linear structures of `hom` are compatible with each other and with the balancing. -/
  hom_isBimoduleBalanced : hom.IsBimoduleBalanced A.carrier A.carrier
  /-- The pairing `(n, m) ↦ cohom (n, m)` with values in `B`, balanced over `A`. -/
  cohom : BalancedFunctor k A.carrier N.carrier M.carrier (regular B).carrier
  /-- For every `m` the functor `n ↦ cohom (n, m)` commutes with the left actions of `B`. -/
  cohomLeftLinear : ∀ m : M.carrier, Functor.LeftLinear (cohom.functor.flip.obj m) B.carrier
  /-- For every `n` the functor `m ↦ cohom (n, m)` commutes with the right actions of `B`. -/
  cohomRightLinear : ∀ n : N.carrier, Functor.RightLinear (cohom.functor.obj n) B.carrier
  /-- The linear structures of `cohom` are compatible with each other and with the
  balancing. -/
  cohom_isBimoduleBalanced : cohom.IsBimoduleBalanced B.carrier B.carrier
  /-- The comparison `hom (m, n) ⊙ₗ m' ⟶ m ⊙ᵣ cohom (n, m')`. -/
  assoc : ∀ (m : M.carrier) (n : N.carrier) (m' : M.carrier),
    ((Composite.leftUnit M).functor.functor.obj ((hom.functor.obj m).obj n)).obj m' ⟶
      ((Composite.rightUnit M).functor.functor.obj m).obj ((cohom.functor.obj n).obj m')
  /-- The comparison `assoc` is natural and compatible with balancings and lineators. -/
  isLaxAssociator_assoc : IsLaxAssociator (A := A.carrier) (D := B.carrier) hom
    (Composite.leftUnit M).functor cohom (Composite.rightUnit M).functor assoc
  /-- The comparison `n ⊙ᵣ hom (m, n') ⟶ cohom (n, m) ⊙ₗ n'`. -/
  coassoc : ∀ (n : N.carrier) (m : M.carrier) (n' : N.carrier),
    ((Composite.rightUnit N).functor.functor.obj n).obj ((hom.functor.obj m).obj n') ⟶
      ((Composite.leftUnit N).functor.functor.obj ((cohom.functor.obj n).obj m)).obj n'
  /-- The comparison `coassoc` is natural and compatible with balancings and lineators. -/
  isColaxAssociator_coassoc : IsColaxAssociator (A := B.carrier) (D := A.carrier) cohom
    (Composite.leftUnit N).functor hom (Composite.rightUnit N).functor coassoc
  /-- The object of `M` that represents the functor `hom (-, n)`. -/
  rep : N.carrier → M.carrier
  /-- The functor `hom (-, n)` from `M` to `A` is right adjoint to `- ⊙ₗ rep n`. -/
  homAdj : ∀ n : N.carrier,
    (Composite.leftUnit M).functor.functor.flip.obj (rep n) ⊣ hom.functor.flip.obj n
  /-- The counit `hom (m, n) ⊙ₗ rep n ⟶ m` of `homAdj` commutes with the left lineators. -/
  homAdj_counit : ∀ (n : N.carrier) (a : A.carrier) (m : M.carrier),
    ((Composite.leftUnit M).functor.functor.flip.obj (rep n)).map
          (δₗ (hom.functor.flip.obj n) a m) ≫
        δₗ ((Composite.leftUnit M).functor.functor.flip.obj (rep n)) a
            ((hom.functor.obj m).obj n) ≫
          (a ⊴ₗ (homAdj n).counit.app m) =
      (homAdj n).counit.app (a ⊙ₗ m)
  /-- The functor `- ⊙ₗ n` from `B` to `N` is right adjoint to `cohom (-, rep n)`. -/
  cohomAdj : ∀ n : N.carrier,
    cohom.functor.flip.obj (rep n) ⊣ (Composite.leftUnit N).functor.functor.flip.obj n
  /-- The unit of `cohomAdj` is the unit of `homAdj` at the unit object followed by
  `coassoc`. -/
  cohomAdj_unit : ∀ n n' : N.carrier,
    (cohomAdj n).unit.app n' =
      (ρᵣ n').inv ≫
        ((Composite.rightUnit N).functor.functor.obj n').map
            ((homAdj n).unit.app (𝟙_ A.carrier : (regular A).carrier) ≫
              (hom.functor.map (λₗ (rep n)).hom).app n) ≫
          coassoc n' (rep n) n
  /-- The object of `N` that represents the functor `hom (m, -)`. -/
  corep : M.carrier → N.carrier
  /-- The functor `hom (m, -)` from `N` to `A` is right adjoint to `corep m ⊙ᵣ -`. -/
  homAdj' : ∀ m : M.carrier,
    (Composite.rightUnit N).functor.functor.obj (corep m) ⊣ hom.functor.obj m
  /-- The counit `corep m ⊙ᵣ hom (m, n) ⟶ n` of `homAdj'` commutes with the right
  lineators. -/
  homAdj'_counit : ∀ (m : M.carrier) (n : N.carrier) (a : A.carrier),
    ((Composite.rightUnit N).functor.functor.obj (corep m)).map
          (δᵣ (hom.functor.obj m) n a) ≫
        δᵣ ((Composite.rightUnit N).functor.functor.obj (corep m))
            ((hom.functor.obj m).obj n) a ≫
          ((homAdj' m).counit.app n ⊵ᵣ a) =
      (homAdj' m).counit.app (n ⊙ᵣ a)
  /-- The functor `m ⊙ᵣ -` from `B` to `M` is right adjoint to `cohom (corep m, -)`. -/
  cohomAdj' : ∀ m : M.carrier,
    cohom.functor.obj (corep m) ⊣ (Composite.rightUnit M).functor.functor.obj m
  /-- The unit of `cohomAdj'` is the unit of `homAdj'` at the unit object followed by
  `assoc`. -/
  cohomAdj'_unit : ∀ m m' : M.carrier,
    (cohomAdj' m).unit.app m' =
      (λₗ m').inv ≫
        ((Composite.leftUnit M).functor.functor.map
            ((homAdj' m).unit.app (𝟙_ A.carrier : (regular A).carrier) ≫
              (hom.functor.obj m).map (ρᵣ (corep m)).hom)).app m' ≫
          assoc m (corep m) m'

/-- In a dual pairing, for every `n` the functor `m ↦ hom (m, n)` commutes with the left
actions of `A`. -/
instance DualPairing.instHomLeftLinear {M : FinBimodCat k A B} {N : FinBimodCat k B A}
    (D : DualPairing M N) (n : N.carrier) :
    Functor.LeftLinear (D.hom.functor.flip.obj n) A.carrier :=
  D.homLeftLinear n

/-- In a dual pairing, for every `m` the functor `n ↦ hom (m, n)` commutes with the right
actions of `A`. -/
instance DualPairing.instHomRightLinear {M : FinBimodCat k A B} {N : FinBimodCat k B A}
    (D : DualPairing M N) (m : M.carrier) :
    Functor.RightLinear (D.hom.functor.obj m) A.carrier :=
  D.homRightLinear m

/-- In a dual pairing, for every `m` the functor `n ↦ cohom (n, m)` commutes with the left
actions of `B`. -/
instance DualPairing.instCohomLeftLinear {M : FinBimodCat k A B} {N : FinBimodCat k B A}
    (D : DualPairing M N) (m : M.carrier) :
    Functor.LeftLinear (D.cohom.functor.flip.obj m) B.carrier :=
  D.cohomLeftLinear m

/-- In a dual pairing, for every `n` the functor `m ↦ cohom (n, m)` commutes with the right
actions of `B`. -/
instance DualPairing.instCohomRightLinear {M : FinBimodCat k A B} {N : FinBimodCat k B A}
    (D : DualPairing M N) (n : N.carrier) :
    Functor.RightLinear (D.cohom.functor.obj n) B.carrier :=
  D.cohomRightLinear n

end FinBimodCat

end TensorCat
