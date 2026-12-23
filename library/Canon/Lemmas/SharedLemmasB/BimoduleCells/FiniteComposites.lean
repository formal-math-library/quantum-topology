/-
Composites of finite bimodule categories, among all finitely cocomplete ones.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Composite

/-!
# Composites of finite bimodule categories are composites among the finitely cocomplete ones

The library composes bimodule categories in two bicategories: that of finite bimodule categories,
where the composite is a relative Deligne product, and that of the finitely cocomplete ones, where
it is a relative Deligne–Kelly product and the two factors stand in the opposite order. For finite
bimodule categories the two are the same: a finite bimodule category is presented as a composite in
the one sense exactly as in the other, and the same functors are induced on composites.

* `SharedLemmasB.FiniteComposites.compositeEquiv`: presentations as a composite.
* `SharedLemmasB.FiniteComposites.isInduced_iff`: composition of 2-morphisms along an object.
-/

namespace SharedLemmasB.FiniteComposites

open CategoryTheory TensorCat HigherFusion

universe w

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}

/-- A finite bimodule category is presented as a composite of finite bimodule categories exactly as
it is presented as a composite of finitely cocomplete ones, with the factors in the opposite
order. -/
def compositeEquiv (M : FinBimodCat k A B) (N : FinBimodCat k B C) (P : FinBimodCat k A C) :
    FinBimodCat.Composite M N P ≃
      BimodCatC.Composite (finBimodToCatC N) (finBimodToCatC M) (finBimodToCatC P) where
  toFun := finCompositeToCatC
  invFun c :=
    { functor := c.functor
      isRelativeDeligneProduct :=
        { abelian := P.isFiniteAbelian.abelian
          isEquivalence := fun L _ _ _ => c.isRelativeDeligneKellyProduct.isEquivalence L }
      leftLinear := c.leftLinear
      rightLinear := c.rightLinear
      isBimoduleBalanced := c.isBimoduleBalanced }
  left_inv _ := rfl
  right_inv _ := rfl

variable {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- A functor between composites of finite bimodule categories is induced by functors of the two
factors in the one sense exactly when it is in the other. -/
theorem isInduced_iff (c : FinBimodCat.Composite M N P) (c' : FinBimodCat.Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') :
    BimodCatC.Composite.IsInduced (compositeEquiv M N P c) (compositeEquiv M' N' P' c')
      (finHomToCatC G) (finHomToCatC F) (finHomToCatC H) ↔ c.IsInduced c' F G H :=
  Iff.rfl

end SharedLemmasB.FiniteComposites
