import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.HigherCategory.SegalSpace.UnderlyingNFold
import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion

/-!
# Models of the symmetric monoidal Morita category

A model of the higher Morita category of a symmetric monoidal quasicategory is an injectively
fibrant completion of the underlying fold Segal spaces of its spaces of composite algebras, with
the maps that exhibit it; through them a family of composite algebras gives a cell, and an
`E_n`-algebra an object.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- A model of the symmetric monoidal `(∞, n + 1)`-category of `E_n`-algebras, bimodules and their
higher analogues in a symmetric monoidal quasicategory: an injectively fibrant diagram equivalent
to the completion of the underlying `(n + 1)`-fold Segal spaces of the composite algebras.


-/
structure MoritaCategory (S : SymmetricMonoidalQuasicategory.{u}) (n : ℕ) where
  /-- A fibrant model of the composite algebras. -/
  uple : GammaSpace.{u} (n + 1)
  /-- The underlying fold Segal spaces. -/
  fold : GammaSpace.{u} (n + 1)
  /-- Their completion. -/
  completion : GammaSpace.{u} (n + 1)
  /-- The higher category. -/
  category : GammaSpace.{u} (n + 1)
  /-- The map to the fibrant model. -/
  toUple : S.moritaGamma n ⟶ uple
  /-- The map from the underlying fold Segal spaces. -/
  fromFold : fold ⟶ uple
  /-- The completion map. -/
  toCompletion : fold ⟶ completion
  /-- The map to the fibrant model of the completion. -/
  toCategory : completion ⟶ category
  toUple_equivalence : IsLevelwiseWeakEquivalence toUple
  fromFold_universal : GammaSpace.IsUnderlyingNFold fromFold
  toCompletion_universal : GammaSpace.IsCompletion toCompletion
  toCategory_equivalence : IsLevelwiseWeakEquivalence toCategory
  category_fibrant : IsInjectivelyFibrant category

/-- The cells `a` of the Morita category that a family `x` of composite algebras gives: a cell of
the underlying fold Segal space lies over the component of `x` and goes to the component of `a`
under the completion that defines the category.


-/
def MoritaCategory.IsCellOf {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ}
    (M : MoritaCategory S n) {v : MultiSimplex (n + 1)}
    (a : (M.category.obj (SegalGamma.mk 1, op v)) _⦋0⦌)
    (x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌) : Prop :=
  ∃ y : (M.fold.obj (SegalGamma.mk 1, op v)) _⦋0⦌,
    SSet.π₀.mk ((M.fromFold.app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) y) =
        SSet.π₀.mk ((M.toUple.app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) x) ∧
      SSet.π₀.mk (((M.toCompletion ≫ M.toCategory).app (SegalGamma.mk 1, op v)).app (op ⦋0⦌) y) =
        SSet.π₀.mk a

/-- The object of the Morita category that an `E_n`-algebra `A` is: one equivalent to the image in
the completion of the object of the space of composite algebras whose algebra is `A`.


-/
def MoritaCategory.IsObjectOf {S : SymmetricMonoidalQuasicategory.{u}} {n : ℕ}
    (M : MoritaCategory S n) (a : (M.category.level 1).Object)
    (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) : Prop :=
  ∃ x : ((S.moritaGamma n).level 1).Object,
    EnAlgebra.ofObject (F := S.gridDiagram n) x = A ∧ M.IsCellOf (v := fun _ ↦ ⦋0⦌) a x

end Canon
