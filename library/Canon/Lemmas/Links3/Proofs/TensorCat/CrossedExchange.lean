/-
The exchange of a homogeneous object with an equivariant object in the two forms of a braided
crossed category.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.CrossedCategories
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding

/-!
# The exchange with an equivariant object in a braided crossed category

A braided `G`-crossed category has two forms, and `SharedLemmasB.CrossedCategories.toBraidedGCrossed`
is a bijection from one to the other.  Along it the equivariant objects correspond, and the exchange
`X ⊗ Y ≅ Y ⊗ X` of an object `X` of degree `g` with an equivariant object `Y` is the same morphism.

## Main definition

* `Published3.Links.equivariantEquiv T`: the equivariant objects of the two forms of an action.

## Main result

* `Published3.Links.degreeFlipIso_hom_eq_halfBraiding`: the two exchanges agree.
-/

open CategoryTheory MonoidalCategory Limits
open SharedLemmasB.CrossedCategories (toGroupAction toBraidedGCrossed)

universe w w' v u

namespace Published3.Links

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The equivariant objects of the two forms of an action correspond: the same object with the same
isomorphisms. -/
def equivariantEquiv (T : TensorAction k G C) :
    T.Equivariantization ≃ TensorCat.Equivariant (toGroupAction T) where
  toFun X := ⟨X.obj, X.iso, fun g h => (X.iso_mul g h).symm⟩
  invFun Y := ⟨Y.obj, Y.u, fun g h => (Y.comm g h).symm⟩

/-- **The exchanges agree**: for `X` of degree `g` and an equivariant object `Y`, the isomorphism
`TensorCat.BraidedGCrossed.degreeFlipIso` is the official half-braiding
`CategoryTheory.MonoidalCategory.BraidedGCrossedCategory.halfBraiding`.  Every structure
`TensorCat.BraidedGCrossed` on a category with finite direct sums is `toBraidedGCrossed E` for
exactly one `E`, by `SharedLemmasB.CrossedCategories.bijective_toBraidedGCrossed`. -/
theorem degreeFlipIso_hom_eq_halfBraiding [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (E : BraidedGCrossedCategory k G C) {g : G} {X : C} (hX : E.component g X)
    (Y : E.toTensorAction.Equivariantization) :
    ((toBraidedGCrossed E).degreeFlipIso g X hX (equivariantEquiv _ Y)).hom =
      E.halfBraiding hX Y :=
  rfl

end Published3.Links
