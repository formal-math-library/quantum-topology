import Canon.HigherCat.AlgGamma
import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams

/-!
# Strict families of infinity-categories over powers of `Δ`

A functor from a category `A` to diagrams of infinity-categories indexed by multi-indices gives a
map from the nerve of `A` and of the opposite of `Δⁿ` to the infinity-category of
infinity-categories.

## Main definitions

* `Supplements.strictCategories Φ`: the map.
* `Supplements.smallCategories Φ`: the map for infinity-categories of a smaller universe than `A`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat InfinityCat

noncomputable section

namespace Supplements

/-- The family of infinity-categories over the nerve of `A` and the opposite of `Δⁿ` that a functor
from `A` to diagrams of infinity-categories gives. -/
def strictCategories {A : Type u} [Category.{0} A] {n : ℕ}
    (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve A ⊗ NDelta.{u} n) ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.map (nerveProd A (DeltaN.{u} n)ᵒᵖ) ≫
    strictDiagram ((𝟭 A).prod (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
      Functor.uncurry.obj Φ)

/-- A family of diagrams of small infinity-categories. -/
def smallCategories {A : Type 1} [Category.{0} A] {n : ℕ}
    (Φ : A ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ CatObj.{0}) : nerve A ⊗ NDelta.{1} n ⟶ CatInfty.{0} :=
  nerveProd A (DeltaN.{1} n)ᵒᵖ ≫ nerveMap ((𝟭 A).prod
    (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙ Functor.uncurry.obj Φ) ≫
      CoherentNerve.ofNerve CatObj.{0}

end Supplements

end
