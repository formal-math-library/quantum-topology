/-
The tetrahedral graph cut open at an edge.
-/
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The tetrahedral composites

For four vertices `f₁ : m ⟶ k ⊗ l`, `f₂ : k ⟶ i ⊗ j`, `f₃ : j ⊗ l ⟶ n`, `f₄ : i ⊗ n ⟶ m` the
composite `tetraComp f₁ f₂ f₃ f₄ : m ⟶ m` is the tetrahedral graph cut open at the edge `m`. The
composite `tetraCompMirror` is that of the mirror image.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {i j k l m n : C}

/-- The tetrahedral graph cut open at the edge `m`, as an endomorphism of `m`. -/
def tetraComp (f₁ : m ⟶ k ⊗ l) (f₂ : k ⟶ i ⊗ j) (f₃ : j ⊗ l ⟶ n) (f₄ : i ⊗ n ⟶ m) : m ⟶ m :=
  f₁ ≫ f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ f₃ ≫ f₄

/-- The tetrahedral graph with the mirror bracketing, cut open at the edge `m`. -/
def tetraCompMirror (g₁ : m ⟶ i ⊗ n) (g₂ : n ⟶ j ⊗ l) (g₃ : i ⊗ j ⟶ k) (g₄ : k ⊗ l ⟶ m) : m ⟶ m :=
  g₁ ≫ i ◁ g₂ ≫ (α_ i j l).inv ≫ g₃ ▷ l ≫ g₄

end CategoryTheory.PivotalCategoryB
