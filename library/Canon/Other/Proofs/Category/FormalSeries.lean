import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The category of formal series over a preadditive category

For a preadditive category `C` the category `C[[t]]` has the objects of `C` and, as morphisms,
formal power series in `t` whose coefficients are morphisms of `C`. This file gives its morphisms,
identities and composition; the axioms of a category are verified in
`Canon.Category.FormalSeries.Category`.
-/

open CategoryTheory Finset

namespace Canon

universe v u

/-- The objects of `C[[t]]`, which are those of `C`, wrapped in a trivial subtype so that their
morphisms, given by the instance `FormalSeriesCat.instCategoryStruct`, are not those of `C`. -/
@[implicit_reducible]
def FormalSeriesCat (C : Type u) : Type u :=
  {_X : C // True}

namespace FormalSeriesCat

/-- The object of `C[[t]]` given by an object of `C`. -/
abbrev of {C : Type u} (X : C) : FormalSeriesCat C :=
  ⟨X, trivial⟩

/-- The underlying object of `C`. -/
abbrev obj {C : Type u} (X : FormalSeriesCat C) : C :=
  X.1

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The category `C[[t]]` on the objects of `C`: a morphism is the sequence of its
coefficients, the identity is the constant series at `𝟙` and composition is the Cauchy product.
These are the hom sets and composition of a formal deformation of a linear category: over a field
`k`, sequences of morphisms are the completed tensor product of the hom space with `k[[t]]`. -/
instance instCategoryStruct : CategoryStruct.{v} (FormalSeriesCat C) where
  Hom X Y := ℕ → (X.obj ⟶ Y.obj)
  id X n := if n = 0 then 𝟙 X.obj else 0
  comp f g n := ∑ p ∈ antidiagonal n, f p.1 ≫ g p.2

/-- The coefficient of `tⁿ` in a morphism of `C[[t]]`. -/
def coeff {X Y : FormalSeriesCat C} (f : X ⟶ Y) (n : ℕ) : X.obj ⟶ Y.obj := f n

@[ext]
theorem hom_ext {X Y : FormalSeriesCat C} {f g : X ⟶ Y} (h : ∀ n, coeff f n = coeff g n) :
    f = g :=
  funext h

theorem coeff_id (X : FormalSeriesCat C) (n : ℕ) :
    coeff (𝟙 X) n = if n = 0 then 𝟙 X.obj else 0 := rfl

theorem coeff_comp {X Y Z : FormalSeriesCat C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    coeff (f ≫ g) n = ∑ p ∈ antidiagonal n, coeff f p.1 ≫ coeff g p.2 := rfl

end FormalSeriesCat

end Canon
