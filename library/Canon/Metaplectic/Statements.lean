/-
Property F for metaplectic modular categories.
-/
import Canon.Metaplectic.Basic
import Canon.PropertyF.Basic

/-!
# Property F for metaplectic modular categories

The braid group representations of an `N`-metaplectic modular category, `N` odd, have finite
images (Gustafson, Rowell and Ruan).
-/

universe v u

namespace Metaplectic

open CategoryTheory MonoidalCategory TensorCat

/-- **Property F for metaplectic modular categories** (Gustafson–Rowell–Ruan, Theorem 1).
Let `N > 1` be an odd integer and `C` an `N`-metaplectic modular category.  Then `C` has
property F: for every object `X`, every `m` and every simple object `a`, the representation
of the braid group `B_m` on the space of morphisms from `a` to `X^{⊗m}` has finite image.

Catalogue: qt-thm-metaplectic-modular-categories-have-property-f
First proved or stated (we believe): Rowell, Wenzl (2017), SO(N)₂ braid group representations are Gaussian [case of SO(N)₂]; Gustafson, Rowell, Ruan (2018), Metaplectic categories, gauging and property F [general case]. -/
theorem hasPropertyF_of_isMetaplectic (N : ℕ) (hN : 1 < N) (hodd : Odd N) (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion ℂ C] [DaggerCategory C] (h : IsMetaplectic N C) :
    PropertyF.HasPropertyF ℂ C :=
  sorry

end Metaplectic
