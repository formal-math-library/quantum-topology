import Canon.TensorCat.SVec
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Simple

/-!
# The braiding invariant of an extension of super vector spaces

Let `ι : sVec ⥤ M` be a functor into a braided `ℂ`-linear monoidal category and `ψ` the image
of the fermion.  An object of `M` is odd when its double braiding with `ψ` is `-1`.  The
invariant of `(M, ι)` is read off the braiding of an odd simple object with itself:

* if an odd simple object `a` has a scalar braiding with itself, the invariant is that scalar
  (the pointed type);
* if an odd simple object `σ` has the unit object and `ψ` as summands of `σ ⊗ σ`, and its
  braiding with itself acts on them by `r₁` and `r₂`, the invariant is `(r₁ + r₂) / √2` (the
  Ising type).

For a minimal extension of `sVec` with a spherical structure of positive dimensions this is
the twist of the odd simple objects, and the multiplicative central charge.

## Main definitions

* `TensorCat.Sixteen.IsOdd ι X`: the double braiding of `X` with the image of the fermion is
  `-1`.
* `TensorCat.Sixteen.IsInvariant ι ξ`: the complex number `ξ` is the braiding invariant of the
  extension `ι`.
-/

universe v u

namespace TensorCat

namespace Sixteen

open CategoryTheory MonoidalCategory

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- An object `X` is odd for a functor `ι` from super vector spaces when its double braiding
with the image of the fermion is `-1`. -/
def IsOdd (ι : SVec.1 ⥤ M) (X : M) : Prop :=
  (β_ (ι.obj SVec.fermion) X).hom ≫ (β_ X (ι.obj SVec.fermion)).hom =
    -𝟙 (ι.obj SVec.fermion ⊗ X)

/-- The complex number `ξ` is the braiding invariant of the functor `ι` from super vector
spaces to a braided category: either some odd simple object `a` has braiding `ξ` with itself,
or some odd simple object `σ` has non-zero morphisms `i` from the unit object and `j` from the
image of the fermion to `σ ⊗ σ` on which the braiding of `σ` with itself acts by scalars `r₁`
and `r₂` with `ξ √2 = r₁ + r₂`. -/
def IsInvariant (ι : SVec.1 ⥤ M) (ξ : ℂ) : Prop :=
  (∃ a : M, Simple a ∧ IsOdd ι a ∧ (β_ a a).hom = ξ • 𝟙 (a ⊗ a)) ∨
    ∃ (σ : M) (i : 𝟙_ M ⟶ σ ⊗ σ) (j : ι.obj SVec.fermion ⟶ σ ⊗ σ) (r₁ r₂ : ℂ),
      Simple σ ∧ IsOdd ι σ ∧ i ≠ 0 ∧ j ≠ 0 ∧ i ≫ (β_ σ σ).hom = r₁ • i ∧
        j ≫ (β_ σ σ).hom = r₂ • j ∧ ξ * (Real.sqrt 2 : ℝ) = r₁ + r₂

end Sixteen

end TensorCat
