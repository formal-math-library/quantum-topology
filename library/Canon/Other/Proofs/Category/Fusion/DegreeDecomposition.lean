import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Degree decompositions of monoidal categories

A degree decomposition of a preadditive monoidal category by a finite group `G` splits every
object naturally into parts of each degree, multiplicatively for the tensor product; this is a
`G`-grading in a form which does not need semisimplicity or direct sums.
-/

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe v u g

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (G : Type g) [Group G] [Fintype G] [DecidableEq G]

/-- A grading of a monoidal category by a finite group `G`, given by the projections on the
homogeneous parts: for every `g` a natural idempotent endomorphism of the identity functor,
orthogonal for different degrees and adding up to the identity, such that degrees multiply in
tensor products. The unit object then has degree `1`.


-/
structure DegreeDecomposition where
  /-- The projection to the part of degree `g`. -/
  proj : G → (X : C) → (X ⟶ X)
  /-- The projections are natural. -/
  naturality : ∀ (g : G) {X Y : C} (f : X ⟶ Y), f ≫ proj g Y = proj g X ≫ f
  /-- The projections are idempotent and orthogonal. -/
  proj_comp : ∀ (g h : G) (X : C), proj g X ≫ proj h X = if g = h then proj g X else 0
  /-- The projections add up to the identity. -/
  sum_proj : ∀ X : C, ∑ g, proj g X = 𝟙 X
  /-- Degrees multiply in a tensor product. -/
  proj_tensor : ∀ (g : G) (X Y : C),
    proj g (X ⊗ Y) = ∑ a, ∑ b, if a * b = g then proj a X ⊗ₘ proj b Y else 0

end Canon
