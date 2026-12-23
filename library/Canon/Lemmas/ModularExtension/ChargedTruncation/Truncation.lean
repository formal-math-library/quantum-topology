import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Truncations of a braided category

A truncation of a braided category `Z` picks, by two orthogonal natural idempotents `d` and `x`,
a part `D` closed under tensor products and a part `X` on which `D` acts, such that the tensor
product of two objects of `X` has no part in `X`.  Cutting the tensor product down to `D ⊕ X`
gives a `ℤ/2`-graded tensor product, which is associative and braided up to scalars when the two
projectors on a product of three objects of `X` satisfy the relations of
`HigherFusion.Truncation.IsCoherent`.

* `HigherFusion.Truncation`: the two idempotents and their laws.
* `HigherFusion.Truncation.p`: the projector to the `D`-part of a product of two objects of `X`.
* `HigherFusion.Truncation.p₁₂`, `HigherFusion.Truncation.p₂₃`: its two insertions in a product
  of three objects.
* `HigherFusion.Truncation.IsCoherent`: the relations between these and the braidings.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

variable (Z : Type u) [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z]

/-- Two orthogonal natural idempotents of a braided category, the first of which cuts out a part
`D` closed under tensor products and the second a part `X` on which `D` acts, the product of two
objects of `X` having no part in `X`. -/
structure Truncation where
  /-- The projector to `D`. -/
  d : 𝟭 Z ⟶ 𝟭 Z
  /-- The projector to `X`. -/
  x : 𝟭 Z ⟶ 𝟭 Z
  d_comp_d (a : Z) : d.app a ≫ d.app a = d.app a
  x_comp_x (a : Z) : x.app a ≫ x.app a = x.app a
  d_comp_x (a : Z) : d.app a ≫ x.app a = 0
  d_unit : d.app (𝟙_ Z) = 𝟙 (𝟙_ Z)
  whiskerRight_d_comp_d (a b : Z) :
    d.app a ▷ b ≫ d.app (a ⊗ b) = d.app a ⊗ₘ d.app b
  whiskerRight_d_comp_x (a b : Z) :
    d.app a ▷ b ≫ x.app (a ⊗ b) = d.app a ⊗ₘ x.app b
  x_tensor_comp_x (a b : Z) : (x.app a ⊗ₘ x.app b) ≫ x.app (a ⊗ b) = 0

namespace Truncation

variable {Z} (T : Truncation Z)

omit [Preadditive Z] [MonoidalCategory Z] [MonoidalPreadditive Z] [BraidedCategory Z] in
/-- A natural endomorphism of the identity commutes with every morphism. -/
theorem app_comp {a b : Z} (t : 𝟭 Z ⟶ 𝟭 Z) (f : a ⟶ b) : f ≫ t.app b = t.app a ≫ f :=
  t.naturality f

/-- The projector to the `D`-part of the product of the `X`-parts of two objects. -/
def p (a b : Z) : a ⊗ b ⟶ a ⊗ b :=
  (T.x.app a ⊗ₘ T.x.app b) ≫ T.d.app (a ⊗ b)

/-- The projector `p` at the first two of three objects, on the `X`-part of the third. -/
def p₁₂ (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  T.p a b ⊗ₘ T.x.app c

/-- The projector `p` at the last two of three objects, on the `X`-part of the first. -/
def p₂₃ (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c :=
  (α_ a b c).hom ≫ (T.x.app a ⊗ₘ T.p b c) ≫ (α_ a b c).inv

/-- The crossing of the first two of three objects. -/
def cross₁₂ (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (b ⊗ a) ⊗ c :=
  (β_ a b).hom ▷ c

/-- The crossing of the last two of three objects. -/
def cross₂₃ (a b c : Z) : (a ⊗ b) ⊗ c ⟶ (a ⊗ c) ⊗ b :=
  (α_ a b c).hom ≫ a ◁ (β_ b c).hom ≫ (α_ a c b).inv

variable {R : Type w} [CommRing R] [Linear R Z]

/-- The relations that make the truncated tensor product associative and braided up to scalars:
with `τ` and `k`, composing from left to right, `p₁₂ p₂₃ p₁₂ = τ p₁₂`, `p₂₃ p₁₂ p₂₃ = τ p₂₃`
and, writing `σ₁`, `σ₂` for the two crossings, `p₁₂ p₂₃ σ₁ p₂₃ = k σ₁ p₁₂ p₂₃` and
`p₂₃ p₁₂ σ₂ p₁₂ = k σ₂ p₂₃ p₁₂`. -/
structure IsCoherent (τ k : R) : Prop where
  p₁₂_p₂₃_p₁₂ (a b c : Z) : T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ T.p₁₂ a b c = τ • T.p₁₂ a b c
  p₂₃_p₁₂_p₂₃ (a b c : Z) : T.p₂₃ a b c ≫ T.p₁₂ a b c ≫ T.p₂₃ a b c = τ • T.p₂₃ a b c
  p₁₂_p₂₃_cross₁₂_p₂₃ (a b c : Z) :
    T.p₁₂ a b c ≫ T.p₂₃ a b c ≫ cross₁₂ a b c ≫ T.p₂₃ b a c =
      k • (cross₁₂ a b c ≫ T.p₁₂ b a c ≫ T.p₂₃ b a c)
  p₂₃_p₁₂_cross₂₃_p₁₂ (a b c : Z) :
    T.p₂₃ a b c ≫ T.p₁₂ a b c ≫ cross₂₃ a b c ≫ T.p₁₂ a c b =
      k • (cross₂₃ a b c ≫ T.p₂₃ a c b ≫ T.p₁₂ a c b)

end Truncation

end HigherFusion
