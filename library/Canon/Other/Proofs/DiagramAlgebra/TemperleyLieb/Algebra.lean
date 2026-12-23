import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Category

/-!
# The Temperley–Lieb algebra

The algebra of endomorphisms of `n` points in the Temperley–Lieb category, its cap-cup
generators and the coefficient of the identity diagram.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory

variable {R : Type u} [CommRing R]

/-- The Temperley–Lieb algebra on `n` strands with loop value `δ`: formal combinations of planar
matchings of `n` bottom and `n` top points, multiplied by stacking, each closed loop giving a
factor `δ`. In a product `x * y`, the diagrams of `x` lie on top of those of `y`.



-/
abbrev TemperleyLieb (δ : R) (n : ℕ) : Type u :=
  @End (TLCat δ) TLCat.instCategory.toCategoryStruct (TLCat.of δ n)

/-- The product of the Temperley–Lieb algebra stacks its left factor on top of its right one; it is
the multiplication of the endomorphism ring.


-/
instance TemperleyLieb.instMul {δ : R} {n : ℕ} : Mul (TemperleyLieb δ n) :=
  inferInstanceAs (Mul (TemperleyLieb δ n))

namespace TL

variable (δ : R) {n : ℕ}

/-- The generator of the Temperley–Lieb algebra with a cap and a cup on the strands `i` and
`i + 1`.


-/
def e (i : Fin (n - 1)) : TemperleyLieb δ n :=
  diagram δ (PlanarMatching.capCup i)

variable {δ}

/-- The coefficient of the identity diagram in an element of the Temperley–Lieb algebra.

-/
def idCoeff : TemperleyLieb δ n →ₗ[R] R :=
  (basis δ _ _).coord (PlanarMatching.id _)

end TL

end Canon
