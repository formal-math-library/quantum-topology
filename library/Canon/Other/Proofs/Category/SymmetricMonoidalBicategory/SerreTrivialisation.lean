import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Serre

/-!
# Trivialisations of the Serre automorphism

The data of a dual with an adjoint of its evaluation, together with an invertible 2-cell from the
Serre automorphism built from them to the identity.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]

/-- A trivialisation of the Serre automorphism of `x`: a dual of `x` with a right adjoint of the
evaluation, and an invertible 2-cell from the Serre automorphism built from them to the identity.


-/
structure SerreTrivialisation (x : B) extends SerreData x where
  /-- The invertible 2-cell from the Serre automorphism to the identity. -/
  trivialisation : serreAutomorphism toSerreData ≅ 𝟙 x

end Canon
