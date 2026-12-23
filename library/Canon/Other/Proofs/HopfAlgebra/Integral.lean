import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Integrals on a Hopf algebra

A left or right integral on a bialgebra `H` is a linear functional on `H` that is a left or right
integral of the dual algebra.
-/

namespace Canon

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- A left integral on `H`: a functional `χ` with `∑ x₍₁₎ χ(x₍₂₎) = χ(x) 1` for all `x`.

-/
def IsLeftIntegral (χ : H →ₗ[k] k) : Prop :=
  ∀ x, TensorProduct.rid k H (χ.lTensor H (Coalgebra.comul x)) = χ x • 1

/-- A right integral on `H`: a functional `χ` with `∑ χ(x₍₁₎) x₍₂₎ = χ(x) 1` for all `x`.

-/
def IsRightIntegral (χ : H →ₗ[k] k) : Prop :=
  ∀ x, TensorProduct.lid k H (χ.rTensor H (Coalgebra.comul x)) = χ x • 1

end Canon
