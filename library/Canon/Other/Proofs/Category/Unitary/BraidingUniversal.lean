import Canon.Other.Proofs.Category.BraidRepresentation
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.DiagramAlgebra.BraidingUniversal
import Mathlib.CategoryTheory.Simple

/-!
# Universal anyons in unitary braided categories

In a unitary category the spaces of morphisms from the tensor powers of an object `X` into a
simple object carry inner products for which the braid groups act unitarily. This file defines
braiding universality of `X` and universality of `X` for quantum computation by braiding.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A unitary representation of `B_n` on a Hilbert space is the braiding representation on the
morphisms from `X^⊗n` into `Y`: a linear bijection carries one action to the other and the inner
product to a fixed non-zero real multiple of the form `(f, g) ↦ f† g` on the endomorphisms of
`Y`.


-/
def IsUnitaryHomRep (U : UnitaryStructure C) (X Y : C) (n : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : BraidGroup n →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∃ (c : ℝ) (L : H ≃ₗ[ℂ] (tensorPow X n ⟶ Y)), c ≠ 0 ∧
    (∀ x y : H, U.dagger (L x) ≫ L y = ((c : ℂ) * inner ℂ x y) • 𝟙 Y) ∧
    ∀ (b : BraidGroup n) (x : H), L (ρ b x) = homBraidRep ℂ X n Y b (L x)

/-- An object `X` of a braided category is a non-abelian anyon when, for some number of copies and
some simple total charge, not all braids act on the morphisms from `X^⊗n` by commuting operators.


-/
def IsNonAbelianAnyon (X : C) : Prop :=
  ∃ (n : ℕ) (Y : C) (a b : BraidGroup n), Simple Y ∧
    homBraidRep ℂ X n Y (a * b) ≠ homBraidRep ℂ X n Y (b * a)

/-- A non-abelian anyon `X` of a unitary braided category is braiding universal when there is a
number `n₀` such that for all `n ≥ n₀` and every simple object `Y` the braids act on the
morphisms from `X^⊗n` into `Y` by a unitary representation whose closed image contains the
special unitary group of each of its irreducible subrepresentations.


-/
def IsBraidingUniversalAnyon (U : UnitaryStructure C) (X : C) : Prop :=
  IsNonAbelianAnyon X ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Y : C, Simple Y →
    ∃ (d : ℕ) (ρ : BraidGroup n →* (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
      IsUnitaryHomRep U X Y n ρ ∧
        ∀ W, IsIrreducibleSubrep ρ W → IsDenseInSpecialUnitary ρ W

/-- A unitary representation simulates `m` qubits when they can be encoded isometrically in its
space so that every unitary operator on the qubits is approximated on the encoded states, to any
precision and up to a phase, by operators of the representation. -/
def SimulatesQubits {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (m : ℕ) : Prop :=
  ∃ enc : EuclideanSpace ℂ (Fin (2 ^ m)) →ₗᵢ[ℂ] H,
    ∀ u : EuclideanSpace ℂ (Fin (2 ^ m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ m)),
      ∀ ε > (0 : ℝ), ∃ (g : G) (z : ℂ), ‖z‖ = 1 ∧
        ∀ x, ‖ρ g (enc x) - z • enc (u x)‖ ≤ ε * ‖x‖

/-- An object `X` of a unitary braided category gives universal quantum computation by braiding
when any computation is approximately achieved by braiding copies of `X`: for every number `m` of
qubits, `(ℂ²)^⊗m` embeds isometrically in the states of some number of copies of `X` with some
simple total charge, so that each unitary of the qubits, and thus each circuit, is approximated on
the encoded states, to any precision and up to a phase, by braids.


-/
def IsComputationallyUniversalAnyon (U : UnitaryStructure C) (X : C) : Prop :=
  ∀ m : ℕ, ∃ (n : ℕ) (Y : C) (d : ℕ)
    (ρ : BraidGroup n →* (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
      Simple Y ∧ IsUnitaryHomRep U X Y n ρ ∧ SimulatesQubits ρ m

end Canon
