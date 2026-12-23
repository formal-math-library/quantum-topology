/-
Formal characters of modules of a semisimple Lie algebra.
-/
import Canon.Lie.SimpleHighestWeightModule
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Formal characters

Let `g` be a semisimple Lie algebra with a Cartan subalgebra `h` and a system of positive roots.
The formal character of a finite-dimensional module is the element `∑ ν, dim M[ν] e^ν` of the
group ring of the linear forms on `h`; it lies in the group ring of the weight lattice.

## Main definitions

* `LieAlgebra.IsKilling.formalCharacter H M`: the formal character of a module `M` of `U(g)`.
* `LieAlgebra.IsKilling.IsDominantWeight H b μ`: `μ` is a dominant integral weight.
* `LieAlgebra.IsKilling.highestWeightCharacter H b μ`: the formal character of the irreducible
  module `V_μ` of highest weight `μ`.
-/

noncomputable section

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

section Character

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- The weight space `M[ν]` of a linear form `ν` on the Cartan subalgebra: the vectors on which
every element `h` of it acts by the scalar `ν h`. -/
def formalCharacter.weightSpace (ν : Dual K H) : Submodule K M :=
  ⨅ h : H, Module.End.eigenspace (Algebra.lsmul K K M (ι K (h : L))) (ν h)

/-- The formal character `ch M = ∑ ν, dim M[ν] e^ν` of a finite-dimensional module `M` of a
semisimple Lie algebra, given as a module of its enveloping algebra: an element of the group ring
of the linear forms on the Cartan subalgebra, which lies in the group ring of the weight lattice.
Here `M[ν]` is the space of the vectors on which every `h` in the Cartan subalgebra acts by
`ν h`.

See more: standard textbooks
Convention: the domain is the finite-dimensional modules, in which the Cartan subalgebra acts semisimply; outside it the formula takes the default values of its parts, the sum `0` when infinitely many weight spaces are non-zero and the dimension `0` for an infinite-dimensional one. -/
def formalCharacter : AddMonoidAlgebra ℤ (Dual K H) :=
  ∑ᶠ ν : Dual K H, AddMonoidAlgebra.single ν (finrank K (formalCharacter.weightSpace H M ν) : ℤ)

end Character

variable (b : (rootSystem H).Base)

/-- A dominant integral weight: a linear form `μ` on the Cartan subalgebra whose value at the
coroot of every root positive for the base `b` is a natural number.

See more: standard textbooks
Convention: dominance is asked at every positive coroot, which is the same as at the simple ones, each positive coroot being a combination of simple coroots with natural coefficients. -/
def IsDominantWeight (μ : Dual K H) : Prop :=
  ∀ α : H.root, b.IsPos α → ∃ n : ℕ, μ (coroot α.1) = n

/-- The formal character `ch V_μ` of the irreducible module `V_μ` of highest weight `μ`, the
irreducible quotient of the Verma module of highest weight `μ`.

See more: standard textbooks
Convention: `V_μ` is `L(λ)` for `λ = μ + ρ`, whose highest weight is `λ - ρ = μ`; it is finite-dimensional exactly for dominant integral `μ`, and for others the value is the default of `formalCharacter`. -/
def highestWeightCharacter (μ : Dual K H) : AddMonoidAlgebra ℤ (Dual K H) :=
  formalCharacter H (ShiftedSimpleModule H b (μ + halfSumPos H b))

end LieAlgebra.IsKilling

end
