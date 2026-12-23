import Canon.Lie.VermaModule

/-!
# Irreducible highest weight modules of a semisimple Lie algebra

Let `g` be a semisimple Lie algebra with a Cartan subalgebra `h` and a system of positive roots,
and `ρ` half the sum of the positive roots. For a linear form `λ` on `h`, the module `L(λ)` is the
irreducible quotient of the Verma module `M(λ)`, whose generator has weight `λ - ρ`: the
quotient of `M(λ)` by the sum of its proper submodules.

## Main definition

* `LieAlgebra.IsKilling.ShiftedSimpleModule H b l`: the module `L(λ)` of highest weight `λ - ρ`.
-/

noncomputable section

open LieModule Module

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The sum of the proper submodules of the Verma module `M(λ)`. -/
def vermaRadical (l : Dual K H) :
    Submodule (UniversalEnvelopingAlgebra K L) (ShiftedVermaModule H b l) :=
  sSup {N | N ≠ ⊤}

/-- The module `L(λ)` of a finite-dimensional semisimple Lie algebra `g` over a field `K` of
characteristic zero, for a linear form `λ` on a splitting Cartan subalgebra `h` and a system of
positive roots given by a base `b`: the irreducible quotient of the Verma module `M(λ)`, whose
generator is a highest weight vector of weight `λ - ρ`, with `ρ` half the sum of the positive
roots. No other quotient of `M(λ)` is irreducible
(`LieAlgebra.IsKilling.shiftedSimpleModule_unique`). The weight `λ - ρ` is called the highest weight
of `L(λ)`; the class of the generator of `M(λ)` is a highest weight vector of `L(λ)` of this weight
and generates it. Its weight space for the weight `λ - ρ` is a line
(`LieAlgebra.IsKilling.finrank_weightSpace_shiftedSimpleModule`).

See more: standard textbooks
See more: milicic-localization-book p.99
Convention: the irreducible quotient is given as the quotient of `M(λ)` by the sum of all its proper submodules; when this sum is a proper submodule, the quotient is irreducible and no other quotient of `M(λ)` is. -/
abbrev ShiftedSimpleModule (l : Dual K H) : Type _ :=
  ShiftedVermaModule H b l ⧸ vermaRadical H b l

end LieAlgebra.IsKilling

end
