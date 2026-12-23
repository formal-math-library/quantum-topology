import Canon.ClassicalLanglands.Pinning
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Pinned groups of type `A`

The simple roots of a pinned group of type `A` form a path with simple bonds.

## Main definitions

* `MainEquivalence.IsTypeA`: a numbering of the simple roots with the Cartan matrix of type `A`.
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The characters `α` are the simple roots of a pinned group, each taken once, and their values on
the coroots are the entries of the Cartan matrix of type `A`. -/
structure IsTypeA (P : Pinning k H X) {m : ℕ} (α : Fin m → X) : Prop where
  injective : Function.Injective α
  range_eq : Set.range α = P.simpleRoots
  coroot_apply : ∀ i j (c : X →+ ℤ), P.IsCoroot (α j) c → c (α i) = CartanMatrix.A m i j

end MainEquivalence

end
