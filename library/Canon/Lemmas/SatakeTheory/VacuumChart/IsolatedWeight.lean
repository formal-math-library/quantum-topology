import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLine

/-!
# Isolated weights

A weight of a representation is isolated for a cocharacter if it has a line of vectors and no other
weight has the same value at the cocharacter. So the vectors span a line that is stable under the
centraliser of the cocharacter.

## Main definition

* `SatakeTheory.CoarseFunctor.IsIsolatedWeight`
-/

noncomputable section

universe u

namespace SatakeTheory.CoarseFunctor

/-- A weight of a representation with a line of vectors that is the only one with its value at a
cocharacter. -/
structure IsIsolatedWeight {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup Λ] (π : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) {n : ℕ}
    (c : Fin n → Fin n → H) (ψ : Λ) (ε f : Fin n → k) : Prop extends IsWeightLine π c ψ ε f where
  isComatrix : FDComod.IsComatrix (k := k) c
  /-- The matrix has no other weight with the same value. -/
  coefficient_eq_zero : ∀ ω ≠ ψ, l ω = l ψ → ∀ i j, characterCoefficient k ω (π (c i j)) = 0

end SatakeTheory.CoarseFunctor
