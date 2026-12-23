import Canon.Other.Proofs.DiagramAlgebra.HeckeAlgebra

/-!
# Markov traces on the tower of Hecke algebras

A trace on the inductive limit of the Hecke algebras is a linear functional that is `1` at `1`
and invariant under cyclic permutation. An Ocneanu trace with parameter `τ` in addition
multiplies by `τ` when the last generator `T` is added, and a Markov trace with parameter `η`
multiplies by `η` when the last idempotent generator is added.
-/

namespace Canon.HeckeAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- A trace on the inductive limit of the Hecke algebras: a linear functional with value `1` at
`1` that is invariant under cyclic permutation.

-/
structure IsTrace (tr : Limit a b →ₗ[R] R) : Prop where
  map_one : tr 1 = 1
  map_mul_comm : ∀ x y, tr (x * y) = tr (y * x)

/-- An Ocneanu trace with parameter `τ`: a trace on the inductive limit with
`tr (x * T n) = τ * tr x` whenever `x` lies in the algebra on the first `n` strands, `T n` being
the generator that joins strand `n` to strand `n + 1`. Equivalently, a family of traces on the
algebras on `n` strands, compatible with the inclusions, with this property.

-/
structure IsOcneanuTrace (τ : R) (tr : Limit a b →ₗ[R] R) : Prop extends IsTrace tr where
  map_mul_T : ∀ (n : ℕ) (x : HeckeAlgebra a b (n + 1)),
    tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n + 2) (Fin.last n))) =
      τ * tr (toLimit a b (n + 1) x)

/-- A Markov trace with parameter `η`, for the parameters `(q - 1, q)` with `1 + q` a unit: a
trace on the inductive limit with `tr (x * e n) = η * tr x` whenever `x` lies in the algebra on
the first `n ≥ 1` strands, `e n` being the idempotent generator that joins strand `n` to strand
`n + 1`.

-/
structure IsMarkovTrace {q : R} (hq : IsUnit (1 + q)) (η : R)
    (tr : Limit (q - 1) q →ₗ[R] R) : Prop extends IsTrace tr where
  map_mul_idempotent : ∀ (n : ℕ) (x : HeckeAlgebra (q - 1) q (n + 1)),
    tr (toLimit (q - 1) q (n + 1) x *
        toLimit (q - 1) q (n + 2) (idempotent hq (Fin.last n : Fin (n + 1)))) =
      η * tr (toLimit (q - 1) q (n + 1) x)

end Canon.HeckeAlgebra
