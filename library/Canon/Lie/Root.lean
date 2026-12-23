/-
Roots of a Lie algebra with respect to a subalgebra, and bases of simple roots.
-/
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Ideal
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Roots with respect to a subalgebra

Let `L` be a Lie algebra over a field `K` and `H` a Lie subalgebra, in practice a Cartan
subalgebra of a reductive Lie algebra.  A root is a nonzero linear form `α` on `H` that has a
nonzero root vector `x`, with `⁅h, x⁆ = α h • x` for all `h` in `H`.

## Main definitions

* `LieSubalgebra.IsRootOf H I α`: `α` is a root with a root vector in the ideal `I`.
* `LieSubalgebra.IsRootBase H α`: `H` is a Cartan subalgebra and the family `α` is a base (a
  system of simple roots), in characteristic zero.
-/

namespace LieSubalgebra

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

/-- The linear form `α` on the subalgebra `H` is a **root** of the ideal `I` of the Lie algebra
`L` with respect to `H`: it is not zero and it has a nonzero root vector `x` in `I`, that is,
`⁅h, x⁆ = α h • x` for every `h` in `H`.  The roots of `L` itself are those of the ideal `⊤`.

See more: standard textbooks
Convention: roots inside an ideal (`⊤`: all roots of `L`) by common eigenvectors; for a Cartan subalgebra of a semisimple Lie algebra in characteristic zero `H` is toral, so these are the roots; for other `H` this form is the default. -/
def IsRootOf (I : LieIdeal K L) (α : Module.Dual K H) : Prop :=
  α ≠ 0 ∧ ∃ x ∈ I, x ≠ 0 ∧ ∀ h : H, ⁅(h : L), x⁆ = α h • x

/-- The finite family `α` of linear forms on the subalgebra `H` is a **base** of the roots of
the Lie algebra `L` with respect to `H`, that is, a system of simple roots, over a field `K` of
characteristic zero: `H` is a Cartan subalgebra of `L`, each `α i` is a root, the `α i` are
linearly independent, and every root is a combination of them with integer coefficients that
are all nonnegative or all nonpositive.  For a semisimple or a reductive Lie algebra `L` with
`H` split (as over an algebraically closed field) these are the bases of its root system; no
condition is put on `L` or `H` beyond these.

See more: standard textbooks
Convention: characteristic zero. For semisimple `L` with `H` split (any, over an algebraically closed field) a base of the root system, so spanning `H*`; for reductive `L` likewise, spanning the annihilator of the centre (abelian `L`: the empty family); elsewhere the same clauses are the default. -/
def IsRootBase [CharZero K] {ι : Type*} [Fintype ι] (α : ι → Module.Dual K H) : Prop :=
  H.IsCartanSubalgebra ∧ (∀ i, H.IsRootOf ⊤ (α i)) ∧ LinearIndependent K α ∧
    ∀ β, H.IsRootOf ⊤ β →
      ∃ c : ι → ℤ, ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) ∧ β = ∑ i, c i • α i

end LieSubalgebra
