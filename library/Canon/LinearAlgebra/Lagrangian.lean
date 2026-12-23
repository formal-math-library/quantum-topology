/-
Lagrangian submodules of a module with a bilinear form.
-/
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Lagrangian subspaces

A subspace of a symplectic vector space is totally isotropic when the symplectic form vanishes
on it, and Lagrangian when it is maximal among the totally isotropic subspaces.  The Lagrangian
subspaces of the first homology of a closed oriented surface, for the intersection form, are the
additional structure on surfaces in the topological quantum field theories of Walker and Turaev,
and the Maslov index is an invariant of three Lagrangian subspaces.

## Main definition

* `LinearMap.BilinForm.IsLagrangianB β L`: the submodule `L` is a maximal totally isotropic
  submodule for the bilinear form `β`.
-/

namespace LinearMap.BilinForm

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The submodule `L` is **Lagrangian** for the bilinear form `β`: it is totally isotropic, that
is `β` vanishes on `L`, and it is maximal with this property, that is every totally isotropic
submodule containing `L` is equal to `L`.

In a symplectic vector space of dimension `2n`, with `β` alternating and non-degenerate, these
are the subspaces of dimension `n` on which `β` vanishes, and the subspaces equal to their own
orthogonal.

See more: clay-harmonic-analysis-trace-formula p.327
Convention: stated for any bilinear form on a module over a commutative semiring, a symplectic space being the case of a non-degenerate alternating form on a vector space of finite dimension. -/
def IsLagrangianB (β : LinearMap.BilinForm R V) (L : Submodule R V) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, β a b = 0) ∧
    ∀ L' : Submodule R V, L ≤ L' → (∀ a ∈ L', ∀ b ∈ L', β a b = 0) → L' ≤ L

end LinearMap.BilinForm
