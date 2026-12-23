/-
Complex linear algebraic groups as groups of invertible matrices: regular functions, the Zariski
topology and reductive groups.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Nilpotent.Defs
import Canon.AlgebraicSet.Zariski

/-!
# Complex linear algebraic groups

A linear algebraic group over the complex numbers is used here as a subgroup `G` of the group
`GL n ℂ` of invertible matrices that is closed in the Zariski topology.  The regular functions on
`GL n K`, for an infinite field `K`, are the polynomials in the matrix entries and the inverse of
the determinant; the Zariski topology is the one whose closed sets are their common zero sets.

## Main definitions

* `LinearAlgebraicGroup.regularFunctions n K`: the algebra of regular functions on `GL n K`.
* `LinearAlgebraicGroup.zariskiTopology n K`: the Zariski topology on `GL n K`.
* `LinearAlgebraicGroup.IsReductive G`: `G` is a reductive group.
-/

open scoped Topology

namespace LinearAlgebraicGroup

section Field

variable (n : Type*) [Fintype n] [DecidableEq n] (K : Type*) [Field K]

/-- The algebra of regular functions on the group `GL n K` of invertible matrices over an infinite
field `K`: the functions on `GL n K` generated, as an algebra over `K`, by the matrix entries
`g ↦ g i j` and the inverse of the determinant `g ↦ (det g)⁻¹`.  As the field is infinite, a
polynomial in the entries is determined by its values on `GL n K`, and this algebra is the
coordinate ring `K[x_ij, 1/det]` of the group.

See more: standard textbooks -/
def regularFunctions [Infinite K] : Subalgebra K (GL n K → K) :=
  Algebra.adjoin K
    (Set.range (fun (p : n × n) (g : GL n K) => (g : Matrix n n K) p.1 p.2) ∪
      {fun g : GL n K => ((g : Matrix n n K).det)⁻¹})

/-- The Zariski topology on the group `GL n K` of invertible matrices over an infinite field: a
set is closed exactly when it is the set of common zeros of a set of regular functions.

See more: standard textbooks -/
@[instance_reducible]
def zariskiTopology [Infinite K] : TopologicalSpace (GL n K) :=
  AlgebraicSet.zariskiTopology (regularFunctions n K)

end Field

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The subgroup `G` of `GL n ℂ` is a **reductive group**: it is closed in the Zariski topology,
and its unipotent radical is trivial, that is, every subgroup of `G` that is normalised by `G`,
Zariski closed, connected in the Zariski topology and consists of unipotent matrices (matrices `u`
with `u - 1` nilpotent) is the trivial subgroup.

See more: standard textbooks -/
def IsReductive (G : Subgroup (GL n ℂ)) : Prop :=
  IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)) ∧
    ∀ N : Subgroup (GL n ℂ), N ≤ G → (∀ g ∈ G, ∀ u ∈ N, g * u * g⁻¹ ∈ N) →
      IsClosed[zariskiTopology n ℂ] (N : Set (GL n ℂ)) →
        @IsConnected _ (zariskiTopology n ℂ) (N : Set (GL n ℂ)) →
          (∀ u ∈ N, IsNilpotent ((u : Matrix n n ℂ) - 1)) → N = ⊥

end LinearAlgebraicGroup
