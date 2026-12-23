/-
Tori and maximal tori of complex linear algebraic groups.
-/
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Canon.LinearAlgebraicGroup.Basic

/-!
# Maximal tori of complex linear algebraic groups

A torus in the group `GL n ℂ` is a subgroup that is closed and connected in the Zariski topology
and can be conjugated into the diagonal matrices.  A maximal torus of a subgroup `G` is a torus
in `G` that is contained in no larger torus in `G`.

## Main definitions

* `LinearAlgebraicGroup.IsMaximalTorus G T`: `T` is a maximal torus of `G`.
-/

open scoped Topology

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The subgroup `T` of `GL n ℂ` is a torus: it is closed and connected in the Zariski topology
and diagonalisable, that is, some invertible matrix `P` conjugates every element of `T` to a
diagonal matrix. -/
def IsTorus (T : Subgroup (GL n ℂ)) : Prop :=
  IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)) ∧
    @IsConnected _ (zariskiTopology n ℂ) (T : Set (GL n ℂ)) ∧
      ∃ P : GL n ℂ, ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag

/-- The subgroup `T` is a **maximal torus** of the subgroup `G` of `GL n ℂ`: it is a torus
contained in `G`, and every torus contained in `G` that contains `T` is equal to `T`.  Here a
torus is a subgroup of `GL n ℂ` that is closed and connected in the Zariski topology and
diagonalisable: some invertible matrix conjugates all its elements to diagonal matrices.

See more: standard textbooks -/
def IsMaximalTorus (G T : Subgroup (GL n ℂ)) : Prop :=
  IsTorus T ∧ T ≤ G ∧ ∀ T' : Subgroup (GL n ℂ), IsTorus T' → T' ≤ G → T ≤ T' → T' = T

end LinearAlgebraicGroup
