/-
Functions on the charts of a projective scheme, and lattices of homomorphisms.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Functions on charts and lattices of homomorphisms

The field `K` is the function field of a projective scheme over `R` with the homogeneous coordinates
`x i`, and vector spaces over `K` are the generic fibres of its bundles.

## Main definitions

* `StatementNotions.GenusOne.chartRing`: the functions on the chart `x i ≠ 0`.
* `StatementNotions.GenusOne.homLattice`: the maps that bring one lattice into another.
-/

namespace StatementNotions.GenusOne

variable (R : Type*) {K V W B ι : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The functions on the chart `x i ≠ 0`. -/
def chartRing (x : ι → K) (i : ι) : Subalgebra R K :=
  Algebra.adjoin R (Set.range fun j => x j / x i)

variable {R} [AddCommGroup V] [Module R V] [Module K V] [AddCommGroup W] [Module K W] [Ring B]
  [Module B W] [SMulCommClass K B W]

variable (K) in
/-- The linear maps that bring the lattice `Q` into the lattice `P`. -/
def homLattice (Q : Submodule R V) (P : Submodule B W) : Submodule B (V →ₗ[K] W) where
  carrier := {φ | ∀ v ∈ Q, φ v ∈ P}
  add_mem' hφ hψ v hv := P.add_mem (hφ v hv) (hψ v hv)
  zero_mem' _ _ := P.zero_mem
  smul_mem' b _ hφ v hv := P.smul_mem b (hφ v hv)

end StatementNotions.GenusOne
