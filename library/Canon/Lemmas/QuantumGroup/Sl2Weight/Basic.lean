import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Weight representations of quantum `sl₂` by matrices: definitions

A weight representation of quantum `sl₂` is given here by two square matrices `E`, `F` over a
field, indexed by a finite type with a weight function `wt` with integer values: the operator
`K` is the diagonal matrix with the entries `v ^ wt a`, and `E`, `F`, `K`, `K⁻¹` satisfy the
relations `QuantumGroup.Sl2RMatrix.Rel` of quantum `sl₂`, for a parameter `v` that is not a root
of unity.  The tensor powers of the Weyl modules are of this kind.

## Main definitions

* `QuantumGroup.Sl2Weight.kMat v wt`: the diagonal matrix `K`.
* `QuantumGroup.Sl2Weight.weightSpace 𝕜 wt μ`: the vectors of weight `μ`.
* `QuantumGroup.Sl2Weight.hwSpace wt E μ`: the highest weight vectors of weight `μ`.
* `QuantumGroup.Sl2Weight.casimir v d wt E F`: the quantum Casimir operator, and
  `QuantumGroup.Sl2Weight.casimirValue v d l`, its value on highest weight vectors of weight `l`.
* `QuantumGroup.Sl2Weight.IsRep v d wt E F`: the matrices form a weight representation.
-/

namespace QuantumGroup.Sl2Weight

open QuantumGroup.Sl2RMatrix

variable {𝕜 : Type*} [Field 𝕜] {I : Type*} [Fintype I] [DecidableEq I]

/-- The operator `K` of a weight function: the diagonal matrix with the entries `v ^ wt a`. -/
def kMat (v : 𝕜ˣ) (wt : I → ℤ) : Matrix I I 𝕜 :=
  Matrix.diagonal fun a => ((v ^ wt a : 𝕜ˣ) : 𝕜)

/-- The vectors of weight `μ`: those supported on the indices of weight `μ`. -/
def weightSpace (𝕜 : Type*) [Field 𝕜] (wt : I → ℤ) (μ : ℤ) : Submodule 𝕜 (I → 𝕜) where
  carrier := {x | ∀ a, wt a ≠ μ → x a = 0}
  add_mem' := fun {x y} hx hy a ha => by rw [Pi.add_apply, hx a ha, hy a ha, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx a ha => by rw [Pi.smul_apply, hx a ha, smul_zero]

/-- The highest weight vectors of weight `μ`: the vectors of weight `μ` killed by `E`. -/
def hwSpace (wt : I → ℤ) (E : Matrix I I 𝕜) (μ : ℤ) : Submodule 𝕜 (I → 𝕜) :=
  weightSpace 𝕜 wt μ ⊓ LinearMap.ker E.mulVecLin

/-- The quantum Casimir operator `F E + (v K + v⁻¹ K⁻¹) / (v - v⁻¹)²`, with `d` for
`1 / (v - v⁻¹)`. -/
def casimir (v : 𝕜ˣ) (d : 𝕜) (wt : I → ℤ) (E F : Matrix I I 𝕜) : Matrix I I 𝕜 :=
  F * E + d ^ 2 • ((v : 𝕜) • kMat v wt + ((v⁻¹ : 𝕜ˣ) : 𝕜) • kMat v⁻¹ wt)

/-- The value `(v ^ (l + 1) + v ^ (-(l + 1))) / (v - v⁻¹)²` of the Casimir operator on a highest
weight vector of weight `l`. -/
def casimirValue (v : 𝕜ˣ) (d : 𝕜) (l : ℤ) : 𝕜 :=
  d ^ 2 * (((v ^ (l + 1) : 𝕜ˣ) : 𝕜) + ((v ^ (-(l + 1)) : 𝕜ˣ) : 𝕜))

/-- A weight representation of quantum `sl₂` at a parameter `v` that is not a root of unity:
matrices `E`, `F` that satisfy the relations of quantum `sl₂` with `K` the diagonal matrix of
the weights; `d` is the inverse of `v - v⁻¹`. -/
structure IsRep (v : 𝕜ˣ) (d : 𝕜) (wt : I → ℤ) (E F : Matrix I I 𝕜) : Prop where
  /-- The relations of quantum `sl₂`. -/
  rel : Rel v d E F (kMat v wt) (kMat v⁻¹ wt)
  /-- The parameter is not a root of unity. -/
  generic : ∀ a : ℤ, v ^ a = 1 → a = 0
  /-- The scalar `d` is the inverse of `v - v⁻¹`. -/
  inv : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1

end QuantumGroup.Sl2Weight
