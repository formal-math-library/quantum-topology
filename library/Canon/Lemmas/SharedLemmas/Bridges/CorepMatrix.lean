import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepFrames
import Canon.QuantumGroup.Woronowicz

/-!
# Two definitions of a unitary corepresentation matrix

`FreeOrth.IsCorepMat G v` is stated for the comultiplication of a compact matrix quantum group `G`
with a unitary fundamental matrix, and for matrices over any finite index type.
`CompactMatrixQuantumGroup.IsUnitaryCorepMatrix Δ v` is stated for any comultiplication `Δ`, and
for matrices indexed by `Fin m`.  They agree where both are defined, and a matrix over another index
type satisfies the first condition exactly when it satisfies the second one after numbering the
indices.

## Main results

* `SharedLemmas.isCorepMat_iff_isUnitaryCorepMatrix`: the two conditions on a matrix indexed by
  `Fin m` are equivalent.
* `SharedLemmas.isCorepMat_iff_isUnitaryCorepMatrix_submatrix`: the case of another index type.
* `SharedLemmas.isUnitaryCorepMatrix_iff_isCorepMat`: the official condition for the comultiplication
  of a compact matrix quantum group in Woronowicz's sense whose matrix is unitary.
-/

universe u

namespace SharedLemmas

open CompactMatrixQuantumGroup FreeOrth

variable {n m : ℕ}

/-- **A matrix indexed by `Fin m` is a corepresentation matrix in one sense exactly when it is one
in the other.** -/
theorem isCorepMat_iff_isUnitaryCorepMatrix {G : CompactMatrixQuantumGroup.{u} n}
    {v : Matrix (Fin m) (Fin m) G.carrier} :
    IsCorepMat G v ↔ IsUnitaryCorepMatrix G.comul v :=
  ⟨fun h => ⟨h.unitary, h.comul_apply⟩, fun h => .of_comul h.mem_unitary h.comul_apply⟩

/-- **A matrix over any finite index type is a corepresentation matrix exactly when it is one after
numbering the indices, in whatever order.** -/
theorem isCorepMat_iff_isUnitaryCorepMatrix_submatrix {G : CompactMatrixQuantumGroup.{u} n}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Matrix ι ι G.carrier} (e : Fin m ≃ ι) :
    IsCorepMat G v ↔ IsUnitaryCorepMatrix G.comul (v.submatrix e e) := by
  rw [← isCorepMat_iff_isUnitaryCorepMatrix]
  refine ⟨fun h => h.submatrix e, fun h => ?_⟩
  simpa using h.submatrix e.symm

/-- The quantum group with a unitary fundamental matrix that Woronowicz's conditions on `(A, Δ, u)`
give when `u` is unitary. -/
@[reducible]
def ofWoronowicz {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {u : Matrix (Fin n) (Fin n) A} (h : IsCompactMatrixQuantumGroup Δ u)
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A)) : CompactMatrixQuantumGroup.{u} n where
  carrier := A
  nontrivial := h.nontrivial
  fund := u
  fund_mem_unitary := hu
  isUnit_transpose := h.isUnit_transpose
  dense_adjoin := h.dense_adjoin
  comul := Δ
  comul_fund := h.comul_apply

/-- **Every comultiplication of Woronowicz's definition with a unitary matrix is covered**: for the
quantum group which it makes, the official condition is the old one. -/
theorem isUnitaryCorepMatrix_iff_isCorepMat {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (h : IsCompactMatrixQuantumGroup Δ u) (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    {v : Matrix (Fin m) (Fin m) A} :
    IsUnitaryCorepMatrix Δ v ↔ IsCorepMat (ofWoronowicz h hu) v :=
  (isCorepMat_iff_isUnitaryCorepMatrix (G := ofWoronowicz h hu)).symm

end SharedLemmas
