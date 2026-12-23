import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Other.Proofs.Lemmas.QuantumGroup.LatticeAtOne
import Canon.Published3.QuantumGroup.KWeightSpace

/-!
# Common eigenvectors of the elements `K_i`

The vectors on which every `K_i` acts as `ζ_i ^ μ i`, with `ζ = q ^ L` in `ℚ(q)`, form the official
weight space of the elements `K_i`.
-/

namespace Published3.Links

open _root_.QuantumGroup

variable {I : Type} (C : CartanDatum I) {L : ℕ} {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Canon.LusztigSpecialisation C.toOther (Canon.qVar ^ L)) V]
  [IsScalarTower (RatFunc ℚ) (Canon.LusztigSpecialisation C.toOther (Canon.qVar ^ L)) V]

/-- A vector is a common eigenvector of the `K_i` with the weight `μ` exactly when it lies in the
official weight space of `μ`. -/
theorem isKEigen_iff_mem_kWeightSpace (μ : I → ℤ) (v : V) :
    Canon.LusztigSpecialisation.IsKEigen (D := C.toOther) (L := L) μ v ↔
      v ∈ QuantumGroup.kWeightSpace (RestrictedUq.otherRep C (Canon.qVar ^ L) V) μ := by
  simp only [QuantumGroup.kWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    RestrictedUq.otherRep_apply, RestrictedUq.otherEquiv_K]
  rfl

end Published3.Links
