import Canon.Lemmas.QuantumGroup.Sl2Weight.Basic
import Canon.Published3.QuantumSl2.Casimir

/-!
# The quantum Casimir element on a representation by matrices

Some proofs describe a representation of quantum `sl₂`, at a parameter `v` that is not a root of
unity, by matrices `E`, `F` and the weights of the basis vectors, and write `d` for the inverse of
`v - v⁻¹`.  By `Published3.Links.MatrixRepresentation.isRep_iff` these are the official weight
modules, up to the names of the basis vectors.  The Casimir operator of the proofs and its value on
highest weight vectors are the official ones.

## Main results

* `Published3.Links.Casimir.casimirValue_eq`: the scalars.
* `Published3.Links.Casimir.submatrix_casimir`: the operators.
-/

open QuantumGroup
open QuantumSl2 (WeightModuleB)

namespace Published3.Links.Casimir

variable {𝕜 : Type*} [Field 𝕜] {v : 𝕜ˣ} {d : 𝕜}

/-- **The scalar of the Casimir element** on vectors of highest weight `l`, with `d` for the inverse
of `v - v⁻¹`, is the official one. -/
theorem casimirValue_eq (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1) (l : ℤ) :
    Sl2Weight.casimirValue v d l = QuantumSl2.casimirValue v l := by
  rw [Sl2Weight.casimirValue, QuantumSl2.casimirValue, eq_inv_of_mul_eq_one_left hd, neg_add',
    Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, inv_pow,
    div_eq_inv_mul]

/-- **The Casimir operator** of a weight module, with `d` for the inverse of `v - v⁻¹`, is the
official one: if the matrices `E`, `F` and the weights `wt` are those of the official weight module
`X`, up to the names of the basis vectors, then the two Casimir operators have the same matrix. -/
theorem submatrix_casimir (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1) {I : Type*} [Fintype I]
    [DecidableEq I] {wt : I → ℤ} {E F : Matrix I I 𝕜} (X : WeightModuleB v) (e : X.ι ≃ I)
    (hw : X.wt = wt ∘ e) (hE : X.E = E.submatrix e e) (hF : X.F = F.submatrix e e) :
    (Sl2Weight.casimir v d wt E F).submatrix e e = QuantumSl2.casimir X := by
  have hK (u : 𝕜ˣ) : (Sl2Weight.kMat u wt).submatrix e e =
      Matrix.diagonal fun i => ((u ^ X.wt i : 𝕜ˣ) : 𝕜) := by
    rw [Sl2Weight.kMat, Matrix.submatrix_diagonal_equiv, hw]
    rfl
  have hKinv : X.Kinv = Matrix.diagonal fun i => ((v⁻¹ ^ X.wt i : 𝕜ˣ) : 𝕜) := by
    simp only [inv_zpow']
    rfl
  rw [QuantumSl2.casimir, hE, hF, Matrix.submatrix_mul_equiv, hKinv, ← hK, WeightModuleB.K, ← hK,
    Sl2Weight.casimir, eq_inv_of_mul_eq_one_left hd, Units.val_inv_eq_inv_val, inv_pow]
  rfl

end Published3.Links.Casimir
