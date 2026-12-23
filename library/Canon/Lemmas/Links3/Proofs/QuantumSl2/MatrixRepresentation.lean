import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.Sl2Weight.Basic
import Canon.Published3.QuantumSl2.WeightPower

/-!
# Weight representations of quantum `sl₂` by matrices

Some proofs describe a representation of quantum `sl₂`, at a parameter `v` that is not a root of
unity, by two matrices `E` and `F` and the weights of the basis vectors, with `K` the diagonal
matrix of the powers `v ^ wt a`. These are the official weight modules in a weight basis, and the
diagonal matrix is the official power of the Cartan element.

## Main results

* `Published3.Links.MatrixRepresentation.kMat_eq_weightPower`
* `Published3.Links.MatrixRepresentation.isRep_iff`
-/

open QuantumGroup QuantumGroup.Sl2Weight QuantumSl2

namespace Published3.Links.MatrixRepresentation

variable {𝕜 : Type*} [Field 𝕜]

/-- The diagonal matrix of the weights of a weight module, for a unit `u`, is the operator
`u ^ H`. -/
theorem kMat_eq_weightPower {q : 𝕜ˣ} (X : WeightModuleB q) (u : 𝕜ˣ) :
    kMat u X.wt = QuantumSl2.weightPower X u :=
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {v : 𝕜ˣ} {d : 𝕜} {wt : I → ℤ}
  {E F : Matrix I I 𝕜}

/-- A matrix has the commutation relation of a shift of weights by `a` with the diagonal matrix of
the weights exactly when its entries shift the weights by `a`. -/
theorem kMat_mul_eq_iff (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) (M : Matrix I I 𝕜) (a : ℤ) :
    kMat v wt * M = ((v ^ a : 𝕜ˣ) : 𝕜) • (M * kMat v wt) ↔
      ∀ i j, M i j ≠ 0 → wt i = wt j + a := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [kMat, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
    mul_comm (M i j), ← mul_assoc, ← Units.val_mul, ← zpow_add, ← sub_eq_zero, ← sub_mul,
    mul_eq_zero, sub_eq_zero, Units.val_inj, or_comm, or_iff_not_imp_left]
  refine imp_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h, add_comm]⟩
  have := hv (wt i - (a + wt j)) (by rw [zpow_sub, h, mul_inv_cancel])
  omega

omit [Fintype I] in
/-- The diagonal matrix of the quantum integers of the weights. -/
theorem smul_kMat_sub_kMat (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1) :
    d • (kMat v wt - kMat v⁻¹ wt) = Matrix.diagonal fun i => qInt v (wt i) := by
  rw [kMat, kMat, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  have h := sub_inv_mul_qInt v (wt i)
  rw [Pi.smul_apply, smul_eq_mul, inv_zpow', ← h, ← mul_assoc, hd, one_mul]

/-- The relations of quantum `sl₂` for the diagonal matrix of the weights are those of a weight
module. -/
theorem rel_iff (hv : ∀ a : ℤ, v ^ a = 1 → a = 0)
    (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1) :
    Sl2RMatrix.Rel v d E F (kMat v wt) (kMat v⁻¹ wt) ↔
      (∀ i j, E i j ≠ 0 → wt i = wt j + 2) ∧ (∀ i j, F i j ≠ 0 → wt i = wt j - 2) ∧
        E * F - F * E = Matrix.diagonal fun i => qInt v (wt i) := by
  have h2 : (v : 𝕜) ^ 2 = ((v ^ (2 : ℤ) : 𝕜ˣ) : 𝕜) := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]
  have h3 : ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ 2 = ((v ^ (-2 : ℤ) : 𝕜ˣ) : 𝕜) := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]
  have hK (u : 𝕜ˣ) : kMat u wt * kMat u⁻¹ wt = 1 := by
    rw [kMat, kMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rw [inv_zpow, Units.mul_inv]
  refine ⟨fun h => ⟨(kMat_mul_eq_iff hv E 2).1 (h2 ▸ h.K_mul_E), (kMat_mul_eq_iff hv F (-2)).1
    (h3 ▸ h.K_mul_F), h.comm.trans (smul_kMat_sub_kMat hd)⟩, fun h => ⟨hK v, ?_, ?_, ?_, ?_⟩⟩
  · exact (congrArg (kMat v⁻¹ wt * kMat · wt) (inv_inv v).symm).trans (hK v⁻¹)
  · exact h2 ▸ (kMat_mul_eq_iff hv E 2).2 h.1
  · exact h3 ▸ (kMat_mul_eq_iff hv F (-2)).2 h.2.1
  · exact h.2.2.trans (smul_kMat_sub_kMat hd).symm

/-- **Weight representations by matrices.** Matrices `E`, `F` and weights form a weight
representation of quantum `sl₂` in the sense of `QuantumGroup.Sl2Weight.IsRep` exactly when `v` is
not a root of unity, `d` is the inverse of `v - v⁻¹`, and they are the matrices and the weights of
an official weight module, up to the names of the basis vectors. -/
theorem isRep_iff : IsRep v d wt E F ↔ (∀ a : ℤ, v ^ a = 1 → a = 0) ∧
    d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1 ∧ ∃ (X : WeightModuleB v) (e : X.ι ≃ I),
      X.wt = wt ∘ e ∧ X.E = E.submatrix e e ∧ X.F = F.submatrix e e := by
  have hcomm {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ I) :
      E.submatrix e e * F.submatrix e e - F.submatrix e e * E.submatrix e e =
        (Matrix.diagonal fun i => qInt v ((wt ∘ e) i)) ↔
      E * F - F * E = Matrix.diagonal fun i => qInt v (wt i) := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← (Matrix.reindex e.symm
      e.symm).injective.eq_iff (a := E * F - F * E), Matrix.reindex_apply, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.submatrix_diagonal_equiv]
    rfl
  constructor
  · intro h
    obtain ⟨hE, hF, hEF⟩ := (rel_iff h.generic h.inv).1 h.rel
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    exact ⟨h.generic, h.inv, ⟨Fin (Fintype.card I), wt ∘ e, E.submatrix e e, F.submatrix e e,
      fun i j => hE (e i) (e j), fun i j => hF (e i) (e j), (hcomm e).2 hEF⟩, e, rfl, rfl, rfl⟩
  · rintro ⟨hv, hd, X, e, hw, hE, hF⟩
    refine ⟨(rel_iff hv hd).2 ⟨fun i j h => ?_, fun i j h => ?_, (hcomm e).1 ?_⟩, hv, hd⟩
    · have := X.E_wt (e.symm i) (e.symm j) (by rw [hE]; simpa using h)
      simpa [hw] using this
    · have := X.F_wt (e.symm i) (e.symm j) (by rw [hF]; simpa using h)
      simpa [hw] using this
    · rw [← hE, ← hF, ← hw]
      exact X.comm

end Published3.Links.MatrixRepresentation
