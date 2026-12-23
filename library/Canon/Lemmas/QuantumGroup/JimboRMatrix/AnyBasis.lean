/-
Jimbo's R-matrix on a free module with a basis.
-/
import Canon.QuantumGroup.JimboRMatrix

/-!
# Jimbo's R-matrix in a basis

`QuantumGroup.jimboRMatrix` acts on the square of `k^N`.  On a module with a basis `e`, Jimbo's
R-matrix is given by its values on the tensors `e i ⊗ e j`.  The two operators are conjugate by the
isomorphism that carries `e` to the standard basis numbered backwards.

## Main results

* `QuantumGroup.conj_jimboRMatrix_eq_iff`
-/

open TensorProduct

namespace QuantumGroup

variable {k : Type*} [CommRing k] {N : ℕ} {V : Type*} [AddCommGroup V] [Module k V]

/-- **Jimbo's R-matrix on a module with a basis** `e`: carried to the module by the basis numbered
backwards, `QuantumGroup.jimboRMatrix` is the operator that sends `e i ⊗ e i` to `q e i ⊗ e i`, and
`e i ⊗ e j` to `e j ⊗ e i + (q - q⁻¹) e i ⊗ e j` for `i < j` and to `e j ⊗ e i` for `j < i`. -/
theorem conj_jimboRMatrix_eq_iff (q : kˣ) (e : Module.Basis (Fin N) k V)
    (R : Module.End k (V ⊗[k] V)) :
    (TensorProduct.congr (e.reindex Fin.revPerm).equivFun
      (e.reindex Fin.revPerm).equivFun).symm.conj (jimboRMatrix q N) = R ↔
    ∀ i j, R (e i ⊗ₜ e j) = if i = j then (q : k) • e i ⊗ₜ e j
      else if i < j then e j ⊗ₜ e i + ((q : k) - ((q⁻¹ : kˣ) : k)) • e i ⊗ₜ e j
      else e j ⊗ₜ e i := by
  set φ := (e.reindex Fin.revPerm).equivFun
  have hφ' : ∀ i, φ.symm (Pi.single i.rev 1) = e i := fun i => by simp [φ]
  have hφ : ∀ i, φ (e i) = Pi.basisFun k (Fin N) i.rev := fun i => by
    rw [← hφ', φ.apply_symm_apply, Pi.basisFun_apply]
  have key : ∀ i j, (TensorProduct.congr φ φ).symm.conj (jimboRMatrix q N) (e i ⊗ₜ e j) =
      if i = j then (q : k) • e i ⊗ₜ e j
      else if i < j then e j ⊗ₜ e i + ((q : k) - ((q⁻¹ : kˣ) : k)) • e i ⊗ₜ e j
      else e j ⊗ₜ e i := fun i j => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, TensorProduct.congr_tmul, hφ, hφ,
      ← Module.Basis.tensorProduct_apply, jimboRMatrix, Module.Basis.constr_basis]
    simp only [Fin.rev_inj, Fin.rev_lt_rev]
    split_ifs <;> simp [TensorProduct.congr_symm_tmul, hφ']
  refine ⟨fun h i j => h ▸ key i j, fun h => (e.tensorProduct e).ext fun p => ?_⟩
  rw [Module.Basis.tensorProduct_apply', key, h]

end QuantumGroup
