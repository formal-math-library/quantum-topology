/-
Existence and uniqueness of the universal R-matrix in the completion over `O_int`.
-/
import Canon.QuantumGroup.UniversalRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.SourceForm

/-!
# The universal R-matrix `Θ κ⁻¹` exists and is unique

The exchange of the legs carries the R-matrix with its quasi-R-matrix in `U⁺ ⊗ U⁻` to `Θ κ⁻¹`, so
existence and uniqueness transfer.

## Main results

* `QuantumGroup.OIntRep.exists_quasiR_kappaInv`: an element of the form `Θ κ⁻¹` exists.
* `QuantumGroup.OIntRep.HasStandardForm.eq`: there is only one.
* `QuantumGroup.OIntRep.HasStandardForm.isUniversalRMatrix`: it is a universal R-matrix.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [CharZero k] (s : kˣ) [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- An element of `𝒰⁽²⁾` of the form `Θ κ⁻¹` exists. -/
theorem exists_quasiR_kappaInv : ∃ R : completionTwo C (s ^ C.index), HasStandardForm R := by
  obtain ⟨X, -, hval⟩ := exists_isKasselRMatrix_comm_conj_apply (C := C) (s := s)
  obtain ⟨Y, hY⟩ := exists_comm_conj X
  refine ⟨Y, Uq.quasiFamily (s ^ C.index) C, Uq.isQuasiRMatrix_quasiFamily Fact.out Fact.out,
    fun M N x y v hv w hw => ⟨(hval M N x y v hv w hw).1, ?_⟩⟩
  rw [hY]
  exact (hval M N x y v hv w hw).2

variable {C s}

/-- An element of the form `Θ κ⁻¹` is the exchange of the legs of the R-matrix in the other
order. -/
theorem HasStandardForm.apply_eq_comm_conj {R X : completionTwo C (s ^ C.index)}
    (hR : HasStandardForm R) (hX : IsKasselRMatrix X) (M N : OIntRep C (s ^ C.index)) :
    R.1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ X.1 N M ∘ₗ
      (TensorProduct.comm k M.V N.V).toLinearMap := by
  obtain ⟨Θ, hΘ, h⟩ := hR
  exact hX.eq_comm_conj hΘ (fun M N x y v hv w hw => (h M N x y v hv w hw).2) M N

/-- Two elements of the form `Θ κ⁻¹` are equal. -/
theorem HasStandardForm.eq {R R' : completionTwo C (s ^ C.index)}
    (hR : HasStandardForm R) (hR' : HasStandardForm R') : R = R' := by
  obtain ⟨X, hX, -⟩ := exists_isKasselRMatrix_comm_conj_apply (C := C) (s := s)
  exact Subtype.ext (funext fun M => funext fun N =>
    (hR.apply_eq_comm_conj hX M N).trans (hR'.apply_eq_comm_conj hX M N).symm)

/-- An element of the form `Θ κ⁻¹` is a universal R-matrix. -/
theorem HasStandardForm.isUniversalRMatrix {R : completionTwo C (s ^ C.index)}
    (hR : HasStandardForm R) : IsUniversalRMatrix R := by
  obtain ⟨X, hX, -⟩ := exists_isKasselRMatrix_comm_conj_apply (C := C) (s := s)
  have hY := fun M N => hR.apply_eq_comm_conj hX M N
  exact ⟨isUnit_comm_conj hX.1 hY, fun M N u => hX.2.1.mul_comm_conj hY M N u,
    fun M N P => ⟨hX.2.2.1.legs_left hY M N P, hX.2.2.1.legs_right hY M N P⟩, hR⟩

end QuantumGroup.OIntRep
