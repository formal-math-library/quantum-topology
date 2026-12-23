/-
The universal R-matrix with its legs exchanged.
-/
import Canon.QuantumGroup.OIntBraiding
import Canon.Lemmas.QuantumGroup.KMatrix.SourceExists

/-!
# The universal R-matrix with its legs exchanged

The proofs on K-matrices work with `R^U₂₁`, for which `R Δ(u) = Δᵒᵖ(u) R` and `flip ∘ R` is the
braiding.

## Main results

* `QuantumGroup.OIntRep.comm_comp_rTensor`: the flip exchanges `f ⊗ 1` and `1 ⊗ f`.
* `QuantumGroup.OIntRep.isKasselRMatrix_kasselRMatrix`: its properties.
* `QuantumGroup.OIntRep.comm_conj_universalRMatrix`: it is `R^U₂₁`.
* `QuantumGroup.OIntRep.braiding_eq_exchange`: the braiding is `flip ∘ R^U₂₁`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

/-- Conjugating an operator on the first factor by the flip gives the operator on the second. -/
theorem comm_comp_rTensor {k V W : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] (f : Module.End k V) (t : W ⊗[k] V) :
    TensorProduct.comm k V W (f.rTensor W (TensorProduct.comm k W V t)) = f.lTensor W t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul w v => simp

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [CharZero k] (s : kˣ) [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- `R^U₂₁` as an element of `𝒰⁽²⁾`. -/
noncomputable def kasselRMatrix : completionTwo C (s ^ C.index) :=
  (exists_comm_conj (universalRMatrix C s)).choose

variable {C s}

/-- Its operators are those of the universal R-matrix between exchanges of the factors. -/
theorem kasselRMatrix_apply (M N : OIntRep C (s ^ C.index)) :
    (kasselRMatrix C s).1 M N = (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ
      (universalRMatrix C s).1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap :=
  (exists_comm_conj (universalRMatrix C s)).choose_spec M N

variable (C s)

/-- It is the R-matrix with its quasi-R-matrix in `U⁺ ⊗ U⁻`. -/
theorem isKasselRMatrix_kasselRMatrix : IsKasselRMatrix (kasselRMatrix C s) := by
  obtain ⟨X, hX, -⟩ := exists_isKasselRMatrix_comm_conj_apply (C := C) (s := s)
  suffices h : kasselRMatrix C s = X from h ▸ hX
  refine Subtype.ext (funext fun M => funext fun N => LinearMap.ext fun t => ?_)
  rw [kasselRMatrix_apply, (hasStandardForm_universalRMatrix C s).apply_eq_comm_conj hX]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm]

variable {C s}

/-- The exchange of the universal R-matrix, in the form of a family. -/
theorem comm_conj_universalRMatrix :
    (fun M N => (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ
        (universalRMatrix C s).1 N M ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap :
      ∀ M N : OIntRep C (s ^ C.index), Module.End k (M.V ⊗[k] N.V)) = (kasselRMatrix C s).1 :=
  funext fun M => funext fun N => (kasselRMatrix_apply M N).symm

/-- The braiding is `R^U₂₁` followed by the exchange of the factors. -/
theorem braiding_eq_exchange (M N : OIntRep C (s ^ C.index)) :
    braiding M N = exchange (kasselRMatrix C s) M N := by
  refine TensorProduct.ext' fun v w => ?_
  simp only [exchange, LinearMap.comp_apply, LinearEquiv.coe_coe, kasselRMatrix_apply]
  rw [TensorProduct.comm_comm]
  rfl

end QuantumGroup.OIntRep
