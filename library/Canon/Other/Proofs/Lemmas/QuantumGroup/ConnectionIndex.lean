import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.QuantumGroup.ConnectionIndex
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Lemmas on the connection index

In finite type the connection index is the absolute value of the determinant of the Cartan
matrix, and the denominator of the invariant form on weights divides it.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

omit [Fintype I] in
lemma connectionIndex_nsmul_mem (μ : I → ℤ) :
    D.connectionIndex • μ ∈ LinearMap.range D.weightLattice.rootHom :=
  AddSubgroup.nsmul_index_mem (LinearMap.range D.weightLattice.rootHom).toAddSubgroup μ

lemma IsFiniteType.connectionIndex_eq_natAbs_det (h : D.IsFiniteType) :
    open scoped Classical in D.connectionIndex = (Matrix.of D.a).det.natAbs := by
  classical
  set e := LinearEquiv.ofInjective D.weightLattice.rootHom h.rootHom_injective
  set b : Module.Basis I ℤ (LinearMap.range D.weightLattice.rootHom) :=
    Finsupp.basisSingleOne.map e
  rw [connectionIndex, AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ I) _ b, Pi.basisFun_det_apply]
  rw [← Matrix.det_transpose]
  congr 2
  ext i j
  simp only [b, Matrix.transpose_apply, Matrix.of_apply, Module.Basis.map_apply,
    Finsupp.coe_basisSingleOne, e, LinearEquiv.ofInjective_apply, RootDatum.rootHom_single,
    one_smul]
  rfl

lemma IsFiniteType.connectionIndex_pos (h : D.IsFiniteType) : 0 < D.connectionIndex := by
  classical
  rw [h.connectionIndex_eq_natAbs_det, Int.natAbs_pos]
  intro hd
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine hv (Finsupp.equivFunOnFinite.symm.injective.eq_iff.1
    (?_ : _ = Finsupp.equivFunOnFinite.symm 0))
  refine h.rootHom_injective ?_
  rw [show Finsupp.equivFunOnFinite.symm (0 : I → ℤ) = 0 from Finsupp.ext fun _ => rfl, map_zero]
  funext i
  rw [RootDatum.rootHom, linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  simpa [weightLattice, Matrix.mulVec, dotProduct, mul_comm] using congrFun hv0 i

/-- The denominator of the invariant form on weights divides the connection index. -/
lemma IsFiniteType.weightDenominator_dvd_connectionIndex (h : D.IsFiniteType) :
    D.weightDenominator ∣ D.connectionIndex := by
  have hN : ∀ μ ν : I → ℤ, ∃ n : ℤ, (D.connectionIndex : ℚ) * D.weightForm μ ν = n := fun μ ν => by
    obtain ⟨y, hy⟩ := D.connectionIndex_nsmul_mem ν
    obtain ⟨t, ht⟩ : (D.symmetriserGcd : ℤ) ∣ D.weightPairing μ y := by
      rw [weightPairing, linearCombination_apply]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (D.symmetriserGcd_dvd i)) _) _
    rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨0, by simp [weightForm, dotProduct]⟩
    refine ⟨t, ?_⟩
    rw [show (t : ℚ) = D.weightPairing μ y / D.symmetriserGcd by
      rw [ht]; push_cast; rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne')],
      ← h.weightForm_rootHom, hy]
    simp [weightForm, Matrix.mulVec, dotProduct, Finset.mul_sum, div_eq_mul_inv, mul_comm,
      mul_left_comm, mul_assoc]
  by_contra hdvd
  refine (Nat.sInf_le (s := {L : ℕ | 0 < L ∧ ∀ μ ν : I → ℤ, ∃ n : ℤ,
    (L : ℚ) * D.weightForm μ ν = n}) (m := D.connectionIndex % D.weightDenominator)
    ⟨Nat.pos_of_ne_zero fun e => hdvd (Nat.dvd_of_mod_eq_zero e), fun μ ν => ?_⟩).not_gt
    (Nat.mod_lt _ D.weightDenominator_pos)
  obtain ⟨n, hn⟩ := hN μ ν
  obtain ⟨m, hm⟩ := (Nat.sInf_mem (exists_mul_weightForm_eq D)).2 μ ν
  change (D.weightDenominator : ℚ) * _ = m at hm
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.mod_add_div D.connectionIndex D.weightDenominator)
  generalize D.connectionIndex / D.weightDenominator = q at e
  push_cast at e
  refine ⟨n - q * m, ?_⟩
  push_cast
  rw [← hn, ← hm]
  linear_combination D.weightForm μ ν * e

end Canon.CartanDatum

end
