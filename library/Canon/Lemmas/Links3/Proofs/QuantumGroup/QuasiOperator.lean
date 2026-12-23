import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor
import Canon.Lemmas.Links3.Proofs.QuantumGroup.QuasiOperator.Factors
import Canon.Lemmas.Links3.Proofs.QuantumGroup.QuasiOperator.Uniqueness

/-!
# The quasi-R-matrix of two weight representations

Let `q` be an element of a field that is no root of unity.  A proof in the library works with the
operator `Canon.WeightRepresentation.quasiOperator V W` on the tensor product of two weight
representations, a sum of canonical elements of a pairing.  The official quasi-R-matrix is
`QuantumGroup.LusztigRep.quasiR V W w`, a product over the letters of a word `w` of the longest
element, for objects of `Rep_q(G)`.  A finite dimensional object of `Rep_q(G)` is a weight
representation, and on such objects the operator for `V`, `W` is the inverse of the official one for
`W`, `V`.

## Main definitions

* `Published3.Links.QuasiOperator.weightRepresentation`

## Main results

* `Published3.Links.QuasiOperator.quasiOperator_mul_quasiR`, `quasiR_mul_quasiOperator`
-/

noncomputable section

open scoped TensorProduct
open QuantumGroup

namespace Published3.Links.QuasiOperator

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {K : Type u} [Field K] {q : Kˣ}
  (V : LusztigRep G K q) [Module.Finite K V.V]

/-- The weight representation of a finite dimensional object of `Rep_q(G)` over a field. -/
@[reducible]
def weightRepresentation :
    Canon.WeightRepresentation (G.otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)) q where
  space := V.V
  weightSpace := V.weight
  weightSpace_indep := V.iSupIndep_weight
  iSup_weightSpace := V.iSup_weight
  E i := V.ρ (RestrictedUq.E G.latticeDatum K q i 1)
  F i := V.ρ (RestrictedUq.F G.latticeDatum K q i 1)
  E_mem i x v hv := by
    have h := V.E_mem i 1 _ v hv
    rwa [one_smul] at h
  F_mem i x v hv := by
    have h := V.F_mem i 1 _ v hv
    rwa [one_smul] at h
  E_F_self i x v hv := by
    rw [V.rho_E_F_sub_apply i hv, otherQInt_eq]
    rfl
  E_F_ne i j h := by
    rw [← map_mul, ← map_mul, RestrictedUq.E_mul_F_comm _ _ _ h]
  serre_E i j h := by
    have h0 := congrArg V.ρ (RestrictedUq.qSerre_E G.latticeDatum K q h)
    rw [map_qSerre, map_zero] at h0
    simpa [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq] using! h0
  serre_F i j h := by
    have h0 := congrArg V.ρ (RestrictedUq.qSerre_F G.latticeDatum K q h)
    rw [map_qSerre, map_zero] at h0
    simpa [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq] using! h0

/-- The operator `K i` of the weight representation is the action of `K_i`. -/
theorem weightRepresentation_K (i : I) : (weightRepresentation V).K i =
    V.ρ (RestrictedUq.K G.latticeDatum K q (G.latticeDatum.root i)) :=
  (weightRepresentation V).ext_weight fun x v hv => by
    rw [(weightRepresentation V).K_apply i hv, V.K_apply _ x v hv]
    congr 2
    rw [G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast]
    rfl

/-- The inverse of the operator `K i` of the weight representation is the action of `K_i⁻¹`. -/
theorem weightRepresentation_Kinv (i : I) : (weightRepresentation V).Kinv i =
    V.ρ (RestrictedUq.K G.latticeDatum K q (-G.latticeDatum.root i)) :=
  (weightRepresentation V).ext_weight fun x v hv => by
    rw [(weightRepresentation V).Kinv_apply i hv, V.K_apply _ x v hv]
    congr 2
    rw [G.latticeDatum_root, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, smul_eq_mul, zpow_neg,
      zpow_mul, zpow_natCast]
    rfl

/-- **The quasi-R-matrix.**  On finite dimensional objects of `Rep_q(G)` the quasi-R-matrix of the
weight representations `V`, `W` is a left inverse of the official one of `W`, `V`, for every word of
the longest element. -/
theorem quasiOperator_mul_quasiR [DecidableEq I] (W : LusztigRep G K q) [Module.Finite K W.V]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : G.cartan.IsLongestWord w) :
    (weightRepresentation V).quasiOperator (weightRepresentation W) *
      (TensorProduct.comm K W.V V.V).conjAlgEquiv K (LusztigRep.quasiR W V w) = 1 := by
  obtain ⟨M, hM⟩ := exists_pow_eq_zero hq V G.isFiniteType w
  obtain ⟨N, hN⟩ := exists_pow_eq_zero hq W G.isFiniteType w
  have hV := fun r n (h : M + N + 1 ≤ n) => hM r n (by omega)
  have hW := fun r n (h : M + N + 1 ≤ n) => hN r n (by omega)
  have hD := (G.isReductive_otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)).finiteType
  rw [← eq_quasiOperator (weightRepresentation V) (weightRepresentation W) hD
    (fun n hn => hq n hn.ne') (fun i => ?_)
    fun x hx y => wordOperator_apply hq V W G.isFiniteType hw.1 (Nat.succ_pos _) hx y]
  · exact wordOperator_mul_quasiR hq V W G.isFiniteType hw hV hW
  · rw [weightRepresentation_K, weightRepresentation_Kinv]
    exact wordOperator_mul_F hq V W G.isFiniteType hw hV i

/-- The quasi-R-matrix of the weight representations `V`, `W` is also a right inverse of the
official one of `W`, `V`. -/
theorem quasiR_mul_quasiOperator [DecidableEq I] (W : LusztigRep G K q) [Module.Finite K W.V]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : G.cartan.IsLongestWord w) :
    (TensorProduct.comm K W.V V.V).conjAlgEquiv K (LusztigRep.quasiR W V w) *
      (weightRepresentation V).quasiOperator (weightRepresentation W) = 1 :=
  mul_eq_one_comm.1 (quasiOperator_mul_quasiR V W hq hw)

end Published3.Links.QuasiOperator
