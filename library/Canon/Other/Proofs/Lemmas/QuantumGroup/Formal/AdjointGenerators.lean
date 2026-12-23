import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointLeg
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistTriangular

/-!
# The adjoint action of the generators on `U_√ℏ`

The adjoint action of a generator of `U_ℏ` on `U_√ℏ` is a combination of multiplications. As
`K_i K_{-2ρ}` commutes with `E_i` and `F_i`, the quantum traces are invariant under it.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.rootExtend_adjoint_E`, `rootExtend_adjoint_F`: the
  actions of `E_i` and `F_i`.
* `Canon.FormalQuantumGroup.IsStandardData.commute_K_generators`: `K_i K_{-2ρ}` commutes with
  `E_i` and `F_i`.
* `Canon.FormalQuantumGroup.IsStandardData.rootTrace_rootExtend_adjoint`: the quantum traces are
  invariant under the adjoint action of the generators.
-/

open PowerSeries Finsupp

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*}

section Action

variable [CommRing k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The image of `K γ` in `U_√ℏ` is invertible. -/
theorem rootLeg_K_mul_neg (γ : I →₀ ℤ) :
    rootLeg D.a d (0 : Fin 1) (K D.a d γ) * rootLeg D.a d 0 (K D.a d (-γ)) = 1 := by
  rw [← map_mul, K_mul_K, add_neg_cancel, K_zero_eq_one, map_one]

namespace IsStandardData

variable (h : IsStandardData D d w) (i : I) (x : RootPower D.a d 1)

omit [Fintype I] [DecidableEq I] in
/-- The extended adjoint action of a product. -/
theorem rootExtend_adjoint_mul (a b : FormalQuantumGroup D.a d) :
    rootExtend (h.adjoint (a * b)) x = rootExtend (h.adjoint a) (rootExtend (h.adjoint b) x) := by
  refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := rootExtend (h.adjoint a) ∘ₗ
    rootExtend (h.adjoint b)) fun u ↦ ?_) x
  rw [LinearMap.comp_apply, rootExtend_rootLeg, rootExtend_rootLeg, rootExtend_rootLeg, map_mul,
    Module.End.mul_apply]

omit [Fintype I] [DecidableEq I] in
/-- `H_i ▷ x = H_i x - x H_i`. -/
theorem rootExtend_adjoint_H :
    rootExtend (h.adjoint (H D.a d i)) x =
      rootLeg D.a d 0 (H D.a d i) * x - x * rootLeg D.a d 0 (H D.a d i) := by
  refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := LinearMap.mulLeft (PowerSeries k)
    (rootLeg D.a d 0 (H D.a d i)) - LinearMap.mulRight (PowerSeries k)
    (rootLeg D.a d 0 (H D.a d i))) fun u ↦ ?_) x
  rw [rootExtend_rootLeg, h.adjoint_H, map_sub, map_mul, map_mul, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

/-- `E_i ▷ x = E_i x - K_i x K_i⁻¹ E_i`. -/
theorem rootExtend_adjoint_E :
    rootExtend (h.adjoint (E D.a d i)) x = rootLeg D.a d 0 (E D.a d i) * x -
      rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))) * x *
        rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ)) * E D.a d i) := by
  refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := LinearMap.mulLeft (PowerSeries k)
    (rootLeg D.a d 0 (E D.a d i)) - LinearMap.mulRight (PowerSeries k)
    (rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ)) * E D.a d i)) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ)))))
    fun u ↦ ?_) x
  rw [rootExtend_rootLeg, h.adjoint_E, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    show (h.antipode (E D.a d i)).unop = _ from antipodeHom_E _ _ i, ← Finsupp.single_neg,
    K_single_one, K_single_neg_one]
  simp only [mul_neg, map_add, map_neg, map_mul, sub_eq_add_neg]

/-- `F_i ▷ x = F_i x K_i - x F_i K_i`. -/
theorem rootExtend_adjoint_F :
    rootExtend (h.adjoint (F D.a d i)) x =
      rootLeg D.a d 0 (F D.a d i) * x * rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))) -
        x * rootLeg D.a d 0 (F D.a d i * K D.a d (single i (1 : ℤ))) := by
  refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := LinearMap.mulRight (PowerSeries k)
    (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ)))) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d 0 (F D.a d i)) -
    LinearMap.mulRight (PowerSeries k) (rootLeg D.a d 0 (F D.a d i * K D.a d (single i (1 : ℤ)))))
    fun u ↦ ?_) x
  rw [rootExtend_rootLeg, h.adjoint_F, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
    show (h.antipode (F D.a d i)).unop = _ from antipodeHom_F _ _ i, K_single_one]
  simp only [mul_neg, map_add, map_neg, map_mul, sub_eq_add_neg]

/-- `K_i^{±1} ▷ x = K_i^{±1} x K_i^{∓1}`. -/
theorem rootExtend_adjoint_K :
    rootExtend (h.adjoint (K D.a d (single i (1 : ℤ)))) x =
      rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))) * x *
        rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ))) ∧
      rootExtend (h.adjoint (K D.a d (-single i (1 : ℤ)))) x =
        rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ))) * x *
          rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))) := by
  constructor
  · refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := LinearMap.mulRight (PowerSeries k)
      (rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ)))) ∘ₗ LinearMap.mulLeft (PowerSeries k)
      (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ))))) fun u ↦ ?_) x
    rw [rootExtend_rootLeg, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← map_mul, ← map_mul, ← Finsupp.single_neg, K_single_one,
      K_single_neg_one, (h.adjoint_kSeries i u).1]
  · refine LinearMap.congr_fun (rootLeg_linearMap_ext (L' := LinearMap.mulRight (PowerSeries k)
      (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ)))) ∘ₗ LinearMap.mulLeft (PowerSeries k)
      (rootLeg D.a d 0 (K D.a d (-single i (1 : ℤ))))) fun u ↦ ?_) x
    rw [rootExtend_rootLeg, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← map_mul, ← map_mul, ← Finsupp.single_neg, K_single_one,
      K_single_neg_one, (h.adjoint_kSeries i u).2]

include h in
/-- `K γ` commutes with `E_i` and `F_i` if `γ` is orthogonal to `α_i`. -/
theorem commute_K_of_form_eq_zero (γ : I →₀ ℤ) (hγ : D.form γ (single i (1 : ℤ)) = 0) :
    Commute (K D.a d γ) (E D.a d i) ∧ Commute (K D.a d γ) (F D.a d i) := by
  constructor
  · rw [Commute, SemiconjBy, K_mul_E h.coe_scaling, hγ, zpow_zero, Units.val_one, one_smul]
  · rw [Commute, SemiconjBy, K_mul_F h.coe_scaling, hγ, neg_zero, zpow_zero, Units.val_one,
      one_smul]

end IsStandardData

end Action

section Trace

variable [Field k] [CharZero k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ} {w : List I}

namespace IsStandardData

variable (h : IsStandardData D d w) (i : I)

omit [CharZero k] in
include h in
/-- `K_i K_{-2ρ}` and its inverse commute with `E_i` and `F_i`. -/
theorem commute_K_generators (e : ℤ) :
    Commute (K D.a d (e • (single i (1 : ℤ) - ∑ r, D.wordRoot w r))) (E D.a d i) ∧
      Commute (K D.a d (e • (single i (1 : ℤ) - ∑ r, D.wordRoot w r))) (F D.a d i) := by
  refine h.commute_K_of_form_eq_zero i _ ?_
  rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, form_sum_wordRoot h,
    D.weightPairing_single, CartanDatum.form_single, CartanDatum.dot_self, CartanDatum.weylVector]
  simp

omit [CharZero k] in
/-- **Invariance of the quantum traces** under the adjoint action of the generators. -/
theorem rootTrace_rootExtend_adjoint {n : ℕ} (φ : MatrixRep D.a d n)
    {u : FormalQuantumGroup D.a d}
    (hu : u ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d))
    (x : RootPower D.a d 1) : φ.rootTrace w (rootExtend (h.adjoint u) x) = 0 := by
  have hcyc := φ.sum_rootEntry_mul_comm
  have hgK : ∀ i : I, K D.a d (-∑ r, D.wordRoot w r) * K D.a d (single i (1 : ℤ)) =
      K D.a d ((1 : ℤ) • (single i (1 : ℤ) - ∑ r, D.wordRoot w r)) := fun i ↦ by
    rw [K_mul_K, one_smul, sub_eq_neg_add]
  have hKg : ∀ i : I, K D.a d (single i (1 : ℤ)) * K D.a d (-∑ r, D.wordRoot w r) =
      K D.a d ((1 : ℤ) • (single i (1 : ℤ) - ∑ r, D.wordRoot w r)) := fun i ↦ by
    rw [K_mul_K, one_smul, sub_eq_add_neg]
  rw [MatrixRep.rootTrace_apply, mk_balancedSeries_one]
  rcases hu with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · rw [h.rootExtend_adjoint_H]
    simp only [mul_sub, map_sub, Finset.sum_sub_distrib, ← mul_assoc]
    rw [hcyc (_ * x) (rootLeg D.a d 0 (H D.a d i)), ← mul_assoc, ← map_mul, ← map_mul,
      (commute_H_K (-∑ r, D.wordRoot w r) i).eq, sub_self]
  · rw [h.rootExtend_adjoint_E]
    simp only [mul_sub, map_sub, Finset.sum_sub_distrib, ← mul_assoc]
    rw [← map_mul, ← map_mul, hcyc (_ * x) (rootLeg D.a d 0 (_ * _)), ← mul_assoc, ← map_mul,
      hgK, mul_assoc (K D.a d (-single i (1 : ℤ))), ← (h.commute_K_generators i 1).1.eq, ← hKg,
      ← mul_assoc, ← mul_assoc, K_mul_K, neg_add_cancel, K_zero_eq_one, one_mul, sub_self]
  · rw [h.rootExtend_adjoint_F]
    simp only [mul_sub, map_sub, Finset.sum_sub_distrib, ← mul_assoc]
    rw [hcyc (_ * x) (rootLeg D.a d 0 (K D.a d (single i (1 : ℤ)))),
      hcyc (_ * x) (rootLeg D.a d 0 (_ * _))]
    simp only [← mul_assoc, ← map_mul]
    rw [hKg, (h.commute_K_generators i 1).2.eq, ← hKg, mul_assoc, sub_self]

omit [CharZero k] in
/-- **The tables of the quantum traces are invariant**: paired with the coefficients of the
adjoint action of a generator they give zero. -/
theorem hasAdicSum_traceTable_adjoint {n : ℕ} (φ : MatrixRep D.a d n)
    {u : FormalQuantumGroup D.a d}
    (hu : u ∈ Set.range (H D.a d) ∪ Set.range (E D.a d) ∪ Set.range (F D.a d)) {ι : Type*}
    {b : ι → RootPower D.a d 1} {y : RootPower D.a d 1} {e : ι → PowerSeries k}
    (hsum : HasAdicSum (PowerSeries.X : PowerSeries k) (fun K ↦ e K • b K)
      (rootExtend (h.adjoint u) y)) :
    HasAdicSum (PowerSeries.X : PowerSeries k) (fun K ↦ e K * φ.rootTrace w (b K)) 0 := by
  have := hsum.map (φ.rootTrace w)
  rw [h.rootTrace_rootExtend_adjoint φ hu y] at this
  simpa using this

end IsStandardData

end Trace

end Canon.FormalQuantumGroup

end
