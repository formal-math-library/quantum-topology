/-
Slices of the clasp element of the h-adic quantum group of rank one by quantum traces.
-/
import Canon.Lemmas.Hadic.Slice
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.QuantumGroup.UhXiVector
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike
import Canon.Lemmas.Hadic.DrinfeldGroupLike

/-!
# Slices of the clasp element by quantum traces

Let `U` be the `h`-adic quantum group of rank one, with antipode `S` and universal R-matrix
`R = D Θ⁻¹` along the one-letter word, and let `V_n` be its representation of rank `n + 1`.
The slice `(id ⊗̂ tr_q)(J)` of the clasp element `J = (S ⊗̂ id)(R₂₁ R)` by the quantum trace
`tr_q(x) = tr ρ(K⁻¹ x)` of a representation `ρ` is a central element of `U`.

## Main results

* `QuantumGroup.UhB.sliceLeft_mulLeft_K_inv_mul_comm`: in rank one, the slice by
  `x ↦ ψ(K⁻¹ x)`, for a trace form `ψ`, of an element that commutes with all coproducts is
  central.
* `QuantumGroup.UhB.antipode_mul_comm`: the antipode of a central element is central.
* `QuantumGroup.UhB.counitRight_completedTensorComm_mul`: `(id ⊗̂ ε)(R₂₁ R) = 1`.
* `QuantumGroup.UhB.sliceLeft_trace_claspElement_mul_comm`: the slice of the clasp element by a
  quantum trace is central.
* `QuantumGroup.UhB.sliceLeft_trace_stdRep_zero_claspElement`: the slice by the quantum trace of
  the trivial representation `V_0` is `1`.
* `QuantumGroup.UhB.stdRep_sliceLeft_trace_claspElement`: the slice by the quantum trace of
  `V_n` acts on `V_m` by the quantum integer `[n + 1]` at `v^(m + 1)`.
* `QuantumGroup.UhB.stdRep_sliceLeft_trace_claspElement_apply_zero`: the first diagonal entry in
  `V_m` of the slice by a trace of `V_n` twisted by any element that is diagonal in `V_n`.
* `QuantumGroup.UhB.sliceRight_mulLeft_K_inv_claspElement`: for `𝔰𝔩₂`, the slices of the clasp
  element by a quantum trace on its first leg and on its second leg agree.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Central

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- `Δ(K⁻¹ E) = K⁻¹ E ⊗̂ K⁻¹ + 1 ⊗̂ K⁻¹ E`. -/
theorem comul_K_inv_mul_E (i : I) :
    comul k C t ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) =
      Hadic.tmul k ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)
          (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
  rw [map_mul, comul_K_inv, comul_E, mul_add, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, mul_one,
    Units.inv_mul]

/-- In rank one, let `ψ` be a trace form on `U`, that is `ψ(a c) = ψ(c a)`, and let `M` commute
with the coproduct of every element.  Then the slice of `M` by the twisted form
`x ↦ ψ(K⁻¹ x)` is central. -/
theorem sliceLeft_mulLeft_K_inv_mul_comm [Subsingleton I] (ψ : UhB k C t →ₗ[k⟦X⟧] k⟦X⟧)
    (hψ : ∀ a c : UhB k C t, ψ (a * c) = ψ (c * a)) (i : I)
    {M : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hM : ∀ x, M * comul k C t x = comul k C t x * M) (x : UhB k C t) :
    Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M * x =
      x * Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
        (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M := by
  have hF : Commute (Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M) (F k C t i) :=
    Hadic.completedTensorSliceLeft_mulLeft_mul_comm_of_add k ψ (fun c => hψ _ _)
      (fun c => hψ _ _) (by rw [← comul_F]; exact hM _)
  have hKE : Commute (Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M)
      ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) :=
    Hadic.completedTensorSliceLeft_mulLeft_mul_comm_of_add k ψ (fun c => hψ _ _)
      (fun c => hψ _ _) (by rw [← comul_K_inv_mul_E]; exact hM _)
  have hK : Commute (Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M)
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
    Hadic.completedTensorSliceLeft_mulLeft_mul_comm_of_tmul k ψ (fun c => hψ _ _)
      (by rw [← comul_K_inv]; exact hM _)
  have hH : Commute (Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M) (H k C t i) := by
    have h := Hadic.completedTensorSliceLeft_mulLeft_mul_comm_of_add k
      (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (x := H k C t i) (g := 1) (y := H k C t i) (z := M)
      (fun c => by rw [mul_one, one_mul])
      (fun c => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        rw [← mul_assoc, hψ, ← mul_assoc, ((K_commute_H k C t i i).units_inv_left).eq.symm,
          mul_assoc])
      (by rw [← comul_H]; exact hM _)
    rwa [Hadic.completedTensorSliceLeft_congr k
      (ψ' := ψ ∘ₗ LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (fun c => by simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, one_mul]) M] at h
  have hK' : Commute (Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M) (K k C t i : UhB k C t) := by
    have h := hK.units_inv_right
    rwa [inv_inv] at h
  have hE : Commute (Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) M) (E k C t i) := by
    have h := hK'.mul_right hKE
    rwa [← mul_assoc, Units.mul_inv, one_mul] at h
  exact mul_map_eq_map_mul_of_generators k t (f := AlgHom.id k⟦X⟧ (UhB k C t))
    (g := AlgHom.id k⟦X⟧ (UhB k C t)) (fun j => by rw [Subsingleton.elim j i]; exact hE.eq)
    (fun j => by rw [Subsingleton.elim j i]; exact hF.eq)
    (fun j => by rw [Subsingleton.elim j i]; exact hH.eq) x

/-- The antipode of a central element is central. -/
theorem antipode_mul_comm {z : UhB k C t} (hz : ∀ x, z * x = x * z) (x : UhB k C t) :
    antipode k C t z * x = x * antipode k C t z := by
  obtain ⟨y, rfl⟩ := (antipode_bijective k C t).2 x
  rw [← antipode_mul, ← antipode_mul, hz]

/-- The slice by the counit is the map `a ⊗̂ b ↦ ε(b) a`. -/
theorem sliceLeft_counit (z : Hadic.completedTensor k (UhB k C t) (UhB k C t)) :
    Hadic.completedTensorSliceLeft (counit k C t).toLinearMap z = counitRight k C t z := by
  have key : Hadic.completedTensorSliceLeft (counit k C t).toLinearMap =
      (counitRight k C t).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [Hadic.completedTensorSliceLeft_tmul, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, counitRight_tmul]
  exact LinearMap.congr_fun key z

/-- `(id ⊗̂ ε)(R₂₁ R) = 1` for a universal R-matrix `R`. -/
theorem counitRight_completedTensorComm_mul
    {R : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hR : Hadic.IsUniversalRMatrix k (comul k C t) R) :
    counitRight k C t (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) R * R) = 1 := by
  have hS := isAntipode_antipode k C t
  have h := congrArg (counitRight k C t) (hR.comul_drinfeldElement_mul k hS)
  have h1 : counitRight k C t (comul k C t (Hadic.drinfeldElement k (antipode k C t) R)) =
      Hadic.drinfeldElement k (antipode k C t) R :=
    AlgHom.congr_fun (counitRight_comp_comul k C t) _
  rw [map_mul, h1, counitRight_tmul, hR.counit_drinfeldElement k hS, one_smul] at h
  exact (hR.isUnit_drinfeldElement k hS).mul_left_cancel (h.trans (mul_one _).symm)

end Central

section Standard

variable {k : Type*} [Field k] [CharZero k] {I : Type*} [Fintype I] [DecidableEq I]
  [Subsingleton I] (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0)
  (hC : C.IsFiniteType) (i : I)

include ht in
/-- The slice of the clasp element `(S ⊗̂ id)(R₂₁ R)` of rank one by the quantum trace
`x ↦ tr ρ(K⁻¹ x)` of a representation `ρ` by matrices is central. -/
theorem sliceLeft_trace_claspElement_mul_comm {b : Type*} [Fintype b] [DecidableEq b]
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix b b k⟦X⟧) (x : UhB k C t) :
    Hadic.completedTensorSliceLeft (Matrix.traceLinearMap b k⟦X⟧ k⟦X⟧ ∘ₗ ρ.toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i])) * x =
      x * Hadic.completedTensorSliceLeft (Matrix.traceLinearMap b k⟦X⟧ k⟦X⟧ ∘ₗ
          ρ.toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i])) := by
  rw [Hadic.claspElement, Hadic.completedTensorSliceLeft_completionLinearMap_map_id]
  refine antipode_mul_comm C t (fun y => ?_) x
  exact sliceLeft_mulLeft_K_inv_mul_comm C t
    (Matrix.traceLinearMap b k⟦X⟧ k⟦X⟧ ∘ₗ ρ.toLinearMap)
    (fun a c => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
        map_mul]
      exact Matrix.trace_mul_comm _ _) i
    (fun y => (isUniversalRMatrix_rMatrixOp k C t hC ht
      (C.isLongestWord_singleton i)).comm_mul_mul_comul k y) y

omit [Fintype I] [DecidableEq I] in
/-- The trivial representation `V_0` is the counit, by matrices of size one. -/
theorem stdRep_zero (x : UhB k C t) :
    stdRep k C t 0 ht x =
      algebraMap k⟦X⟧ (Matrix (Fin 1) (Fin 1) k⟦X⟧) (counit k C t x) := by
  have h : stdRep k C t 0 ht =
      (Algebra.ofId k⟦X⟧ (Matrix (Fin 1) (Fin 1) k⟦X⟧)).comp (counit k C t) := by
    refine hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_
    · rw [stdRep_E, AlgHom.comp_apply, counit_E, map_zero]
      ext a b
      rw [stdE_apply, if_neg (by have := b.isLt; omega), Matrix.zero_apply]
    · rw [stdRep_F, AlgHom.comp_apply, counit_F, map_zero]
      ext a b
      rw [stdF_apply, if_neg (by have := a.isLt; omega), Matrix.zero_apply]
    · rw [stdRep_H, AlgHom.comp_apply, counit_H, map_zero, stdH]
      ext a b
      simp [Matrix.diagonal_apply]
  rw [h]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The quantum trace of the trivial representation `V_0` is the counit. -/
theorem trace_stdRep_zero_K_inv_mul (x : UhB k C t) :
    Matrix.trace (stdRep k C t 0 ht ((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * x)) =
      counit k C t x := by
  rw [stdRep_zero, map_mul, counit_K_inv, one_mul, Matrix.algebraMap_eq_diagonal,
    Matrix.trace_diagonal]
  simp

/-- The slice of the clasp element by the quantum trace of the trivial representation `V_0`
is `1`. -/
theorem sliceLeft_trace_stdRep_zero_claspElement :
    Hadic.completedTensorSliceLeft (Matrix.traceLinearMap (Fin 1) k⟦X⟧ k⟦X⟧ ∘ₗ
          (stdRep k C t 0 ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i])) = 1 := by
  rw [Hadic.claspElement, Hadic.completedTensorSliceLeft_completionLinearMap_map_id,
    Hadic.completedTensorSliceLeft_congr k (ψ' := (counit k C t).toLinearMap)
      (fun b => trace_stdRep_zero_K_inv_mul C ht i b),
    sliceLeft_counit, counitRight_completedTensorComm_mul C t
      (isUniversalRMatrix_rMatrixOp k C t hC ht (C.isLongestWord_singleton i)),
    antipode_one]

omit [Fintype I] [DecidableEq I] in
/-- In `V_m`, the antipode of an element acts by the transpose of its matrix in the dual of
`V_m`. -/
theorem stdRep_antipode (m : ℕ) (z : UhB k C t) :
    stdRep k C t m ht (antipode k C t z) = (dualStdRep k C t m ht z).transpose := by
  rw [dualStdRep_apply, Matrix.transpose_transpose]

/-- The slice of the clasp element by the quantum trace of `V_n` acts on `V_m` by the quantum
integer `[n + 1]` at `v^(m + 1)`, which is `[(m + 1)(n + 1)] / [m + 1]`. -/
theorem stdRep_sliceLeft_trace_claspElement (m n : ℕ) :
    stdRep k C t m ht (Hadic.completedTensorSliceLeft
        (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t n ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i]))) =
      qInt ((q k t ^ C.d i) ^ ((m : ℤ) + 1)) ((n + 1 : ℕ) : ℤ) •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) := by
  rw [Hadic.claspElement, Hadic.completedTensorSliceLeft_completionLinearMap_map_id,
    stdRep_antipode, Hadic.map_completedTensorSliceLeft_trace,
    traceSnd_clasp_eq_smul_one C ht hC i m n, traceSnd_clasp_apply_zero, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- The first diagonal entry in `V_m` of the slice of the clasp element by the trace of `V_n`
twisted by an element `g` that is diagonal in `V_n`, with entries `γ_j`: the sum of the
`γ_j v^(-m (n - 2 j))`. -/
theorem stdRep_sliceLeft_trace_claspElement_apply_zero (m n : ℕ) (g : UhB k C t)
    (γ : Fin (n + 1) → k⟦X⟧) (hg : stdRep k C t n ht g = Matrix.diagonal γ) :
    stdRep k C t m ht (Hadic.completedTensorSliceLeft
        (Matrix.traceLinearMap (Fin (n + 1)) k⟦X⟧ k⟦X⟧ ∘ₗ (stdRep k C t n ht).toLinearMap ∘ₗ
          LinearMap.mulLeft k⟦X⟧ g)
        (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i]))) 0 0 =
      ∑ j : Fin (n + 1), γ j *
        (((q k t ^ C.d i) ^ (-(m : ℤ) * ((n : ℤ) - 2 * (j : ℕ))) : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [Hadic.claspElement, Hadic.completedTensorSliceLeft_completionLinearMap_map_id,
    stdRep_antipode, Matrix.transpose_apply, Hadic.map_completedTensorSliceLeft_trace,
    Matrix.traceSnd_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul,
    tensorRep_clasp_apply_zero, one_mul]

end Standard

section SlTwo

variable (k : Type*) [Field k] [CharZero k] {t : k⟦X⟧} (ht : constantCoeff t ≠ 0)
  (hC : (CartanDatum.typeA 1).IsFiniteType)

include ht in
/-- For `U_h(𝔰𝔩₂)` and a trace form `ψ`, the slice of the clasp element `(S ⊗̂ id)(R₂₁ R)` by
the twisted form `x ↦ ψ(K⁻¹ x)` on its first leg is its slice by the same form on its second
leg: `(S ⊗̂ S)(R₂₁ R)` is the flip of `R₂₁ R`, and the twisted form is invariant under `S²`. -/
theorem sliceRight_mulLeft_K_inv_claspElement
    (ψ : UhB k (CartanDatum.typeA 1) t →ₗ[k⟦X⟧] k⟦X⟧)
    (hψ : ∀ a c : UhB k (CartanDatum.typeA 1) t, ψ (a * c) = ψ (c * a)) :
    Hadic.completedTensorSliceRight (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
          (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
            UhB k (CartanDatum.typeA 1) t))
        (Hadic.claspElement k (antipode k (CartanDatum.typeA 1) t)
          (rMatrixOp k (CartanDatum.typeA 1) t hC [0])) =
      Hadic.completedTensorSliceLeft (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
          (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
            UhB k (CartanDatum.typeA 1) t))
        (Hadic.claspElement k (antipode k (CartanDatum.typeA 1) t)
          (rMatrixOp k (CartanDatum.typeA 1) t hC [0])) := by
  have hS := isAntipode_antipode k (CartanDatum.typeA 1) t
  have hR := isUniversalRMatrix_rMatrixOp k (CartanDatum.typeA 1) t hC ht
    ((CartanDatum.typeA 1).isLongestWord_singleton 0)
  have hT : Hadic.completionLinearMap k (TensorProduct.map (antipode k (CartanDatum.typeA 1) t)
        (antipode k (CartanDatum.typeA 1) t))
        (Hadic.completedTensorComm k _ _ (rMatrixOp k (CartanDatum.typeA 1) t hC [0]) *
          rMatrixOp k (CartanDatum.typeA 1) t hC [0]) =
      Hadic.completedTensorComm k _ _
        (Hadic.completedTensorComm k _ _ (rMatrixOp k (CartanDatum.typeA 1) t hC [0]) *
          rMatrixOp k (CartanDatum.typeA 1) t hC [0]) := by
    rw [Hadic.completionLinearMap_map_mul_of_map_mul k (antipode_mul k _ t)
        (antipode_mul k _ t),
      hR.completionLinearMap_map_antipode k hS, Hadic.completionLinearMap_map_completedTensorComm,
      hR.completionLinearMap_map_antipode k hS, map_mul,
      Hadic.completedTensorComm_completedTensorComm]
  have hφ : ∀ x : UhB k (CartanDatum.typeA 1) t,
      (((ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
          (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
            UhB k (CartanDatum.typeA 1) t)) ∘ₗ antipode k (CartanDatum.typeA 1) t) ∘ₗ
        antipode k (CartanDatum.typeA 1) t) x =
      (ψ ∘ₗ LinearMap.mulLeft k⟦X⟧
          (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
            UhB k (CartanDatum.typeA 1) t)) x := fun x => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hψ, ← K_inv_mul_typeA_one]
  rw [Hadic.claspElement, Hadic.completedTensorSliceRight_completionLinearMap_map_id,
    Hadic.completedTensorSliceRight_eq_completedTensorSliceLeft_completedTensorComm, ← hT,
    Hadic.completedTensorSliceLeft_completionLinearMap_map,
    Hadic.completedTensorSliceLeft_completionLinearMap_map_id,
    Hadic.completedTensorSliceLeft_congr k hφ]

end SlTwo

end UhB

end QuantumGroup
