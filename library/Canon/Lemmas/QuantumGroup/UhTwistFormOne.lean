/-
The value at the unit of a twist form of the h-adic quantum group of rank one.
-/
import Canon.Hadic.Core
import Canon.Lemmas.QuantumGroup.UhClaspSlice
import Canon.Lemmas.QuantumGroup.UhRootKComul

/-!
# The value of a twist form at the unit, in rank one

For a presentation `c = ∑ c'(i) ⊗ c''(i)` of the clasp element of the quantum group of rank one
the slice `(id ⊗̂ ε)(c)` is `1`, so that the coordinates of `1` are `ε(c''(i))` and the clasp form
pairs `x` with `1` to `ε(x)`.  The counit of the ribbon element and of its inverse is `1`.  So a
twist form takes the value `1` at `1`, for every value of the parameter.

## Main results

* `QuantumGroup.UhB.counitRight_rMatrixOp_singleton`: `(id ⊗̂ ε)(R) = 1`.
* `QuantumGroup.UhB.twistForm_one`: `T(1) = 1`.
-/

open PowerSeries

namespace QuantumGroup.UhB

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  [Subsingleton I] (C : CartanDatum I) (t : k⟦X⟧)

/-- An algebra map on the completed tensor square that kills `F ⊗̂ E` and `H ⊗̂ H` sends
`R = D Θ⁻¹` to `1`. -/
theorem map_rMatrixOp_singleton_eq_one (hC : C.IsFiniteType) (i : I)
    (φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] UhB k C t)
    (hFE : φ (Hadic.tmul k (F k C t i) (E k C t i)) = 0)
    (hHH : φ (Hadic.tmul k (H k C t i) (H k C t i)) = 0) :
    φ (rMatrixOp k C t hC [i]) = 1 := by
  have hR : rMatrixOp k C t hC [i] =
      rMatrix.cartan k C t t * Ring.inverse (quasiRMatrixOp k C t [i]) := rfl
  obtain ⟨c', hc'⟩ := exists_q_pow_sub_inv_eq k t (C.d i)
  rw [hR, map_mul, inverse_quasiRMatrixOp_singleton, hc',
    Hadic.map_qExp_of_sq_eq_zero k _ _
      ⟨c' • Hadic.tmul k (F k C t i) (E k C t i), by rw [mul_smul]⟩
      (by rw [map_smul, hFE, smul_zero, zero_pow two_ne_zero])]
  rw [map_smul, hFE, smul_zero, add_zero, mul_one]
  unfold rMatrix.cartan
  rw [Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i, Hadic.map_exp_mul_smul k φ,
    map_smul, hHH, smul_zero, smul_zero, Hadic.exp_zero]

/-- `(id ⊗̂ ε)(R) = 1` along the one-letter word. -/
theorem counitRight_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    counitRight k C t (rMatrixOp k C t hC [i]) = 1 :=
  map_rMatrixOp_singleton_eq_one C t hC i _ (by rw [counitRight_tmul, counit_E, zero_smul])
    (by rw [counitRight_tmul, counit_H, zero_smul])

/-- `(id ⊗̂ ε)(R₂₁) = 1` along the one-letter word. -/
theorem counitRight_comm_rMatrixOp_singleton (hC : C.IsFiniteType) (i : I) :
    counitRight k C t
      (Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC [i])) = 1 :=
  map_rMatrixOp_singleton_eq_one C t hC i
    ((counitRight k C t).comp (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)))
    (by rw [AlgHom.comp_apply, Hadic.completedTensorComm_tmul, counitRight_tmul, counit_F, zero_smul])
    (by rw [AlgHom.comp_apply, Hadic.completedTensorComm_tmul, counitRight_tmul, counit_H, zero_smul])

/-- `(id ⊗̂ ε)(c) = 1` for the clasp element `c = (S ⊗̂ id)(R₂₁ R)`. -/
theorem sliceLeft_counit_claspElement_singleton (hC : C.IsFiniteType) (i : I) :
    Hadic.completedTensorSliceLeft (counit k C t).toLinearMap
      (Hadic.claspElement k (antipode k C t) (rMatrixOp k C t hC [i])) = 1 := by
  rw [Hadic.claspElement, Hadic.completedTensorSliceLeft_completionLinearMap_map_id,
    sliceLeft_counit, map_mul, counitRight_comm_rMatrixOp_singleton C t hC i,
    counitRight_rMatrixOp_singleton C t hC i, one_mul, antipode_one]

/-- The counit of `r ^ ε` is `1` along the one-letter word, for a balanced element with counit
`1`. -/
theorem counit_twistElement_singleton (hC : C.IsFiniteType) (i : I) (g : UhB k C t)
    (hg : counit k C t g = 1) (s : ℤˣ) :
    counit k C t (Hadic.twistElement k (antipode k C t) (rMatrixOp k C t hC [i]) g s) = 1 := by
  have h1 : counit k C t (counitRight k C t (rMatrixOp k C t hC [i])) = 1 := by
    rw [counitRight_rMatrixOp_singleton, map_one]
  have key : ∀ φ : UhB k C t →ₗ[k⟦X⟧] UhB k C t →ₗ[k⟦X⟧] UhB k C t,
      (∀ a b, counit k C t (φ a b) = counit k C t a * counit k C t b) →
      counit k C t (Hadic.completionLinearLift k (TensorProduct.lift φ)
        (rMatrixOp k C t hC [i])) = 1 := fun φ hφ => by
    have e : (counit k C t).toLinearMap ∘ₗ Hadic.completionLinearLift k (TensorProduct.lift φ) =
        (counit k C t).toLinearMap ∘ₗ (counitRight k C t).toLinearMap :=
      Hadic.completedTensor_linearMap_ext k fun a b => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [Hadic.completionLinearLift_lift_tmul, hφ, counitRight_tmul, map_smul, smul_eq_mul,
          mul_comm]
    exact (LinearMap.congr_fun e _).trans h1
  unfold Hadic.twistElement Hadic.ribbonFormula Hadic.ribbonInverse
  split_ifs <;> refine key _ fun a b => ?_
  · simp [hg, counit_antipode]
  · simp [hg, mul_comm]

/-- The counit of a group-like element `K_γ` is `1`. -/
theorem counit_rootK (γ : I →₀ ℤ) :
    counit k C t (rootK k C t γ : UhB k C t) = 1 :=
  (isAntipode_antipode k C t).isBialgebra.counit_eq_one_of_comul_eq_tmul k (Units.isUnit _)
    (comul_rootK k C t γ)

/-- In rank one a twist form of a core subalgebra takes the value `1` at `1`. -/
theorem twistForm_one (hC : C.IsFiniteType) (i : I)
    (γ : I →₀ ℤ) {B : Subalgebra k⟦X⟧ (UhB k C t)}
    (hB : Hadic.IsCoreSubalgebra k (comul k C t) (antipode k C t) (rMatrixOp k C t hC [i])
      (rootK k C t γ : UhB k C t) B) {ι : Type*} {c' c'' : ι → B} {s : ℤˣ}
    {T : B →ₗ[k⟦X⟧] k⟦X⟧} (hT : Hadic.IsTwistForm k hB c' c'' s T) : T 1 = 1 := by
  obtain ⟨hc, -, L, hL, rfl⟩ := hT
  have := hc.isTopologicalBasis_left.isAdicComplete
  have hb : Hadic.IsZeroConvergent k fun j => counit k C t (c'' j : UhB k C t) :=
    hc.isZeroConvergent_right.map k (counit k C t).toLinearMap
  obtain ⟨y, hy⟩ := (hb.smul_right k c').exists_hasSum k
  have hy' := hy.map k B.val.toLinearMap
  have h1 := hc.hasSum.map k (Hadic.completedTensorSliceLeft (counit k C t).toLinearMap)
  rw [sliceLeft_counit_claspElement_singleton] at h1
  simp only [sliceLeft_counit, counitRight_tmul] at h1
  have e : y = 1 := Subtype.ext (by simpa using hy'.unique k h1)
  subst e
  obtain ⟨a, ha⟩ := hL.exists_hasSum
    ⟨_, hB.twistElement_mem_closure k s⟩
  have h2 := hL.hasSum_apply _ a 1 _ ha hb hy
  have h3 := ha.map k (counit k C t).toLinearMap
  simp only [AlgHom.toLinearMap_apply, map_smul, smul_eq_mul] at h3
  rw [h2.unique k h3, counit_twistElement_singleton C t hC i _ (counit_rootK C t γ) s]

end QuantumGroup.UhB
