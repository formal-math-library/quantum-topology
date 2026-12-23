/-
Unitaries that almost fix a vector up to a phase.
-/
import Canon.Lemmas.LatticeDynamics.GappedVector
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.System

/-!
# Unitaries almost fixing a vector

If unitaries almost fix a unit vector up to phases, their conjugates of an observable almost keep
its eigenvector and their conjugates of each other almost keep their phases.

* `SharedLemmas.norm_orthPart_conj_apply_le`: conjugates of an observable.
* `SharedLemmas.norm_conj_apply_sub_le`: conjugates of a unitary.
* `SharedLemmas.norm_fluxUnitary_apply_sub_le`: the phase of a flux unitary.
* `SharedLemmas.fluxUnitary_conj`: the flux unitary of a conjugate.
-/

open LatticeDynamics
open scoped InnerProductSpace

namespace SharedLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ψ : E}

/-- The expectation of a self-adjoint operator is real. -/
theorem ofReal_re_expectation {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) :
    ((expectation ψ X).re : ℂ) = expectation ψ X := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [expectation, inner_conj_symm]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hX ψ ψ

omit [CompleteSpace E] in
/-- The orthogonal part of a vector is at most its length. -/
theorem norm_orthPart_le_norm (hψ : ‖ψ‖ = 1) (v : E) : ‖orthPart ψ v‖ ≤ ‖v‖ := by
  simpa using norm_orthPart_le hψ v 0

/-- The expectation of a unitary has modulus at most one. -/
theorem norm_expectation_le_one (hψ : ‖ψ‖ = 1) {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ‖expectation ψ U‖ ≤ 1 := by
  simpa [ContinuousLinearMap.norm_map_of_mem_unitary hU, hψ] using norm_expectation_le hψ U

/-- Conjugation by a unitary almost fixing a vector almost keeps it as eigenvector. -/
theorem norm_orthPart_conj_apply_le (hψ : ‖ψ‖ = 1) {U : E →L[ℂ] E}
    (hU : U ∈ unitary (E →L[ℂ] E)) (X : E →L[ℂ] E) :
    ‖orthPart ψ ((star U * X * U) ψ)‖ ≤
      ‖orthPart ψ (X ψ)‖ + 2 * ‖X‖ * ‖orthPart ψ (U ψ)‖ := by
  set r := ⟪ψ, X ψ⟫_ℂ
  set z := ⟪ψ, U ψ⟫_ℂ
  set w := orthPart ψ (U ψ) with hw
  have hr : ‖r‖ ≤ ‖X‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    simpa [hψ] using X.le_opNorm ψ
  have hz : ‖z‖ ≤ 1 := norm_expectation_le_one hψ hU
  have hUU : star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.star_mul_self_of_mem hU) ψ
  refine (norm_orthPart_le hψ _ r).trans ?_
  have h : (star U * X * U) ψ - r • ψ = star U (z • orthPart ψ (X ψ) + (X w - r • w)) := by
    have hUψ : U ψ = z • ψ + w := by rw [hw, orthPart]; simp [z]
    conv_lhs => rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hUU, ← map_smul, ← map_sub, hUU]
    congr 1
    rw [hUψ, map_add, map_smul, smul_add, orthPart, smul_sub, smul_comm r z ψ]
    abel
  rw [h, ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hU)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans ?_))
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  · rw [norm_smul]
    nlinarith [X.le_opNorm w, mul_le_mul_of_nonneg_right hr (norm_nonneg w)]

/-- Conjugation of a unitary by a unitary, both almost fixing a vector, almost keeps the phase. -/
theorem norm_conj_apply_sub_le (hψ : ‖ψ‖ = 1) {U V : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hV : V ∈ unitary (E →L[ℂ] E)) :
    ‖(star U * V * U) ψ - expectation ψ V • ψ‖ ≤
      2 * ‖orthPart ψ (U ψ)‖ + ‖orthPart ψ (V ψ)‖ := by
  set a := expectation ψ U
  set b := expectation ψ V
  have hUU : star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.star_mul_self_of_mem hU) ψ
  have hs := ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hU)
  have h : (star U * V * U) ψ - b • ψ =
      star U (V (orthPart ψ (U ψ)) + a • orthPart ψ (V ψ) - b • orthPart ψ (U ψ)) := by
    conv_lhs => rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hUU, ← map_smul, ← map_sub, hUU]
    congr 1
    simp only [a, b, expectation, orthPart, map_sub, map_smul, smul_sub, smul_smul,
      mul_comm ⟪ψ, U ψ⟫_ℂ]
    abel
  rw [h, hs]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_add_le (V (orthPart ψ (U ψ))) (a • orthPart ψ (V ψ))
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hV, norm_smul] at h1
  rw [norm_smul]
  nlinarith [norm_expectation_le_one hψ hU, norm_expectation_le_one hψ hV,
    norm_nonneg (orthPart ψ (U ψ)), norm_nonneg (orthPart ψ (V ψ))]

/-- A flux unitary almost multiplies an approximate eigenvector by its phase. -/
theorem norm_fluxUnitary_apply_sub_le [FiniteDimensional ℂ E] {Y : E →L[ℂ] E}
    (hY : IsSelfAdjoint Y) (v : E) (τ : ℝ) :
    ‖fluxUnitary Y v - Complex.exp (Complex.I * (2 * Real.pi * τ : ℝ)) • v‖ ≤
      8 * ‖Y v - (τ : ℂ) • v‖ := by
  have h : fluxUnitary Y =
      NormedSpace.exp ((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • Y) := by
    rw [fluxUnitary_eq_exp]
    congr 2
    push_cast
    ring
  rw [h]
  refine (norm_exp_apply_sub_le hY v _ τ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [abs_of_nonneg (by positivity)]
  linarith [Real.pi_le_four]

/-- The flux unitary of a conjugate is the conjugate of the flux unitary. -/
theorem fluxUnitary_conj {A : Type*} [CStarAlgebra A] {U : A} (hU : U ∈ unitary A) (X : A) :
    fluxUnitary (star U * X * U) = star U * fluxUnitary X * U := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let w : Aˣ := ⟨U, star U, Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩
  rw [fluxUnitary_eq_exp, fluxUnitary_eq_exp, ← smul_mul_assoc, ← mul_smul_comm]
  exact NormedSpace.exp_units_conj' w _

end SharedLemmas

