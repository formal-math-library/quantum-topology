/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsHexagon
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The commutator in a discrete group

Two elements of a discrete group of unimodular matrices whose commutator is singular share a
fixed vector, so they commute.

## Main statements

* `Teichmuller.Penner.mul_comm_of_det_commutator_eq_zero`: **a shared fixed point**.
-/

open Topology Filter Matrix
open scoped MatrixGroups

namespace Teichmuller.Penner

/-- The rank-one matrix with kernel and image the line of a vector. -/
theorem exists_eq_smul_of_mulVec_eq_zero {K : Type*} [Field K] {u : Fin 2 → K} (hu : u ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) K} (htr : X.trace = 0) (hXu : X *ᵥ u = 0) :
    ∃ r : K, X = r • !![-(u 0 * u 1), u 0 * u 0; -(u 1 * u 1), u 0 * u 1] := by
  have e0 := congrFun hXu 0
  have e1 := congrFun hXu 1
  simp only [mulVec_pair, Pi.zero_apply] at e0 e1
  rw [trace_fin_two] at htr
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have z01 : X 0 1 = 0 := by simpa [h0, h1] using e0
    have z11 : X 1 1 = 0 := by simpa [h0, h1] using e1
    refine ⟨-X 1 0 / (u 1 * u 1), ?_⟩
    ext i k
    fin_cases i <;> fin_cases k <;> simp [h0, z01, z11]
    · linear_combination htr - z11
    · field_simp
  · refine ⟨X 0 1 / (u 0 * u 0), ?_⟩
    ext i k
    fin_cases i <;> fin_cases k <;> simp <;> field_simp
    · linear_combination e0
    · linear_combination u 0 * e1 + u 1 * e0 - u 0 * u 1 * htr
    · linear_combination u 0 * htr - e0

/-- **A shared fixed point.**  Two elements of a discrete group whose commutator is singular
commute. -/
theorem mul_comm_of_det_commutator_eq_zero {Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Δ]
    {A B : SL(2, ℝ)} (hA : A ∈ Δ) (hB : B ∈ Δ)
    (h : ((A : Matrix (Fin 2) (Fin 2) ℝ) * B - (B : Matrix (Fin 2) (Fin 2) ℝ) * A).det = 0) :
    A * B = B * A := by
  set a : Matrix (Fin 2) (Fin 2) ℝ := A.1
  set b : Matrix (Fin 2) (Fin 2) ℝ := B.1
  set K := a * b - b * a with hK
  by_contra hne
  have hK0 : K ≠ 0 := fun e => hne (Subtype.ext (sub_eq_zero.1 e))
  have hKK : K * K = 0 := by rw [hK, commutator_mul_self, ← hK, h, neg_zero, zero_smul]
  -- the common fixed vector
  obtain ⟨u, hu, hKu⟩ : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ K *ᵥ u = 0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (fun k => K k i) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hK0 (Matrix.ext fun k i => congrFun (hc i) k)
    exact ⟨_, hi, funext fun k => congrFun (congrFun hKK k) i⟩
  obtain ⟨r, hr⟩ := exists_eq_smul_of_mulVec_eq_zero hu (trace_commutator a b) hKu
  set Q : Matrix (Fin 2) (Fin 2) ℝ := !![-(u 0 * u 1), u 0 * u 0; -(u 1 * u 1), u 0 * u 1]
  have hr0 : r ≠ 0 := fun e => hK0 (by rw [hK, hr, e, zero_smul])
  have hline : ∀ v, K *ᵥ v = 0 → ∃ t : ℝ, v = t • u := by
    intro v hv
    rw [hK, hr, smul_mulVec] at hv
    have hv' := (smul_eq_zero.1 hv).resolve_left hr0
    have e0 := congrFun hv' 0
    have e1 := congrFun hv' 1
    simp only [Q, mulVec_pair, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
      Pi.zero_apply] at e0 e1
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨v 1 / u 1, funext fun i => ?_⟩
      fin_cases i
      · simpa [h0, h1] using e1
      · simp [h1]
    · refine ⟨v 0 / u 0, funext fun i => ?_⟩
      fin_cases i <;> simp <;> field_simp
      refine mul_left_cancel₀ h0 ?_
      linear_combination e0
  have hfix : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.det = 1 → K * X = X.adjugate * K →
      ∃ t : ℝ, t ≠ 0 ∧ X *ᵥ u = t • u ∧ X * Q = t • Q ∧ Q * X.adjugate = t • Q := by
    intro X hX hKX
    obtain ⟨t, ht⟩ := hline (X *ᵥ u) (by
      rw [mulVec_mulVec, hKX, ← mulVec_mulVec, hKu, mulVec_zero])
    have ht0 : t ≠ 0 := fun e => by
      rw [e, zero_smul] at ht
      have := congrArg (X.adjugate *ᵥ ·) ht
      rw [mulVec_mulVec, adjugate_mul, hX, one_smul, one_mulVec, mulVec_zero] at this
      exact hu this
    have e0 := congrFun ht 0
    have e1 := congrFun ht 1
    simp only [mulVec_pair, Pi.smul_apply, smul_eq_mul] at e0 e1
    refine ⟨t, ht0, ht, ?_, ?_⟩
    · ext i k
      fin_cases i <;> fin_cases k <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -u 1 * e0
      · linear_combination u 0 * e0
      · linear_combination -u 1 * e1
      · linear_combination u 0 * e1
    · ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
      · linear_combination -u 0 * e1
      · linear_combination u 0 * e0
      · linear_combination -u 1 * e1
      · linear_combination u 1 * e0
  obtain ⟨s, hs0, hAu, hAQ, hQA⟩ := hfix a A.det_coe (commutator_mul_left a b)
  obtain ⟨t, ht0, hBu, hBQ, hQB⟩ := hfix b B.det_coe (commutator_mul_right a b)
  set M := (r * s * t) • Q
  have hC : ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 + M := by
    have e : a * b * a.adjugate * b.adjugate - 1 = K * a.adjugate * b.adjugate := by
      rw [hK, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc b a a.adjugate, mul_adjugate,
        show a.det = 1 from A.det_coe, one_smul, Matrix.mul_one, mul_adjugate,
        show b.det = 1 from B.det_coe, one_smul]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    show a * b * a.adjugate * b.adjugate = 1 + M
    rw [eq_add_of_sub_eq' e, hK, hr, smul_mul_assoc, hQA, smul_smul, smul_mul_assoc, hQB,
      smul_smul]
  have hM : M ≠ 0 := smul_ne_zero (mul_ne_zero (mul_ne_zero hr0 hs0) ht0) fun e => hK0 (by
    rw [hK, hr, e, smul_zero])
  -- no element moves the common vector
  have hunit : ∀ X ∈ Δ, ∀ τ : ℝ, (X : Matrix (Fin 2) (Fin 2) ℝ) * Q = τ • Q →
      Q * (X : Matrix (Fin 2) (Fin 2) ℝ).adjugate = τ • Q → ¬|τ| < 1 := by
    intro X hX τ hXQ hQX hτ
    have hCn : ∀ n : ℕ, ((X ^ n * (A * B * A⁻¹ * B⁻¹) * (X ^ n)⁻¹ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) = 1 + (τ ^ 2) ^ n • M := by
      intro n
      induction n with
      | zero => simp [hC]
      | succ n ih =>
        rw [show X ^ (n + 1) * (A * B * A⁻¹ * B⁻¹) * (X ^ (n + 1))⁻¹ =
          X * (X ^ n * (A * B * A⁻¹ * B⁻¹) * (X ^ n)⁻¹) * X⁻¹ by rw [pow_succ']; group,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ih,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          mul_adjugate, X.det_coe, one_smul, mul_smul_comm, mul_smul_comm, hXQ, smul_mul_assoc,
          smul_mul_assoc, smul_mul_assoc, hQX]
        simp only [M, smul_smul]
        congr 2
        ring
    have hlim : Tendsto (fun n : ℕ => (⟨X ^ n * (A * B * A⁻¹ * B⁻¹) * (X ^ n)⁻¹,
        Δ.mul_mem (Δ.mul_mem (Δ.pow_mem hX n) (Δ.mul_mem (Δ.mul_mem (Δ.mul_mem hA hB)
          (Δ.inv_mem hA)) (Δ.inv_mem hB))) (Δ.inv_mem (Δ.pow_mem hX n))⟩ : Δ)) atTop (𝓝 1) := by
      rw [tendsto_subtype_rng, OneMemClass.coe_one]
      refine tendsto_subtype_rng.2 ?_
      simp only [hCn, Matrix.SpecialLinearGroup.coe_one]
      have h2 : Tendsto (fun n : ℕ => (τ ^ 2) ^ n • M) atTop (𝓝 ((0 : ℝ) • M)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg τ) (by
          rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg τ) hτ two_ne_zero)).smul_const M
      simpa using h2.const_add 1
    rw [nhds_discrete, tendsto_pure] at hlim
    obtain ⟨n, hn⟩ := hlim.exists
    have := congrArg (fun g : Δ => ((g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) hn
    simp only [hCn, OneMemClass.coe_one, Matrix.SpecialLinearGroup.coe_one, add_eq_left,
      smul_eq_zero, hM, or_false] at this
    have hτ0 : τ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (eq_zero_of_pow_eq_zero this)
    have hQ := congrArg ((X : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ·) hXQ
    simp only [← Matrix.mul_assoc, adjugate_mul, X.det_coe, one_smul, Matrix.one_mul, hτ0,
      zero_smul, Matrix.mul_zero] at hQ
    exact hM (by simp only [M, hQ, smul_zero])
  have hsq : ∀ X ∈ Δ, ∀ τ : ℝ, τ ≠ 0 → (X : Matrix (Fin 2) (Fin 2) ℝ) * Q = τ • Q →
      Q * (X : Matrix (Fin 2) (Fin 2) ℝ).adjugate = τ • Q → |τ| = 1 := by
    intro X hX τ hτ0 hXQ hQX
    refine le_antisymm ?_ (not_lt.1 (hunit X hX τ hXQ hQX))
    by_contra hgt
    have hd : (X : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := X.det_coe
    refine hunit X⁻¹ (Δ.inv_mem hX) τ⁻¹ ?_ ?_ (by
      rw [abs_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 hgt)) <;>
      rw [Matrix.SpecialLinearGroup.coe_inv, eq_inv_smul_iff₀ hτ0]
    · rw [← mul_smul_comm, ← hXQ, ← Matrix.mul_assoc, adjugate_mul, hd, one_smul, Matrix.one_mul]
    · rw [← smul_mul_assoc, ← hQX, Matrix.mul_assoc, adjugate_adjugate _ (by simp),
        Fintype.card_fin, pow_zero, one_smul, adjugate_mul, hd, one_smul, Matrix.mul_one]
  -- both fix the vector up to sign, so both are unipotent up to sign along it
  have hshape : ∀ X ∈ Δ, ∀ τ : ℝ, τ ≠ 0 → (X : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u = τ • u →
      (X : Matrix (Fin 2) (Fin 2) ℝ) * Q = τ • Q →
      Q * (X : Matrix (Fin 2) (Fin 2) ℝ).adjugate = τ • Q →
      ∃ e q : ℝ, (X : Matrix (Fin 2) (Fin 2) ℝ) = e • 1 + q • Q := by
    intro X hX τ hτ0 hXu hXQ hQX
    have hτ := hsq X hX τ hτ0 hXQ hQX
    have hττ : τ * τ = 1 := by rw [← abs_mul_abs_self, hτ, one_mul]
    have htr : ((X : Matrix (Fin 2) (Fin 2) ℝ) - τ • 1).trace = 0 := by
      have e0 := congrFun hXu 0
      have e1 := congrFun hXu 1
      have hd := X.det_coe
      rw [Matrix.det_fin_two] at hd
      simp only [mulVec_pair, Pi.smul_apply, smul_eq_mul] at e0 e1
      rw [trace_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      refine mul_left_cancel₀ (mul_ne_zero hτ0 hi) ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · linear_combination -((X : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - τ) * e0 +
          (X : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * e1 + u 0 * hd - u 0 * hττ
      · linear_combination -((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - τ) * e1 +
          (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * e0 + u 1 * hd - u 1 * hττ
    obtain ⟨q, hq⟩ := exists_eq_smul_of_mulVec_eq_zero hu htr (by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hXu, sub_self])
    exact ⟨τ, q, by rw [← hq]; abel⟩
  obtain ⟨e, q, he⟩ := hshape A hA s hs0 hAu hAQ hQA
  obtain ⟨e', q', he'⟩ := hshape B hB t ht0 hBu hBQ hQB
  refine hK0 ?_
  rw [hK, show a = _ from he, show b = _ from he']
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one]
  module

end Teichmuller.Penner
