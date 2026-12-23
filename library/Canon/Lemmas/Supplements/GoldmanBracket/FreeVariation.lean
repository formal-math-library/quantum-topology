/-
Tangent vectors at the representations of a free group in `SL₂(ℂ)`.
-/
import Canon.Lemmas.Supplements.GoldmanBracket.CommutingVariation

/-!
# Representations of a free group

The values of a representation of a free group in `SL₂(ℂ)` at the generators are arbitrary.  So a
cocycle is the velocity of a curve of representations, the one that multiplies the values at the
generators by the exponentials of multiples of the values of the cocycle.

## Main results

* `Supplements.exists_curve_of_freeGroup`: the curve.
* `Supplements.surjective_firstVariation_of_freeGroup`: every cocycle is a first variation.
-/

open ComparisonTheorems.GoldmanBracket CharacterVariety Matrix groupCohomology
open LieAlgebra.SpecialLinear
open scoped Matrix.Norms.Operator

noncomputable section

namespace Supplements

/-- The adjugate of a complex matrix of size two is the trace minus the matrix. -/
theorem adjugate_eq_trace_smul_sub (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.adjugate = B.trace • 1 - B := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The adjugate of a complex matrix of size two depends linearly on the matrix. -/
theorem hasDerivAt_adjugate {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {A' : Matrix (Fin 2) (Fin 2) ℂ}
    {t : ℂ} (h : HasDerivAt A A' t) : HasDerivAt (fun t => (A t).adjugate) A'.adjugate t := by
  simp only [adjugate_eq_trace_smul_sub]
  exact (((traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    h).smul_const 1).sub h

/-- A cocycle of a representation of a free group is the velocity of a curve of representations. -/
theorem exists_curve_of_freeGroup {ι : Type*} (ρ : FreeGroup ι →* SpecialLinearGroup (Fin 2) ℂ)
    {u : FreeGroup ι → Matrix (Fin 2) (Fin 2) ℂ} (hu0 : ∀ a, (u a).trace = 0)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).1 * u b * (ρ a)⁻¹.1) :
    ∃ σ : ℂ → FreeGroup ι →* SpecialLinearGroup (Fin 2) ℂ, σ 0 = ρ ∧
      ∀ w, HasDerivAt (fun t => (σ t w).1) (u w * (ρ w).1) 0 := by
  let E : ι → ℂ → SpecialLinearGroup (Fin 2) ℂ := fun i t =>
    ⟨NormedSpace.exp (t • u (.of i)), by
      rw [Gauge.det_exp_fin_two, trace_smul, hu0, smul_zero, Complex.exp_zero]⟩
  let σ : ℂ → FreeGroup ι →* SpecialLinearGroup (Fin 2) ℂ := fun t =>
    FreeGroup.lift fun i => E i t * ρ (.of i)
  have hinv : ∀ a, (ρ a)⁻¹.1 * (ρ a).1 = 1 := fun a => congrArg Subtype.val (inv_mul_cancel (ρ a))
  have hinv' : ∀ a, (ρ a).1 * (ρ a)⁻¹.1 = 1 := fun a => congrArg Subtype.val (mul_inv_cancel (ρ a))
  have hρ : ∀ a b, (ρ (a * b)).1 = (ρ a).1 * (ρ b).1 := fun a b =>
    congrArg Subtype.val (map_mul ρ a b)
  have hadj : ∀ a, (ρ a)⁻¹.1 = (ρ a).1.adjugate := fun a =>
    Matrix.SpecialLinearGroup.coe_inv (ρ a)
  have h1 : (ρ 1).1 = 1 := congrArg Subtype.val (map_one ρ)
  have hu1 : u 1 = 0 := by
    have h := hu 1 1
    rw [mul_one, hadj, h1, adjugate_one, one_mul, mul_one] at h
    exact left_eq_add.1 h
  have h0 : σ 0 = ρ := FreeGroup.ext_hom _ _ fun i => by
    refine (FreeGroup.lift_apply_of).trans (Subtype.ext ?_)
    show NormedSpace.exp ((0 : ℂ) • _) * (ρ (.of i)).1 = (ρ (.of i)).1
    rw [zero_smul, NormedSpace.exp_zero, one_mul]
  refine ⟨σ, h0, fun w => ?_⟩
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [hu1, zero_mul]
    exact (hasDerivAt_const (0 : ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)).congr_of_eventuallyEq
      (.of_forall fun t => show (σ t 1).1 = (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 from
        congrArg Subtype.val (map_one (σ t)))
  | of i =>
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (u (.of i)) (0 : ℂ)
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
    have hof : ∀ t, σ t (.of i) = E i t * ρ (.of i) := fun t => FreeGroup.lift_apply_of
    exact (h.mul_const (ρ (.of i)).1).congr_of_eventuallyEq
      (.of_forall fun t => congrArg Subtype.val (hof t))
  | inv_of i h =>
    set a : FreeGroup ι := .of i
    have h2 : (ρ a⁻¹).1 = (ρ a).1.adjugate := (congrArg Subtype.val (map_inv ρ a)).trans (hadj a)
    have h3 : u a⁻¹ * (ρ a⁻¹).1 = (u a * (ρ a).1).adjugate := by
      have h4 := hu a⁻¹ a
      rw [inv_mul_cancel, hu1, map_inv, inv_inv] at h4
      rw [adjugate_mul_distrib, adjugate_eq_trace_smul_sub (u a), hu0, zero_smul, zero_sub,
        eq_neg_of_add_eq_zero_left h4.symm, ← hadj, h2, ← hadj, neg_mul, mul_neg, mul_assoc,
        hinv', mul_one]
    rw [h3]
    exact (hasDerivAt_adjugate h).congr_of_eventuallyEq (.of_forall fun t =>
      (congrArg Subtype.val (map_inv (σ t) a)).trans (Matrix.SpecialLinearGroup.coe_inv _))
  | mul a b ha hb =>
    refine ((ha.mul hb).congr_of_eventuallyEq (.of_forall fun t =>
      congrArg Subtype.val (map_mul (σ t) a b))).congr_deriv ?_
    rw [h0, hu, hρ, add_mul, mul_assoc (u a), mul_assoc _ _ ((ρ a).1 * _),
      ← mul_assoc (ρ a)⁻¹.1, hinv, one_mul, mul_assoc (ρ a).1]

/-- **Free groups.**  Every cocycle of a representation of a free group in `SL₂(ℂ)` is the first
variation of a tangent vector. -/
theorem surjective_firstVariation_of_freeGroup {π : Type} {ι : Type*} [Group π]
    (e : π ≃* FreeGroup ι) (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) :
    Function.Surjective (firstVariation ρ) := by
  intro u
  obtain ⟨σ, h0, hσ⟩ := exists_curve_of_freeGroup (ρ.comp e.symm.toMonoidHom)
    (u := fun w => (u (e.symm w)).1) (fun w => (u (e.symm w)).2) fun a b => by
      rw [map_mul]
      exact (congrArg Subtype.val ((mem_cocycles₁_iff _).1 u.2 _ _)).trans (add_comm _ _)
  obtain ⟨D, hD⟩ := exists_firstVariation_eq_of_curve (ρ := ρ) (u := fun γ => u γ)
    (σ := fun t => (σ t).comp e.toMonoidHom)
    (MonoidHom.ext fun γ => (DFunLike.congr_fun h0 (e γ)).trans
      (congrArg ρ (e.symm_apply_apply γ)))
    fun γ => (hσ (e γ)).congr_deriv (by
      show (u (e.symm (e γ))).1 * (ρ (e.symm (e γ))).1 = _
      rw [e.symm_apply_apply])
  exact ⟨D, Subtype.ext (funext hD)⟩

end Supplements
