/-
Curves of SU(2)-representations and their velocities.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Curves of representations

A curve `ρ` of representations of a group `Γ` in `SU(2)` has the velocity `X` at time `0`, where
`X γ` is the derivative of `ρ t γ * (ρ 0 γ)⁻¹`.

## Main definitions

* `ComparisonTheorems.Walker.HasVelocity ρ X`

## Main results

* `ComparisonTheorems.Walker.exists_contDiff_lift`: the entries of the value of a word are smooth
  functions of the entries of its letters.
* `ComparisonTheorems.Walker.HasVelocity.map_mul`: the velocity is a crossed homomorphism.
-/

open Matrix
open scoped ContDiff ComplexConjugate

namespace ComparisonTheorems.Walker

/-! ### Values of words -/

/-- The matrix entries of the value of a word are a smooth function of the entries of its
letters. -/
theorem exists_contDiff_lift {ι : Type*} [Fintype ι] (w : FreeGroup ι) :
    ∃ W : (ι → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ W ∧
      ∀ u : ι → specialUnitaryGroup (Fin 2) ℂ,
        W (fun i p q => (u i).1 p q) = fun p q => (FreeGroup.lift u w).1 p q := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨fun _ p q => (1 : Matrix (Fin 2) (Fin 2) ℂ) p q, contDiff_const, fun u => by simp⟩
  | of i => exact ⟨fun e => e i, contDiff_apply ℝ _ i, fun u => by simp⟩
  | inv_of i _ =>
    refine ⟨fun e p q => conj (e i q p), ?_, fun u => ?_⟩
    · refine contDiff_pi.2 fun p => contDiff_pi.2 fun q => Complex.conjCLE.contDiff.comp ?_
      exact contDiff_pi.1 (contDiff_pi.1 (contDiff_apply ℝ _ i) q) p
    · funext p q
      simp only [map_inv, FreeGroup.lift_apply_of]
      rfl
  | mul v w hv hw =>
    obtain ⟨V, hV, hVu⟩ := hv
    obtain ⟨W, hW, hWu⟩ := hw
    refine ⟨fun e p q => ∑ r, V e p r * W e r q, ?_, fun u => ?_⟩
    · exact contDiff_pi.2 fun p => contDiff_pi.2 fun q => ContDiff.sum fun r _ =>
        (contDiff_pi.1 (contDiff_pi.1 hV p) r).mul (contDiff_pi.1 (contDiff_pi.1 hW r) q)
    · rw [map_mul]
      exact congrArg₂ (fun A B : Fin 2 → Fin 2 → ℂ => fun p q => ∑ r, A p r * B r q) (hVu u) (hWu u)

/-! ### Velocities -/

variable {Γ : Type*} [Group Γ]

/-- The product rule for the entries of products of matrices. -/
theorem hasDerivAt_entries_mul {A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' B' : Matrix (Fin 2) (Fin 2) ℂ} {t₀ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t₀)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t₀) (i j : Fin 2) :
    HasDerivAt (fun t => (A t * B t) i j) ((A' * B t₀ + A t₀ * B') i j) t₀ := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

/-- The curve `ρ` of representations has the velocity `X` at time `0`. -/
def HasVelocity (ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (X : Γ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ γ i j, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) i j) (X γ i j) 0

variable {ρ : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ} {X : Γ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The entries of a curve with a velocity have derivatives. -/
theorem HasVelocity.hasDerivAt (h : HasVelocity ρ X) (γ : Γ) (i j : Fin 2) :
    HasDerivAt (fun t => (ρ t γ).1 i j) ((X γ * (ρ 0 γ).1) i j) 0 := by
  have h1 := hasDerivAt_entries_mul (h γ) (B := fun _ => (ρ 0 γ).1) (B' := 0)
    (fun i j => hasDerivAt_const _ _) i j
  have h2 : ∀ t, (ρ t γ).1 * (ρ 0 γ)⁻¹.1 * (ρ 0 γ).1 = (ρ t γ).1 := fun t =>
    congrArg Subtype.val (inv_mul_cancel_right (ρ t γ) (ρ 0 γ))
  simpa only [h2, mul_zero, add_zero] using h1

/-- A curve whose entries have derivatives has a velocity. -/
theorem hasVelocity_of_hasDerivAt {D : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ γ i j, HasDerivAt (fun t => (ρ t γ).1 i j) (D γ i j) 0) :
    HasVelocity ρ fun γ => D γ * (ρ 0 γ)⁻¹.1 := by
  intro γ i j
  have h1 := hasDerivAt_entries_mul (h γ) (B := fun _ => (ρ 0 γ)⁻¹.1) (B' := 0)
    (fun i j => hasDerivAt_const _ _) i j
  simpa only [mul_zero, add_zero] using h1

/-- The velocity is a crossed homomorphism. -/
theorem HasVelocity.map_mul (h : HasVelocity ρ X) (γ δ : Γ) :
    X (γ * δ) = X γ + (ρ 0 γ).1 * X δ * (ρ 0 γ)⁻¹.1 := by
  have h1 := hasDerivAt_entries_mul (hasDerivAt_entries_mul (h.hasDerivAt γ) (h δ))
    (B := fun _ => (ρ 0 γ)⁻¹.1) (B' := 0) (fun i j => hasDerivAt_const _ _)
  have h2 : (ρ 0 γ).1 * (ρ 0 γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ 0 γ))
  have h3 : (ρ 0 δ).1 * (ρ 0 δ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ 0 δ))
  have h4 : ∀ t, ρ t (γ * δ) * (ρ 0 (γ * δ))⁻¹ =
      ρ t γ * (ρ t δ * (ρ 0 δ)⁻¹) * (ρ 0 γ)⁻¹ := fun t => by
    simp only [_root_.map_mul, _root_.mul_inv_rev, mul_assoc]
  ext i j
  have h5 := (h (γ * δ) i j).unique ((h1 i j).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrArg (fun u => u.1 i j) (h4 t)))
  rw [h5, h3, mul_one, mul_zero, add_zero, add_mul, mul_assoc (X γ), h2, mul_one]

/-- The velocity at `1` of a curve in `SU(2)` is skew-hermitian. -/
theorem star_eq_neg_of_hasDerivAt {C : ℝ → specialUnitaryGroup (Fin 2) ℂ}
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (h0 : C 0 = 1)
    (hC : ∀ i j, HasDerivAt (fun t => (C t).1 i j) (Y i j) 0) : star Y = -Y := by
  have hs : ∀ i j, HasDerivAt (fun t => (star (C t).1) i j) ((star Y) i j) 0 := fun i j =>
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hC j i) :)
  rw [eq_neg_iff_add_eq_zero]
  ext i j
  have h1 := hasDerivAt_entries_mul hC hs i j
  have h2 : ∀ t, (C t).1 * star (C t).1 = 1 := fun t => (mem_unitaryGroup_iff.1 (C t).2.1)
  simp only [h2, h0] at h1
  simpa [add_comm] using h1.unique (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))

/-- Velocities are skew-hermitian. -/
theorem HasVelocity.star_eq_neg (h : HasVelocity ρ X) (γ : Γ) : star (X γ) = -X γ :=
  star_eq_neg_of_hasDerivAt (C := fun t => ρ t γ * (ρ 0 γ)⁻¹) (mul_inv_cancel _) (h γ)

end ComparisonTheorems.Walker
