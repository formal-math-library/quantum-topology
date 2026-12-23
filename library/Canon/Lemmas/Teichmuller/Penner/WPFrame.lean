/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.WPFootField

/-!
# Frames of the axes

A hyperbolic matrix is a dilation in suitable coordinates, its frame.  In a frame the generator of
the axis is diagonal, so the sides of the axis and the feet of deck elements are read from the
entries of matrices; the holonomy of a model acts as the deck group.

## Main statements

* `Teichmuller.Penner.axisMat_of_frame`: the generator in a frame.
* `Teichmuller.Penner.footCoord_of_frame`: feet in a frame.
* `Teichmuller.Penner.holonomy_smul_eq`: the holonomy of a model.
-/

open UpperHalfPlane Topology Filter Matrix
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.Penner

variable {M g : SL(2, ℝ)} {t : ℝ}

/-- A matrix acting as a dilation in coordinates is that dilation up to sign. -/
theorem eq_or_eq_neg_of_frame (h : ∀ z : ℍ, M • g • z = g • dil t • z) :
    M = g * dil t * g⁻¹ ∨ M = -(g * dil t * g⁻¹) := by
  have hfix : ∀ w : ℍ, ((g * dil t * g⁻¹)⁻¹ * M) • w = w := fun w => by
    have := h (g⁻¹ • w)
    rw [smul_inv_smul] at this
    rw [mul_smul, inv_smul_eq_iff, this, mul_smul, mul_smul]
  rcases sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I (Eventually.of_forall hfix)
    with e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · exact Or.inr (by rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e; exact e)

/-- The trace in a frame. -/
theorem abs_trace_of_frame (h : ∀ z : ℍ, M • g • z = g • dil t • z) :
    |M 0 0 + M 1 1| = 2 * Real.cosh t := by
  have e : (g * dil t * g⁻¹ : SL(2, ℝ)) 0 0 + (g * dil t * g⁻¹ : SL(2, ℝ)) 1 1 =
      2 * Real.cosh t := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, conj_trace g.det_coe, dil_apply, Real.cosh_eq]
    simp
    ring
  have hpos : 0 < Real.cosh t := Real.cosh_pos t
  rcases eq_or_eq_neg_of_frame h with rfl | rfl
  · rw [e, abs_of_pos (by linarith)]
  · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    rw [← neg_add, e, abs_neg, abs_of_pos (by linarith)]

/-- The translation length in a frame. -/
theorem arcosh_trace_of_frame (ht : 0 ≤ t) (h : ∀ z : ℍ, M • g • z = g • dil t • z) :
    Real.arcosh (|M 0 0 + M 1 1| / 2) = t := by
  rw [abs_trace_of_frame h, mul_div_cancel_left₀ _ two_ne_zero, Real.arcosh_cosh ht]

/-- **The generator in a frame.** -/
theorem axisMat_of_frame (ht : 0 < t) (h : ∀ z : ℍ, M • g • z = g • dil t • z) :
    axisMat (M : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] *
        (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
  have e : axisMat (dil t : Matrix (Fin 2) (Fin 2) ℝ) = !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] := by
    have hd : 0 < Real.exp t - Real.exp (-t) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
    have hp : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hsq : (Real.exp t + Real.exp (-t)) ^ 2 - 4 = (Real.exp t - Real.exp (-t)) ^ 2 := by
      have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      linear_combination 4 * this
    have htr : (dil t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (dil t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        Real.exp t + Real.exp (-t) := by simp [dil_apply]
    rw [axisMat, htr, hsq, Real.sqrt_sq hd.le, abs_of_pos hp, div_self hp.ne']
    ext i k
    fin_cases i <;> fin_cases k <;> simp [dil_apply] <;> field_simp <;> ring
  rcases eq_or_eq_neg_of_frame h with rfl | rfl
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, axisMat_conj g.det_coe, e]
  · rw [Matrix.SpecialLinearGroup.coe_neg, axisMat_neg, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      axisMat_conj g.det_coe, e]

section Coordinates

variable {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det = 1)

include hP

/-- Coordinates of a vector in a frame. -/
theorem mulVec_adjugate_mulVec (u : Fin 2 → ℝ) : P *ᵥ (P.adjugate *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hP, one_smul, one_mulVec]

/-- The sides of an axis in a frame. -/
theorem axisForm_frame (w : Fin 2 → ℝ) :
    axisForm (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) (P *ᵥ w) = -(w 0 * w 1) := by
  rw [axisForm, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, hP, one_smul, mul_one,
    ← mulVec_mulVec, det_mulVec_pair, hP, one_mul, det_pair]
  simp [mulVec_pair]
  ring

/-- The attracting end in a frame. -/
theorem endPlus_frame (u : Fin 2 → ℝ) :
    endPlus (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) u =
      P *ᵥ ![(P.adjugate *ᵥ u) 0, 0] := by
  set w := P.adjugate *ᵥ u
  have hu : u = P *ᵥ w := (mulVec_adjugate_mulVec hP u).symm
  rw [endPlus, ← mulVec_mulVec, ← mulVec_mulVec, show P.adjugate *ᵥ u = w from rfl]
  conv_lhs => arg 2; rw [hu, ← mulVec_smul]
  rw [← mulVec_add]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp [vecHead, vecTail]
  ring

/-- The repelling end in a frame. -/
theorem endMinus_frame (u : Fin 2 → ℝ) :
    endMinus (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) u =
      P *ᵥ ![0, -(P.adjugate *ᵥ u) 1] := by
  set w := P.adjugate *ᵥ u
  have hu : u = P *ᵥ w := (mulVec_adjugate_mulVec hP u).symm
  rw [endMinus, ← mulVec_mulVec, ← mulVec_mulVec, show P.adjugate *ᵥ u = w from rfl]
  conv_lhs => arg 2; rw [hu, ← mulVec_smul]
  rw [← mulVec_sub]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp [vecHead, vecTail]
  ring

/-- The two determinants of a foot in a frame. -/
theorem det_endMinus_endPlus_frame {H : Matrix (Fin 2) (Fin 2) ℝ} (u : Fin 2 → ℝ) :
    det (of ![H *ᵥ endMinus (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) u,
      endMinus (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) u]) =
        (P.adjugate * H * P) 0 1 * (P.adjugate *ᵥ u) 1 ^ 2 ∧
    det (of ![endPlus (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) u,
      H *ᵥ endPlus (P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate) u]) =
        (P.adjugate * H * P) 1 0 * (P.adjugate *ᵥ u) 0 ^ 2 := by
  have hH : ∀ w, H *ᵥ (P *ᵥ w) = P *ᵥ ((P.adjugate * H * P) *ᵥ w) := fun w => by
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, hP,
      one_smul, Matrix.one_mul]
  rw [endMinus_frame hP, endPlus_frame hP, hH, hH, det_mulVec_pair, det_mulVec_pair, hP]
  constructor <;> simp [det_pair, mulVec_pair] <;> ring

end Coordinates

open FareySet FareySet.IdealTriangulation FareySet.Developing

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι}
  {B : BaseFace T} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}

/-- **Feet in a frame**: `½ log |b / c|` for the matrix `(a b; c d)` of the element in the frame,
up to a number that does not depend on the element. -/
theorem footCoord_of_frame {y : ι → ℝ} {a h : G} {b : C} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.det = 1)
    (hA : axisMat (ρ a y) = P * !![(1 / 2 : ℝ), 0; 0, -(1 / 2)] * P.adjugate)
    (hw0 : (P.adjugate *ᵥ logVec T B y b) 0 ≠ 0) (hw1 : (P.adjugate *ᵥ logVec T B y b) 1 ≠ 0)
    (h01 : (P.adjugate * ρ h y * P) 0 1 ≠ 0) (h10 : (P.adjugate * ρ h y * P) 1 0 ≠ 0) :
    footCoord T B ρ a b h y =
      (Real.log |(P.adjugate * ρ h y * P) 0 1| - Real.log |(P.adjugate * ρ h y * P) 1 0|) / 2 +
        (Real.log |(P.adjugate *ᵥ logVec T B y b) 1| -
          Real.log |(P.adjugate *ᵥ logVec T B y b) 0|) := by
  obtain ⟨e1, e2⟩ := det_endMinus_endPlus_frame hP (H := ρ h y) (logVec T B y b)
  rw [footCoord, hA, e1, e2, abs_mul, abs_mul, abs_pow, abs_pow,
    Real.log_mul (abs_ne_zero.2 h01) (pow_ne_zero 2 (abs_ne_zero.2 hw1)),
    Real.log_mul (abs_ne_zero.2 h10) (pow_ne_zero 2 (abs_ne_zero.2 hw0)), Real.log_pow,
    Real.log_pow]
  push_cast
  ring

variable (hdet : ∀ g y, (ρ g y).det = 1)
  (hsgn : ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c))

include hdet hsgn

/-- The holonomy moves the horocycle vectors as the deck group does. -/
theorem mobVec_holonomy (h : G) (y : ι → ℝ) (c : C) :
    let u := pennerVec T (fun i => Real.exp (y i)) B
    mobVec ⟨ρ h y, hdet h y⟩ (u c) = u (h • c) ∨ mobVec ⟨ρ h y, hdet h y⟩ (u c) = -u (h • c) := by
  obtain ⟨s, hs, e⟩ := hsgn h c
  have e0 := congrFun (e y) 0
  have e1 := congrFun (e y) 1
  simp only [logVec, mulVec_pair, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one,
    cons_val_fin_one] at e0 e1
  rcases hs with rfl | rfl
  · exact Or.inl (Prod.ext (by simpa [mobVec] using e0.symm) (by simpa [mobVec] using e1.symm))
  · refine Or.inr (Prod.ext ?_ ?_) <;> simp only [mobVec, Prod.fst_neg, Prod.snd_neg]
    · linarith
    · linarith

/-- **The holonomy of a model is its deck group.** -/
theorem holonomy_smul_eq {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
    {x : DecoratedSpace j} {Φ : E ≃ₜ ℍ} {y : ι → ℝ}
    (hx : IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x) (h : G) (e : E) :
    Φ (h • e) = HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ h y, hdet h y⟩ (Φ e) :=
  hx.map_smul h _ (mobVec_holonomy hdet hsgn h y) e

end Teichmuller.Penner
