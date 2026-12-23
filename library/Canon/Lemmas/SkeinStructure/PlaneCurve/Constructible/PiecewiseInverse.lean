/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.PiecewiseRational

/-!
# Inverses of piecewise rational functions and matrices

Piecewise rational functions are closed under the inverse that is zero at zero, hence piecewise
rational matrices under the inverse that is zero where there is none.

## Main results

* `SkeinStructure.Constructible.isPiecewiseRationalOn_inv`.
* `SkeinStructure.Constructible.isPiecewiseRationalOn_matrixInv`.
-/

open Set Matrix

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} {X : Set (σ → ℝ)}

/-- A coordinate is rational. -/
theorem isRationalOn_ofReal (t : σ) : IsRationalOn (fun x => (x t : ℂ)) X :=
  ⟨MvPolynomial.X t, 0, 1, fun x _ => by simp⟩

/-- Determinants of piecewise rational matrices are piecewise rational. -/
theorem isPiecewiseRationalOn_det {r : ℕ} {M : (σ → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ i j, IsPiecewiseRationalOn (fun x => M x i j) X) :
    IsPiecewiseRationalOn (fun x => (M x).det) X :=
  let ⟨K, S, hS, hc, hr⟩ := IsPiecewiseRationalOn.exists_common
    (φ := fun (p : Fin r × Fin r) x => M x p.1 p.2) fun p => hM p.1 p.2
  ⟨K, S, hS, hc, fun k => IsRationalOn.det fun i j => hr k (i, j)⟩

/-- The inverse, zero at zero, of a piecewise rational function is piecewise rational. -/
theorem isPiecewiseRationalOn_inv {φ : (σ → ℝ) → ℂ} (hX : IsConstructible X)
    (hφ : IsPiecewiseRationalOn φ X) : IsPiecewiseRationalOn (fun x => (φ x)⁻¹) X := by
  obtain ⟨K, S, hS, hc, hr⟩ := hφ
  refine IsPiecewiseRationalOn.of_cover S hS hc fun k => ?_
  have hz := (hr k).isConstructible_zeros (hX.inter (hS k))
  refine ⟨2, ![X ∩ S k ∩ {x | φ x = 0}, (X ∩ S k) \ (X ∩ S k ∩ {x | φ x = 0})], ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨hz, (hX.inter (hS k)).diff hz⟩
  · intro x hx
    by_cases h : φ x = 0
    · exact mem_iUnion.2 ⟨0, hx, h⟩
    · exact mem_iUnion.2 ⟨1, hx, fun h' => h h'.2⟩
  · refine Fin.forall_fin_two.2 ⟨(IsRationalOn.const 0 _).congr fun x hx => ?_, ?_⟩
    · simp [show φ x = 0 from hx.2.2]
    · exact ((hr k).mono inter_subset_left).inv fun x hx h => hx.2.2 ⟨hx.1, h⟩

/-- The inverse, zero where there is none, of a piecewise rational matrix is piecewise rational. -/
theorem isPiecewiseRationalOn_matrixInv {r : ℕ} {M : (σ → ℝ) → Matrix (Fin r) (Fin r) ℂ}
    (hX : IsConstructible X) (hM : ∀ i j, IsPiecewiseRationalOn (fun x => M x i j) X)
    (i j : Fin r) : IsPiecewiseRationalOn (fun x => (M x)⁻¹ i j) X := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (isPiecewiseRationalOn_inv hX (isPiecewiseRationalOn_det hM)).mul
    (isPiecewiseRationalOn_det fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split
  · exact IsPiecewiseRationalOn.const _ X
  · exact hM a b

end SkeinStructure.Constructible

end
