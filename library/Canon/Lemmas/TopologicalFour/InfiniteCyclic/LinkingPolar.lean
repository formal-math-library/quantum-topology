/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polar coordinates of the disc about an interior point

## Main definitions and results

* `TopologicalFour.InfiniteCyclic.discPolar`: `(t, s) ↦ c + t (e^{is} - c)`.
* `TopologicalFour.InfiniteCyclic.exists_discPolar_eq`,
  `TopologicalFour.InfiniteCyclic.eq_of_discPolar_eq`: the coordinates exist and are unique off
  the centre.
* `TopologicalFour.InfiniteCyclic.discPolar_jacobian_pos`: their Jacobian is positive.
-/

open Real Set
open scoped InnerProductSpace

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {c x : EuclideanSpace ℝ (Fin 2)} {t s : ℝ}

/-- The point with radial coordinate `t` and angle `s` about `c`. -/
def discPolar (c : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • c + t • !₂[cos s, sin s]

/-- A point of the circle in coordinates. -/
theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]

/-- The circle is parametrised by the angle. -/
theorem norm_circlePoint (s : ℝ) : ‖(!₂[cos s, sin s] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_sq_fin_two]
  simp

/-- At radial coordinate one the point is on the circle. -/
theorem discPolar_one (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    discPolar c 1 s = !₂[cos s, sin s] := by
  simp [discPolar]

/-- At radial coordinate zero the point is the centre. -/
theorem discPolar_zero (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : discPolar c 0 s = c := by
  simp [discPolar]

/-- The coordinates are periodic in the angle. -/
theorem discPolar_add_two_pi (c : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    discPolar c t (s + 2 * π) = discPolar c t s := by
  simp [discPolar]

/-- The coordinates land in the disc. -/
theorem norm_discPolar_le (hc : ‖c‖ ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℝ) :
    ‖discPolar c t s‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_circlePoint, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg c]

/-- Short of the circle the coordinates land in the open disc. -/
theorem norm_discPolar_lt (hc : ‖c‖ < 1) (h0 : 0 ≤ t) (h1 : t < 1) (s : ℝ) :
    ‖discPolar c t s‖ < 1 := by
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, norm_circlePoint, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg c]

/-- Every point of the circle has an angle in each window of length `2π`. -/
theorem exists_angle (hx : ‖x‖ = 1) (s₀ : ℝ) :
    ∃ s ∈ Ico s₀ (s₀ + 2 * π), !₂[cos s, sin s] = x := by
  set z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Complex.sq_norm,
      Complex.normSq_mk, one_pow, ← one_pow (M := ℝ) 2, ← hx, norm_sq_fin_two]
    ring
  refine ⟨toIcoMod two_pi_pos s₀ z.arg, toIcoMod_mem_Ico two_pi_pos _ _, ?_⟩
  have hs : toIcoMod two_pi_pos s₀ z.arg = z.arg - toIcoDiv two_pi_pos s₀ z.arg • (2 * π) := rfl
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have hcos : cos (toIcoMod two_pi_pos s₀ z.arg) = x 0 := by
    rw [hs, zsmul_eq_mul, cos_sub_int_mul_two_pi, Complex.cos_arg h0, hz, div_one]
  have hsin : sin (toIcoMod two_pi_pos s₀ z.arg) = x 1 := by
    rw [hs, zsmul_eq_mul, sin_sub_int_mul_two_pi, Complex.sin_arg, hz, div_one]
  ext i
  fin_cases i
  · simpa using hcos
  · simpa using hsin

/-- A point of the closed disc off the centre has polar coordinates. -/
theorem exists_discPolar_eq (hc : ‖c‖ < 1) (hx : ‖x‖ ≤ 1) (hxc : x ≠ c) (s₀ : ℝ) :
    ∃ t s, 0 < t ∧ t ≤ 1 ∧ s ∈ Ico s₀ (s₀ + 2 * π) ∧ discPolar c t s = x := by
  have hv : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  set L := 2 / ‖x - c‖ + 1
  have hL : 1 ≤ L := by
    have : 0 ≤ 2 / ‖x - c‖ := by positivity
    linarith
  have hcont : Continuous fun l : ℝ => ‖c + l • (x - c)‖ := by fun_prop
  obtain ⟨l, hl, hl1⟩ := intermediate_value_Icc hL hcont.continuousOn
    (show (1 : ℝ) ∈ Icc ‖c + (1 : ℝ) • (x - c)‖ ‖c + L • (x - c)‖ from by
      refine ⟨by simpa using hx, ?_⟩
      have h1 : ‖L • (x - c)‖ - ‖c‖ ≤ ‖c + L • (x - c)‖ := by
        have := norm_sub_le (c + L • (x - c)) c
        rw [add_sub_cancel_left] at this
        linarith
      have h2 : ‖L • (x - c)‖ = 2 + ‖x - c‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), show L = 2 / ‖x - c‖ + 1 from rfl,
          add_mul, div_mul_cancel₀ _ hv.ne', one_mul]
      linarith)
  obtain ⟨s, hs, hse⟩ := exists_angle hl1 s₀
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl.1
  refine ⟨l⁻¹, s, inv_pos.2 hl0, inv_le_one_of_one_le₀ hl.1, hs, ?_⟩
  rw [discPolar, hse, smul_add, smul_smul, inv_mul_cancel₀ hl0.ne']
  module

/-- Polar coordinates of a point are unique. -/
theorem eq_of_discPolar_eq (hc : ‖c‖ < 1) {t' s' s₀ : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (hs : s ∈ Ico s₀ (s₀ + 2 * π)) (hs' : s' ∈ Ico s₀ (s₀ + 2 * π))
    (h : discPolar c t s = discPolar c t' s') : t = t' ∧ s = s' := by
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h
  simp [discPolar] at h0 h1
  have hc2 : c 0 ^ 2 + c 1 ^ 2 < 1 := by
    rw [← norm_sq_fin_two]; nlinarith [norm_nonneg c]
  have key : ∀ {a b u v : ℝ}, 0 < a → 0 < b → a < b →
      a * (cos u - c 0) = b * (cos v - c 0) → a * (sin u - c 1) = b * (sin v - c 1) → False := by
    intro a b u v ha hb hab e0 e1
    have hu := cos_sq_add_sin_sq u
    have hv := cos_sq_add_sin_sq v
    -- `|c + μ w| = 1` at `μ = a` and `μ = b` where `w = (e^{iu} - c) / b`
    set p := (cos u - c 0) / b
    set q := (sin u - c 1) / b
    have ep : cos u = c 0 + b * p := by simp [p]; field_simp; ring
    have eq' : sin u = c 1 + b * q := by simp [q]; field_simp; ring
    have ep' : cos v = c 0 + a * p := by
      simp [p]; field_simp; linear_combination -e0
    have eq'' : sin v = c 1 + a * q := by
      simp [q]; field_simp; linear_combination -e1
    rw [ep, eq'] at hu
    rw [ep', eq''] at hv
    have hB : (b - a) * (2 * (c 0 * p + c 1 * q) + (a + b) * (p ^ 2 + q ^ 2)) = 0 := by
      linear_combination hu - hv
    have hB' := (mul_eq_zero.1 hB).resolve_left (by linarith)
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (add_nonneg (sq_nonneg p) (sq_nonneg q))]
  obtain rfl : t = t' := by
    rcases lt_trichotomy t t' with hlt | heq | hgt
    · exact (key ht ht' hlt (u := s) (v := s') (by linear_combination h0)
        (by linear_combination h1)).elim
    · exact heq
    · exact (key ht' ht hgt (u := s') (v := s) (by linear_combination -h0)
        (by linear_combination -h1)).elim
  refine ⟨rfl, ?_⟩
  have e0 : cos s = cos s' := mul_left_cancel₀ ht.ne' (by linear_combination h0)
  have e1 : sin s = sin s' := mul_left_cancel₀ ht.ne' (by linear_combination h1)
  have h2 : cos (s - s') = 1 := by
    rw [cos_sub, e0, e1]; linear_combination cos_sq_add_sin_sq s'
  linarith [(cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, hs'.2]) (by linarith [hs.2, hs'.1])).1
    h2]

/-- The Jacobian of the coordinates is positive off the centre. -/
theorem discPolar_jacobian_pos (hc : ‖c‖ < 1) (ht : 0 < t) (s : ℝ) :
    0 < (cos s - c 0) * (t * cos s) - (sin s - c 1) * (t * -sin s) := by
  have hc2 : c 0 ^ 2 + c 1 ^ 2 < 1 := by
    rw [← norm_sq_fin_two]; nlinarith [norm_nonneg c]
  have h : 0 < 1 - (c 0 * cos s + c 1 * sin s) := by
    nlinarith [cos_sq_add_sin_sq s, sq_nonneg (c 0 - cos s), sq_nonneg (c 1 - sin s)]
  nlinarith [mul_pos ht h, cos_sq_add_sin_sq s]

/-- The derivative of the coordinates in the radius. -/
theorem hasDerivAt_discPolar_left (c : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    HasDerivAt (fun t => discPolar c t s) (!₂[cos s - c 0, sin s - c 1]) t := by
  have h : HasDerivAt (fun t : ℝ => (1 - t) • c + t • !₂[cos s, sin s])
      ((-1 : ℝ) • c + (1 : ℝ) • !₂[cos s, sin s]) t :=
    (((hasDerivAt_id t).const_sub 1).smul_const c).fun_add ((hasDerivAt_id t).smul_const _)
  refine h.congr_deriv ?_
  ext i
  fin_cases i <;> simp <;> ring

/-- The derivative of the coordinates in the angle. -/
theorem hasDerivAt_discPolar_right (c : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    HasDerivAt (fun s => discPolar c t s) (!₂[t * -sin s, t * cos s]) s := by
  have h : HasDerivAt (fun s : ℝ => (!₂[cos s, sin s] : EuclideanSpace ℝ (Fin 2)))
      (!₂[-sin s, cos s]) s := by
    have hp : HasDerivAt (fun s : ℝ => ![cos s, sin s]) ![-sin s, cos s] s := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using hasDerivAt_cos s
      · simpa using hasDerivAt_sin s
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt s hp
  refine ((h.const_smul t).const_add ((1 - t) • c)).congr_deriv ?_
  ext i
  fin_cases i <;> simp

end TopologicalFour.InfiniteCyclic
