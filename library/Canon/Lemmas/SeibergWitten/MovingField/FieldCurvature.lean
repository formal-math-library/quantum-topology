/-
The curvature of solutions of the Seiberg-Witten equations for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The curvature for a large field that varies

A field without zeros on `ℂ × ℂ` is the square of a spinor, the vacuum. It gives a complex structure
at each point. We compare the curvature of a solution with this structure: it is nearly of type
`(1, 1)`, its trace is given by the length of the spinor along the vacuum, and its values on complex
lines are at most the excess.

## Main results

* `SeibergWitten.MovingField.connectionCurvature_fieldFrame_add`: the trace.
* `SeibergWitten.MovingField.two_mul_connectionCurvature_le`: the values on complex lines.
* `SeibergWitten.MovingField.connectionCurvature_fieldStructure_sub`: the part that is not of type
  `(1, 1)`.
* `SeibergWitten.MovingField.abs_curvature_le`: the components.
-/

open Complex EmbeddedContact SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

namespace SeibergWitten.MovingField

variable {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- **The curvature** in terms of its components. -/
theorem connectionCurvature_eq (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p x y : ℂ × ℂ) :
    connectionCurvature A p x y =
      curvature A 0 1 p * (x.1.re * y.1.im - x.1.im * y.1.re) +
      curvature A 0 2 p * (x.1.re * y.2.re - x.2.re * y.1.re) +
      curvature A 0 3 p * (x.1.re * y.2.im - x.2.im * y.1.re) +
      curvature A 1 2 p * (x.1.im * y.2.re - x.2.re * y.1.im) +
      curvature A 1 3 p * (x.1.im * y.2.im - x.2.im * y.1.im) +
      curvature A 2 3 p * (x.2.re * y.2.im - x.2.im * y.2.re) := by
  have h (x : ℂ × ℂ) : x = x.1.re • axis 0 + x.1.im • axis 1 + x.2.re • axis 2 +
      x.2.im • axis 3 := by
    ext <;> simp [axis]
  have h1 (x y : ℂ × ℂ) : fderiv ℝ A p x y =
      fderiv ℝ A p (x.1.re • axis 0 + x.1.im • axis 1 + x.2.re • axis 2 + x.2.im • axis 3)
        (y.1.re • axis 0 + y.1.im • axis 1 + y.2.re • axis 2 + y.2.im • axis 3) := by
    rw [← h, ← h]
  simp only [connectionCurvature, curvature]
  rw [h1 x y, h1 y x]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem turn_eq (a b : ℂ) (x : ℂ × ℂ) :
    turn a b x = (conj a * x.1 + b * conj x.2, conj a * x.2 - b * conj x.1) := rfl

/-- The turned basis is complex linear for the structure given by the field. -/
theorem fieldStructure_turn (h : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) (x : ℂ × ℂ) :
    fieldStructure s t p (turn (s p) (t p) x) = turn (s p) (t p) (I • x) := by
  have h0 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := conj_mul' (s p)
  have h2 := conj_mul' (t p)
  ext
  · simp [fieldStructure, turn_eq]
    field_simp
    rw [← h1, ← h2]
    ring
  · simp [fieldStructure, turn_eq]
    field_simp
    rw [← h1, ← h2]
    ring

/-- Each vector is a combination of the turned basis. -/
theorem turn_inverse {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≠ 0) (y : ℂ × ℂ) :
    turn a b ((‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ • (a * y.1 - b * conj y.2, a * y.2 + b * conj y.1)) = y := by
  have h0 : (‖a‖ ^ 2 + ‖b‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := conj_mul' a
  have h2 := conj_mul' b
  ext1
  · simp [turn_eq]
    field_simp
    rw [← h1, ← h2]
    ring
  · simp [turn_eq]
    field_simp
    rw [← h1, ← h2]
    ring

/-- The length of a turned vector. -/
theorem norm_sq_turn (a b : ℂ) (x : ℂ × ℂ) : ‖(turn a b x).1‖ ^ 2 + ‖(turn a b x).2‖ ^ 2 =
    (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
  simp only [turn_eq, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- The trace of the curvature in a turned basis. -/
theorem connectionCurvature_turn_add (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) (a b : ℂ) :
    connectionCurvature A p (turn a b (1, 0)) (turn a b (I, 0)) +
      connectionCurvature A p (turn a b (0, 1)) (turn a b (0, I)) =
        (‖a‖ ^ 2 - ‖b‖ ^ 2) * (curvature A 0 1 p + curvature A 2 3 p) +
          2 * (conj a * b).re * (curvature A 0 3 p + curvature A 1 2 p) -
            2 * (conj a * b).im * (curvature A 0 2 p - curvature A 1 3 p) := by
  simp only [connectionCurvature_eq, turn_eq, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- The curvature on complex lines in a turned basis. -/
theorem two_mul_connectionCurvature_turn (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) (a b : ℂ)
    (x : ℂ × ℂ) : 2 * connectionCurvature A p (turn a b x) (turn a b (I • x)) =
      (connectionCurvature A p (turn a b (1, 0)) (turn a b (I, 0)) +
        connectionCurvature A p (turn a b (0, 1)) (turn a b (0, I))) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) +
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (antiSelfDual A p 0 * (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2) -
        antiSelfDual A p 1 * (2 * (conj x.1 * x.2).im) +
          antiSelfDual A p 2 * (2 * (conj x.1 * x.2).re)) := by
  rw [connectionCurvature_turn_add]
  simp only [connectionCurvature_eq, turn_eq, ← normSq_eq_norm_sq, normSq_apply,
    antiSelfDual]
  simp
  ring

/-- The part of the curvature that is not of type `(1, 1)`, in a turned basis. -/
theorem connectionCurvature_turn_sub (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) (a b : ℂ)
    (x y : ℂ × ℂ) : connectionCurvature A p (turn a b (I • x)) (turn a b (I • y)) -
      connectionCurvature A p (turn a b x) (turn a b y) =
        -(conj (a ^ 2 * (curvature A 0 2 p - curvature A 1 3 p +
            I * (curvature A 0 3 p + curvature A 1 2 p)) +
          b ^ 2 * (curvature A 0 2 p - curvature A 1 3 p -
            I * (curvature A 0 3 p + curvature A 1 2 p)) -
          2 * I * a * b * (curvature A 0 1 p + curvature A 2 3 p)) *
            (x.1 * y.2 - x.2 * y.1)).re := by
  simp only [connectionCurvature_eq, turn_eq]
  simp [pow_two]
  ring

/-- **The curvature** is bounded by its components. -/
theorem abs_connectionCurvature_le {B : ℝ} (h : ∀ i j, |curvature A i j p| ≤ B) (x y : ℂ × ℂ) :
    |connectionCurvature A p x y| ≤ 12 * B * ‖x‖ * ‖y‖ := by
  have hx (z : ℂ × ℂ) : |z.1.re| ≤ ‖z‖ ∧ |z.1.im| ≤ ‖z‖ ∧ |z.2.re| ≤ ‖z‖ ∧ |z.2.im| ≤ ‖z‖ :=
    ⟨(abs_re_le_norm _).trans (norm_fst_le z), (abs_im_le_norm _).trans (norm_fst_le z),
      (abs_re_le_norm _).trans (norm_snd_le z), (abs_im_le_norm _).trans (norm_snd_le z)⟩
  obtain ⟨x0, x1, x2, x3⟩ := hx x
  obtain ⟨y0, y1, y2, y3⟩ := hx y
  have h1 {a b c d k : ℝ} (ha : |a| ≤ ‖x‖) (hb : |b| ≤ ‖y‖) (hc : |c| ≤ ‖x‖) (hd : |d| ≤ ‖y‖)
      (hk : |k| ≤ B) : |k * (a * b - c * d)| ≤ 2 * B * ‖x‖ * ‖y‖ := by
    have h2 : |a * b| ≤ ‖x‖ * ‖y‖ := abs_mul a b ▸ mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    have h3 : |c * d| ≤ ‖x‖ * ‖y‖ := abs_mul c d ▸ mul_le_mul hc hd (abs_nonneg _) (norm_nonneg _)
    rw [abs_mul]
    refine (mul_le_mul hk ((abs_sub _ _).trans (add_le_add h2 h3)) (abs_nonneg _)
      ((abs_nonneg _).trans hk)).trans_eq (by ring)
  rw [connectionCurvature_eq]
  have k1 := h1 x0 y1 x1 y0 (h 0 1)
  have k2 := h1 x0 y2 x2 y0 (h 0 2)
  have k3 := h1 x0 y3 x3 y0 (h 0 3)
  have k4 := h1 x1 y2 x2 y1 (h 1 2)
  have k5 := h1 x1 y3 x3 y1 (h 1 3)
  have k6 := h1 x2 y3 x3 y2 (h 2 3)
  rw [abs_le] at *
  constructor <;> linarith

/-- The length of the spinor in terms of its parts. -/
theorem norm_sq_add_norm_sq_eq (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 =
    (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * ‖firstPart s t α β p‖ ^ 2 +
      ‖secondPart s t α β p‖ ^ 2 / (‖s p‖ ^ 2 + ‖t p‖ ^ 2) := by
  have h1 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) =
      ‖conj (s p) * α p + conj (t p) * β p‖ ^ 2 + ‖secondPart s t α β p‖ ^ 2 := by
    simp only [secondPart, ← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  rw [firstPart, norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_pow]
  field_simp
  linarith

/-- The defect in terms of the parts of the spinor. -/
theorem defect_eq (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) : defect s t α β p =
    (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (1 - ‖firstPart s t α β p‖ ^ 2) -
      ‖secondPart s t α β p‖ ^ 2 / (‖s p‖ ^ 2 + ‖t p‖ ^ 2) := by
  rw [defect, norm_sq_add_norm_sq_eq (α := α) (β := β) hm]
  ring

section Solution

variable {κ : ℝ} {U : Set (ℂ × ℂ)}

section Field

variable {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} (h : IsSolutionOn κ c w U A α β) (hp : p ∈ U)
include h hp

/-- The components of the curvature which are given by the equations. -/
theorem curvature_add_eq : curvature A 0 1 p + curvature A 2 3 p =
      κ * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c p) ∧
    curvature A 0 2 p - curvature A 1 3 p = -(2 * κ * (conj (α p) * β p - w p).im) ∧
    curvature A 0 3 p + curvature A 1 2 p = 2 * κ * (conj (α p) * β p - w p).re := by
  have h1 := h.curvature_eq p hp
  refine ⟨h.trace_eq p hp, ?_, ?_⟩
  · have h2 := congrArg re h1
    simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h2
    simp at h2
    simp [curvature, axis]
    exact h2
  · have h2 := congrArg im h1
    simp at h2
    simp [curvature, axis]
    linarith

/-- **The components of the curvature** are bounded by the part that the equations do not determine
and by the difference between the square of the spinor and the field. -/
theorem abs_curvature_le_add (hκ : 0 ≤ κ) {N : ℝ}
    (hN : |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c p| ≤ N) (hN' : 2 * ‖conj (α p) * β p - w p‖ ≤ N)
    (i j : Fin 4) :
    |curvature A i j p| ≤ √(1 + ∑ k, antiSelfDual A p k ^ 2) + κ * N := by
  obtain ⟨h1, h2, h3⟩ := curvature_add_eq h hp
  set B := √(1 + ∑ k, antiSelfDual A p k ^ 2)
  have hB (k : Fin 3) : |antiSelfDual A p k| ≤ B := by
    refine Real.abs_le_sqrt ?_
    have := Finset.single_le_sum (f := fun k => antiSelfDual A p k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)
    exact le_add_of_nonneg_of_le zero_le_one this
  have hκN (x : ℝ) (hx : |x| ≤ N) : |κ * x| ≤ κ * N := by
    rw [abs_mul, abs_of_nonneg hκ]
    gcongr
  have k1 : |curvature A 0 1 p + curvature A 2 3 p| ≤ κ * N := h1 ▸ hκN _ hN
  have k2 : |curvature A 0 2 p - curvature A 1 3 p| ≤ κ * N := by
    rw [h2, abs_neg, mul_comm 2, mul_assoc]
    refine hκN _ ?_
    rw [abs_mul, abs_two]
    linarith [abs_im_le_norm (conj (α p) * β p - w p)]
  have k3 : |curvature A 0 3 p + curvature A 1 2 p| ≤ κ * N := by
    rw [h3, mul_comm 2, mul_assoc]
    refine hκN _ ?_
    rw [abs_mul, abs_two]
    linarith [abs_re_le_norm (conj (α p) * β p - w p)]
  have f1 : |curvature A 0 1 p - curvature A 2 3 p| ≤ B := hB 0
  have f2 : |curvature A 0 2 p + curvature A 1 3 p| ≤ B := hB 1
  have f3 : |curvature A 0 3 p - curvature A 1 2 p| ≤ B := hB 2
  have h0 (i : Fin 4) : curvature A i i p = 0 := sub_self _
  have hs (i j : Fin 4) : curvature A j i p = -curvature A i j p := (neg_sub _ _).symm
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rw [abs_le] at *
  have hN0 : 0 ≤ κ * N := by linarith
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;> constructor <;> linarith

/-- **The components of the curvature** are bounded by the part that the equations do not determine
and the lengths of the spinor and the field. -/
theorem abs_curvature_le_field (hκ : 0 ≤ κ) (i j : Fin 4) : |curvature A i j p| ≤
    √(1 + ∑ k, antiSelfDual A p k ^ 2) +
      κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 + √(c p ^ 2 + 4 * ‖w p‖ ^ 2)) := by
  have h1 : |c p| ≤ √(c p ^ 2 + 4 * ‖w p‖ ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have h2 : 2 * ‖w p‖ ≤ √(c p ^ 2 + 4 * ‖w p‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (c p)])
  rw [abs_le] at h1
  refine abs_curvature_le_add h hp hκ (abs_le.2 ⟨?_, ?_⟩) ?_ i j
  · linarith [sq_nonneg ‖α p‖]
  · linarith [sq_nonneg ‖β p‖]
  · have h3 := norm_sub_le (conj (α p) * β p) (w p)
    rw [norm_mul, norm_conj] at h3
    linarith [sq_nonneg (‖α p‖ - ‖β p‖)]

end Field

variable (h : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β)
  (hp : p ∈ U)
include h hp

/-- **The trace of the curvature** in the turned basis. -/
theorem connectionCurvature_turn_add_eq :
    connectionCurvature A p (turn (s p) (t p) (1, 0)) (turn (s p) (t p) (I, 0)) +
      connectionCurvature A p (turn (s p) (t p) (0, 1)) (turn (s p) (t p) (0, I)) =
        -(κ * ((‖s p‖ ^ 2 + ‖t p‖ ^ 2) * defect s t α β p + 2 * ‖secondPart s t α β p‖ ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := curvature_add_eq h hp
  rw [connectionCurvature_turn_add, h1, h2, h3]
  simp only [defect, secondPart, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- **The trace of the curvature** in the basis given by the field. -/
theorem connectionCurvature_fieldFrame_add (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) :
    connectionCurvature A p (fieldFrame s t p (1, 0)) (fieldFrame s t p (I, 0)) +
      connectionCurvature A p (fieldFrame s t p (0, 1)) (fieldFrame s t p (0, I)) =
        -(κ * (1 - ‖firstPart s t α β p‖ ^ 2 +
          ‖secondPart s t α β p‖ ^ 2 / (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2)) := by
  have h1 (c : ℝ) (x y : ℂ × ℂ) :
      connectionCurvature A p (c • x) (c • y) = c ^ 2 * connectionCurvature A p x y := by
    simp only [connectionCurvature, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [fieldFrame, smul_apply, h1]
  rw [← mul_add, connectionCurvature_turn_add_eq h hp, defect_eq hm]
  field_simp
  ring

/-- **The curvature on complex lines** is at most the excess. -/
theorem two_mul_connectionCurvature_le (hκ : 0 ≤ κ) (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) (y : ℂ × ℂ) :
    2 * connectionCurvature A p y (fieldStructure s t p y) ≤
      excess s t α β A κ p * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) := by
  rw [← turn_inverse hm y]
  generalize (‖s p‖ ^ 2 + ‖t p‖ ^ 2)⁻¹ •
    (s p * y.1 - t p * conj y.2, s p * y.2 + t p * conj y.1) = x
  rw [fieldStructure_turn hm, two_mul_connectionCurvature_turn,
    connectionCurvature_turn_add_eq h hp, norm_sq_turn, excess]
  have h0 : 0 ≤ ‖s p‖ ^ 2 + ‖t p‖ ^ 2 := by positivity
  have h1 : antiSelfDual A p 0 * (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2) - antiSelfDual A p 1 *
      (2 * (conj x.1 * x.2).im) + antiSelfDual A p 2 * (2 * (conj x.1 * x.2).re) ≤
        √(1 + ∑ k, antiSelfDual A p k ^ 2) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    have h2 : (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ^ 2 = (‖x.1‖ ^ 2 - ‖x.2‖ ^ 2) ^ 2 +
        (2 * (conj x.1 * x.2).im) ^ 2 + (2 * (conj x.1 * x.2).re) ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply]
      simp
      ring
    rw [h2]
    generalize ‖x.1‖ ^ 2 - ‖x.2‖ ^ 2 = a
    generalize 2 * (conj x.1 * x.2).im = b
    generalize 2 * (conj x.1 * x.2).re = c
    nlinarith [sq_nonneg (antiSelfDual A p 0 * b + antiSelfDual A p 1 * a),
      sq_nonneg (antiSelfDual A p 0 * c - antiSelfDual A p 2 * a),
      sq_nonneg (antiSelfDual A p 1 * c + antiSelfDual A p 2 * b), sq_nonneg a, sq_nonneg b,
      sq_nonneg c]
  have h2 : 0 ≤ κ * (2 * ‖secondPart s t α β p‖ ^ 2) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 h0]

/-- The curvature on the two factors. -/
theorem connectionCurvature_fieldStructure_add (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) :
    (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (connectionCurvature A p (1, 0) (fieldStructure s t p (1, 0)) +
      connectionCurvature A p (0, 1) (fieldStructure s t p (0, 1))) =
        -(κ * ((‖s p‖ ^ 2 + ‖t p‖ ^ 2) * defect s t α β p + 2 * ‖secondPart s t α β p‖ ^ 2)) -
          2 * (conj (s p) * t p).im * antiSelfDual A p 1 := by
  rw [← connectionCurvature_turn_add_eq h hp, connectionCurvature_turn_add]
  have h1 (c : ℝ) (x y : ℂ × ℂ) :
      connectionCurvature A p x (c • y) = c * connectionCurvature A p x y := by
    simp only [connectionCurvature, map_smul, smul_apply, smul_eq_mul]
    ring
  have h2 (x : ℂ × ℂ) : fieldStructure s t p x = (‖s p‖ ^ 2 + ‖t p‖ ^ 2)⁻¹ •
      (I * ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) * x.1 - 2 * conj (s p) * t p * conj x.2),
        I * ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) * x.2 + 2 * conj (s p) * t p * conj x.1)) := by
    ext1 <;> simp [fieldStructure] <;> ring
  rw [h2, h2, h1, h1, ← mul_add, mul_inv_cancel_left₀ hm]
  simp only [connectionCurvature_eq, antiSelfDual, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- **The part of the curvature that is not of type** `(1, 1)`. -/
theorem connectionCurvature_fieldStructure_sub (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) (x y : ℂ × ℂ) :
    connectionCurvature A p (fieldStructure s t p x) (fieldStructure s t p y) -
      connectionCurvature A p x y = κ * (-(2 * I) * conj (s p ^ 2 * (x.1 * y.2 - x.2 * y.1) +
        s p * t p * (x.1 * conj y.1 - conj x.1 * y.1 + x.2 * conj y.2 - conj x.2 * y.2) +
        t p ^ 2 * (conj x.1 * conj y.2 - conj x.2 * conj y.1)) / (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) *
          (conj (firstPart s t α β p) * secondPart s t α β p)).re := by
  obtain ⟨h1, h2, h3⟩ := curvature_add_eq h hp
  have h0 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hm
  have e1 : s p ^ 2 * (curvature A 0 2 p - curvature A 1 3 p +
      I * (curvature A 0 3 p + curvature A 1 2 p)) + t p ^ 2 * (curvature A 0 2 p -
        curvature A 1 3 p - I * (curvature A 0 3 p + curvature A 1 2 p)) -
      2 * I * s p * t p * (curvature A 0 1 p + curvature A 2 3 p) =
        2 * κ * I * ((s p * conj (α p) + t p * conj (β p)) * secondPart s t α β p) := by
    have k1 : (curvature A 0 1 p + curvature A 2 3 p : ℂ) = κ * (conj (α p) * α p -
        conj (β p) * β p - (conj (s p) * s p - conj (t p) * t p)) := by
      simp only [conj_mul']
      exact_mod_cast h1
    have k2 (z : ℂ) : -(2 * κ * z.im) + I * (2 * κ * z.re) = 2 * κ * I * z := by
      conv_rhs => rw [← re_add_im z]
      linear_combination (-2 * κ * z.im) * I_sq
    have k3 (z : ℂ) : -(2 * κ * z.im) - I * (2 * κ * z.re) = -(2 * κ * I * conj z) := by
      conv_rhs => rw [← re_add_im z, map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]
      linear_combination (-2 * κ * z.im) * I_sq
    have k4 : (curvature A 0 2 p - curvature A 1 3 p : ℂ) =
        -(2 * κ * (conj (α p) * β p - conj (s p) * t p).im) := by exact_mod_cast h2
    have k5 : (curvature A 0 3 p + curvature A 1 2 p : ℂ) =
        2 * κ * (conj (α p) * β p - conj (s p) * t p).re := by exact_mod_cast h3
    rw [k1, k4, k5, k2, k3, secondPart]
    simp only [map_sub, map_mul, conj_conj]
    ring
  conv_lhs => rw [← turn_inverse hm x, ← turn_inverse hm y]
  rw [fieldStructure_turn hm, fieldStructure_turn hm, connectionCurvature_turn_sub, e1, firstPart,
    ← conj_re, ← neg_re, ← re_ofReal_mul]
  congr 1
  simp
  field_simp
  ring

/-- **The components of the curvature** are bounded by the part that the equations do not determine
and the lengths of the spinors. -/
theorem abs_curvature_le (hκ : 0 ≤ κ) (i j : Fin 4) : |curvature A i j p| ≤
    √(1 + ∑ k, antiSelfDual A p k ^ 2) +
      κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 + (‖s p‖ ^ 2 + ‖t p‖ ^ 2)) := by
  refine (abs_curvature_le_field h hp hκ i j).trans_eq ?_
  rw [norm_mul, norm_conj, ← Real.sqrt_sq (by positivity : 0 ≤ ‖s p‖ ^ 2 + ‖t p‖ ^ 2)]
  ring_nf

end Solution

end SeibergWitten.MovingField
