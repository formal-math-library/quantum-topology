/-
A partition of unity along the sheets of a curve near an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The shares of the sheets

The weights of the sheets of a holomorphic curve near an end give a partition of unity. It changes
slowly along the sheets, and every function of it lives where the mean slope of the sheets is close
to the slope of one sheet.

## Main definition

* `SeibergWitten.VortexEnd.sheetShare`: the partition of unity.

## Main results

* `SeibergWitten.VortexEnd.abs_fderiv_sheetShare_le`: its derivatives.
* `SeibergWitten.VortexEnd.sheetShare_mul_le`: the slopes on its support.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S ρ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {p : ℂ × ℂ}

/-- The weights are positive. -/
theorem sheetWeight_pos (hρ : 0 < ρ) (b z : ℂ) (i : Fin m) : 0 < sheetWeight ρ a b z i := by
  rw [sheetWeight]
  positivity

/-- The derivatives of the weights. -/
theorem hasFDerivAt_sheetWeight (hρ : 0 < ρ) (ha : ∀ i, DifferentiableAt ℂ (a i) p.1) (i : Fin m) :
    DifferentiableAt ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 i) p ∧ ∀ v w : ℂ,
      fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 i) p (v, w) =
        -(sheetWeight ρ a p.1 p.2 i ^ 2 * (2 * ⟪p.2 - a i p.1, w - v * deriv (a i) p.1⟫)) := by
  have h1 := ((ha i).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p hasFDerivAt_fst
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fun_sub h1).norm_sq.add_const (ρ ^ 2)⁻¹
  have h3 : ‖p.2 - a i p.1‖ ^ 2 + (ρ ^ 2)⁻¹ ≠ 0 := by positivity
  have h4 := (hasDerivAt_inv h3).comp_hasFDerivAt p h2
  refine ⟨h4.differentiableAt, fun v w => ?_⟩
  refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L (v, w)) h4.fderiv).trans ?_
  simp [sheetWeight]
  exact .inl (by ring)

/-- The share of a sheet in the weights. -/
def sheetShare (ρ : ℝ) (a : Fin m → ℂ → ℂ) (i : Fin m) (p : ℂ × ℂ) : ℝ :=
  sheetWeight ρ a p.1 p.2 i / ∑ j, sheetWeight ρ a p.1 p.2 j

/-- The size of the derivatives of the weights. -/
theorem norm_sub_sq_mul_sheetWeight_le (hρ : 0 < ρ) (b z : ℂ) (i : Fin m) :
    ‖z - a i b‖ ^ 2 * sheetWeight ρ a b z i ≤ 1 ∧ sheetWeight ρ a b z i ≤ ρ ^ 2 := by
  have h1 : 0 < (ρ ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ ‖z - a i b‖ ^ 2 := sq_nonneg _
  rw [sheetWeight, ← div_eq_mul_inv]
  exact ⟨(div_le_one (by positivity)).2 (by linarith),
    inv_le_of_inv_le₀ (by positivity) (by linarith)⟩

variable (ha : ∀ i, DifferentiableAt ℂ (a i) p.1)
include ha

/-- The derivative of the share of a sheet. -/
theorem fderiv_sheetShare (hρ : 0 < ρ) (i : Fin m) (x : ℂ × ℂ) :
    fderiv ℝ (sheetShare ρ a i) p x =
      fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 i) p x / ∑ j, sheetWeight ρ a p.1 p.2 j -
        sheetWeight ρ a p.1 p.2 i *
          (∑ j, fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 j) p x) /
            (∑ j, sheetWeight ρ a p.1 p.2 j) ^ 2 := by
  have h1 (j : Fin m) := (hasFDerivAt_sheetWeight hρ ha j).1.hasFDerivAt
  have h2 : ∑ j, sheetWeight ρ a p.1 p.2 j ≠ 0 :=
    (Finset.sum_pos (fun j _ => sheetWeight_pos hρ _ _ j) ⟨i, Finset.mem_univ i⟩).ne'
  have h3 := (h1 i).fun_mul ((hasDerivAt_inv h2).comp_hasFDerivAt p
    (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h1 j))
  refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L x) h3.fderiv).trans ?_
  simp
  field_simp
  ring

/-- The share of a sheet changes slowly along the sheet. -/
theorem abs_fderiv_sheetShare_le {C : ℝ} (hC0 : 0 ≤ C) (hρ : 0 < ρ)
    (hC : ∀ i j, ‖deriv (a i) p.1 - deriv (a j) p.1‖ ≤ C * ‖a i p.1 - a j p.1‖) (i : Fin m) {v : ℂ}
    (hv : ‖v‖ ≤ 1) : |fderiv ℝ (sheetShare ρ a i) p (v, v * deriv (a i) p.1)| ≤ 4 * C * m ∧
      |fderiv ℝ (sheetShare ρ a i) p (0, v)| ≤ 4 * ρ := by
  set W := ∑ j, sheetWeight ρ a p.1 p.2 j with hW
  set x : Fin m → ℝ := fun j => ‖p.2 - a j p.1‖ with hx
  set w : Fin m → ℝ := fun j => sheetWeight ρ a p.1 p.2 j with hw
  have w0 (j : Fin m) : 0 < w j := sheetWeight_pos hρ _ _ j
  have w1 (j : Fin m) : w j ≤ W := Finset.single_le_sum (fun j _ => (w0 j).le) (Finset.mem_univ j)
  have w2 (j : Fin m) : x j ^ 2 * w j ≤ 1 ∧ w j ≤ ρ ^ 2 := norm_sub_sq_mul_sheetWeight_le hρ _ _ j
  have x0 (j : Fin m) : 0 ≤ x j := norm_nonneg _
  have W0 : 0 < W := (w0 i).trans_le (w1 i)
  have h0 (j : Fin m) (v' w' : ℂ) : |fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 j) p
      (v', w')| ≤ 2 * (w j ^ 2 * x j * ‖w' - v' * deriv (a j) p.1‖) := by
    rw [(hasFDerivAt_sheetWeight hρ ha j).2, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
      abs_two, mul_left_comm, mul_assoc]
    gcongr
    exact abs_real_inner_le_norm _ _
  constructor
  · have h1 (j : Fin m) : w i * |fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 j) p
        (v, v * deriv (a i) p.1)| ≤ 4 * C * W ^ 2 := by
      have h2 : ‖v * deriv (a i) p.1 - v * deriv (a j) p.1‖ ≤ C * (x i + x j) := by
        rw [← mul_sub, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hv).trans ((hC i j).trans
          (mul_le_mul_of_nonneg_left ?_ hC0))
        rw [norm_sub_rev, ← sub_sub_sub_cancel_left (a i p.1) (a j p.1) p.2]
        exact norm_sub_le _ _
      have h3 : w i * (w j ^ 2 * x j) * (x i + x j) ≤ 2 * W ^ 2 := by
        have h4 := mul_nonneg (w0 j).le (sq_nonneg (w j * x j - w i * x i))
        have h5 := mul_le_mul_of_nonneg_left (w2 j).1 (sq_nonneg (w j))
        have h6 := mul_le_mul_of_nonneg_left (w2 i).1 (mul_nonneg (w0 i).le (w0 j).le)
        have h7 := mul_le_mul_of_nonneg_left (w2 j).1 (mul_nonneg (w0 i).le (w0 j).le)
        have h8 := mul_le_mul (w1 i) (w1 j) (w0 j).le W0.le
        have h9 := mul_le_mul (w1 j) (w1 j) (w0 j).le W0.le
        nlinarith
      calc _ ≤ w i * (2 * (w j ^ 2 * x j * (C * (x i + x j)))) :=
            mul_le_mul_of_nonneg_left ((h0 j _ _).trans (by gcongr)) (w0 i).le
        _ = 2 * C * (w i * (w j ^ 2 * x j) * (x i + x j)) := by ring
        _ ≤ 2 * C * (2 * W ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have h2 : fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 i) p (v, v * deriv (a i) p.1) =
        0 := by
      simp [(hasFDerivAt_sheetWeight hρ ha i).2]
    rw [fderiv_sheetShare ha hρ, h2, zero_div, zero_sub, abs_neg, abs_div,
      abs_of_nonneg (sq_nonneg W), div_le_iff₀ (by positivity), abs_mul, abs_of_pos (w0 i)]
    calc _ ≤ ∑ j, w i * |fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 j) p
          (v, v * deriv (a i) p.1)| := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (w0 i).le
      _ ≤ ∑ j : Fin m, 4 * C * W ^ 2 := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by
          simp
          ring
  · have h1 (j : Fin m) : |fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 j) p (0, v)| ≤
        2 * ρ * w j := by
      have h2 : w j * x j ≤ ρ := by
        refine le_of_sq_le_sq ?_ hρ.le
        nlinarith [mul_le_mul_of_nonneg_left (w2 j).1 (w0 j).le, (w2 j).2]
      have h3 := h0 j 0 v
      rw [zero_mul, sub_zero] at h3
      calc _ ≤ 2 * (w j ^ 2 * x j * 1) := h3.trans (by gcongr)
        _ = 2 * w j * (w j * x j) := by ring
        _ ≤ 2 * w j * ρ := mul_le_mul_of_nonneg_left h2 (mul_pos two_pos (w0 j)).le
        _ = _ := by ring
    rw [fderiv_sheetShare ha hρ]
    refine (abs_sub _ _).trans ?_
    have h2 : |w i * (∑ j, fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 j) p (0, v)) /
        W ^ 2| ≤ 2 * ρ := by
      rw [abs_div, abs_of_nonneg (sq_nonneg W), div_le_iff₀ (by positivity), abs_mul,
        abs_of_pos (w0 i)]
      have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ) => h1 j)
      rw [← Finset.mul_sum] at h3
      exact (mul_le_mul (w1 i) h3 (abs_nonneg _) W0.le).trans_eq (by ring)
    have h3 : |fderiv ℝ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 i) p (0, v) / W| ≤ 2 * ρ := by
      rw [abs_div, abs_of_pos W0, div_le_iff₀ W0]
      exact (h1 i).trans (mul_le_mul_of_nonneg_left (w1 i) (by positivity))
    linarith

omit ha in
/-- Where the share of a sheet is large, the slope is close to that of the sheet. -/
theorem sheetShare_mul_le {C : ℝ} {s : ℂ} (hC : 0 ≤ C) (hρ : 0 < ρ) (i : Fin m)
    (h : ‖s‖ ≤ C * (‖p.2 - a i p.1‖ + ρ⁻¹)) :
    |sheetShare ρ a i p| ≤ 1 ∧ |sheetShare ρ a i p| * ‖s‖ ≤ 2 * C * sheetDistance ρ a p.1 p.2 := by
  set W := ∑ j, sheetWeight ρ a p.1 p.2 j with hW
  have w0 (j : Fin m) : 0 < sheetWeight ρ a p.1 p.2 j := sheetWeight_pos hρ _ _ j
  have w1 : sheetWeight ρ a p.1 p.2 i ≤ W :=
    Finset.single_le_sum (fun j _ => (w0 j).le) (Finset.mem_univ i)
  obtain ⟨w2, w3⟩ := norm_sub_sq_mul_sheetWeight_le (a := a) hρ p.1 p.2 i
  have W0 : 0 < W := (w0 i).trans_le w1
  rw [sheetShare, ← hW, abs_of_pos (div_pos (w0 i) W0)]
  refine ⟨(div_le_one W0).2 w1, ?_⟩
  set w := sheetWeight ρ a p.1 p.2 i with hw
  have h1 : w * ‖p.2 - a i p.1‖ ≤ √W := Real.le_sqrt_of_sq_le (by nlinarith [w0 i])
  have h2 : w * ρ⁻¹ ≤ √W := Real.le_sqrt_of_sq_le (by
    rw [mul_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [w0 i])
  calc _ ≤ w / W * (C * (‖p.2 - a i p.1‖ + ρ⁻¹)) :=
        mul_le_mul_of_nonneg_left h (div_pos (w0 i) W0).le
    _ = C * (w * ‖p.2 - a i p.1‖ + w * ρ⁻¹) / W := by ring
    _ ≤ C * (√W + √W) / W := by gcongr
    _ = 2 * C * (√W / W) := by ring
    _ = _ := by rw [Real.sqrt_div_self, sheetDistance]

end SeibergWitten.VortexEnd
