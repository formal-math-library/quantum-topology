/-
Away from the zeros of the spinor, solutions for a large field that varies are bounded.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Decay
import Canon.Lemmas.SeibergWitten.MovingField.GradientBounds

/-!
# Bounds away from the zeros of the spinor

On `ℂ × ℂ` consider solutions of the Seiberg-Witten equations for a large field `κ (c, w)` without
zeros. Where the part of the spinor along the vacuum has no zeros, a solution is near the vacuum, if
the curvature is at most a multiple of `κ`. No bound of the mass is needed: the excess of the
curvature satisfies a maximum principle there.

## Main result

* `SeibergWitten.MovingField.exists_le_of_half_le`
-/

open Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.MovingField

/-- The exponential function decays faster than a square. -/
private theorem mul_exp_neg_le {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 < x) :
    κ * Real.exp (-(√κ * x)) ≤ 2 / x ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ √κ * x)
  rw [mul_pow, Real.sq_sqrt hκ] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have : 0 ≤ √κ * x := by positivity
  linarith

/-- **The excess of the curvature** is bounded away from the zeros. -/
private theorem exists_excess_le_of_half_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧
    ∀ κ, 1 ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2) →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2) →
        excess s t α β A κ p ≤ K := by
  obtain ⟨Q, hQ, h1⟩ := exists_norm_sq_le D (half_pos hr)
  obtain ⟨B, hB, h2⟩ := exists_defect_nonneg D (half_pos hr)
  obtain ⟨L, hL, h3⟩ := exists_le_flatLaplacian_excess D
  refine ⟨L * (1 + Q) * |D| + 2 * (1 + |D| + B) * (128 * |D| / r ^ 2) + 1, by positivity,
    fun κ hκ {U s t α β A p} hs h hA hp hu => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hD := hs.pos (hp (mem_closedBall_self hr.le))
  rw [abs_of_pos hD]
  have hb {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have hq0 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : q ∈ U :=
    hb hq (mem_closedBall_self (half_pos hr).le)
  have h4 := le_of_le_flatLaplacian (g := excess s t α β A κ) (l := κ / D) (N := L * κ * (1 + Q))
    (B := (1 + D + B) * κ) hs.isOpen ((contDiffOn_excess hs h).of_le (by norm_cast)) (half_pos hr)
    (fun q hq => hq0 hq) (by positivity) (by positivity) (by positivity)
    (fun q hq => ?_) fun q hq h0 => ?_
  · have e1 : L * κ * (1 + Q) / (κ / D) = L * (1 + Q) * D := by field_simp
    have e2 : √(κ / D) * (r / 2) / 4 = √κ * (r / (8 * √D)) := by
      rw [Real.sqrt_div hκ0.le]
      field_simp
      norm_num
    have e3 := mul_exp_neg_le hκ0.le (x := r / (8 * √D)) (by positivity)
    have e4 : 2 / (r / (8 * √D)) ^ 2 = 128 * D / r ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hD.le]
      field_simp
      norm_num
    rw [e1, e2] at h4
    rw [e4] at e3
    have e5 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 2 * (1 + D + B))
    linarith
  · have e1 := mul_nonneg hκ0.le (h2 κ hκ hs h (hb hq))
    rw [mul_add, mul_div_cancel₀ _ hκ0.ne'] at e1
    have e2 : √(1 + ∑ k, antiSelfDual A q k ^ 2) ≤ 1 + D * κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := hA q (hq0 hq)
      have : 0 ≤ D * κ := by positivity
      linarith [add_sq 1 (D * κ)]
    rw [excess]
    have e3 : 1 + B ≤ (1 + B) * κ := le_mul_of_one_le_right (by positivity) hκ
    linarith
  · refine le_trans ?_ (h3 hκ0 hs h q (hq0 hq))
    have e1 := h1 κ hκ hs h (hb hq)
    have hm := hs.norm_sq_pos (hq0 hq)
    have e2 := hs.one_le q (hq0 hq)
    have e3 := defect_eq (α := α) (β := β) hm.ne'
    have e4 := hu q (closedBall_subset_closedBall (by linarith) hq)
    have e5 : 0 ≤ ‖secondPart s t α β q‖ ^ 2 / (‖s q‖ ^ 2 + ‖t q‖ ^ 2) := by positivity
    have e6 : (‖s q‖ ^ 2 + ‖t q‖ ^ 2) / 2 ≤ ‖α q‖ ^ 2 + ‖β q‖ ^ 2 := by
      rw [defect] at e3
      have := mul_le_mul_of_nonneg_left e4 hm.le
      linarith
    have e7 : κ / D ≤ 2 * κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := by
      rw [div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left e6 (by positivity : 0 ≤ 2 * κ * D)
      linarith [mul_le_mul_of_nonneg_left e2 hκ0.le]
    have e8 : L * κ * (1 + ‖α q‖ ^ 2 + ‖β q‖ ^ 2) ≤ L * κ * (1 + Q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_right e7 h0.le]

/-- **Bounds away from the zeros** of the spinor, from a crude bound of the curvature. -/
theorem exists_le_of_half_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2) →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2) →
        κ * |defect s t α β p| ≤ K ∧ κ * ‖secondPart s t α β p‖ ≤ K ∧
          gradientSq A α p + gradientSq A β p ≤ K ∧ ∀ i j, |curvature A i j p| ≤ K := by
  obtain ⟨Q, hQ, h1⟩ := exists_norm_sq_le D (half_pos hr)
  obtain ⟨E, hE, h2⟩ := exists_excess_le_of_half_le D (half_pos hr)
  set D' := 1 + |D| + Q + 2 * D ^ 2 + E
  obtain ⟨B, hB, hDB, h3⟩ := exists_isBoundedAt_of_isSizedSolution D' (r := r / 8) (by positivity)
  obtain ⟨C, hC, h4⟩ := exists_le_exp D' B
  set X := C * (128 * C ^ 2 / r ^ 2 + 1)
  have hX : 0 < X := by positivity
  set Y := B + 2 * D ^ 2 * X
  have hY : 0 < Y := by positivity
  refine ⟨B + C + X + Y + B * (Y + B) + 1, by positivity,
    fun κ hκ {U s t α β A p} hs h hA hp hu => ?_⟩
  have hYB : 0 ≤ B * (Y + B) := by positivity
  have hκB : B ≤ κ := by linarith
  have hD' : 1 ≤ D' := by
    have := abs_nonneg D
    have := sq_nonneg D
    linarith
  have hκ1 : 1 ≤ κ := hD'.trans (hDB.trans hκB)
  have hκ0 : 0 < κ := by linarith
  have hpp := mem_closedBall_self (x := p) hr.le
  have hb {q : ℂ × ℂ} (hq : q ∈ ball p (r / 2)) : closedBall q (r / 2) ⊆ closedBall p r :=
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hq])
  have hq0 {q : ℂ × ℂ} (hq : q ∈ ball p (r / 2)) : q ∈ U :=
    hp (hb hq (mem_closedBall_self (half_pos hr).le))
  have h5 : IsSizedSolution s t α β A D' κ (ball p (r / 2)) := by
    have := abs_nonneg D
    have := sq_nonneg D
    refine ⟨(hs.mono (by linarith [le_abs_self D])).subset isOpen_ball fun q hq => hq0 hq,
      h.subset fun q hq => hq0 hq, fun q hq => ?_, fun q hq i j => ?_⟩
    · refine (h2 κ hκ1 hs h hA ((hb hq).trans hp) fun x hx => hu x (hb hq hx)).trans ?_
      have e1 : 1 ≤ √κ := Real.one_le_sqrt.2 hκ1
      exact (by linarith : E ≤ D').trans (le_mul_of_one_le_right (by linarith) e1)
    · refine (abs_curvature_le h (hq0 hq) hκ0.le i j).trans ?_
      have e1 := mul_le_mul_of_nonneg_left (h1 κ hκ1 hs h ((hb hq).trans hp)) hκ0.le
      have e2 := mul_le_mul_of_nonneg_left (hs.norm_sq_le (hq0 hq)) hκ0.le
      have e3 : √(1 + ∑ k, antiSelfDual A q k ^ 2) ≤ 1 + |D| * κ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have e4 := hA q (hq0 hq)
        rw [mul_pow, ← sq_abs D, ← mul_pow] at e4
        have : 0 ≤ |D| * κ := by positivity
        linarith [add_sq 1 (|D| * κ)]
      have e4 : 0 ≤ E * κ := by positivity
      linarith
  have h6 {q : ℂ × ℂ} (hq : q ∈ ball p (r / 4)) : IsBoundedAt s t α β A B κ q :=
    h3 κ hκB h5 fun x hx => by
      have := dist_triangle x q p
      rw [mem_closedBall] at hx
      rw [mem_ball] at hq ⊢
      linarith
  have h7 : ball p (r / 4) ⊆ ball p (r / 2) := ball_subset_ball (by linarith)
  obtain ⟨h8, h9⟩ := h4 κ (by linarith) (h5.isVacuumOn.subset isOpen_ball h7)
    (h5.isSolutionOn.subset h7) (fun q hq => h6 hq) (r := r / 8) (p := p) (by positivity)
    (closedBall_subset_ball (by linarith))
    fun q hq => hu q (closedBall_subset_closedBall (by linarith) hq)
  have h10 : κ * Real.exp (-(√κ * (r / 8) / C)) ≤ 128 * C ^ 2 / r ^ 2 := by
    have e1 := mul_exp_neg_le hκ0.le (x := r / 8 / C) (by positivity)
    rw [← mul_div_assoc] at e1
    refine e1.trans_eq ?_
    field_simp
    norm_num
  have h11 : κ * (1 - ‖firstPart s t α β p‖ ^ 2) ≤ X := by
    refine (mul_le_mul_of_nonneg_left h8 hκ0.le).trans ?_
    have e1 : κ * (C * (Real.exp (-(√κ * (r / 8) / C)) + 1 / κ)) =
        C * (κ * Real.exp (-(√κ * (r / 8) / C)) + 1) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have h12 := h6 (mem_ball_self (by positivity : 0 < r / 4))
  have h13 : 0 ≤ κ * defect s t α β p + B := by
    have := mul_nonneg hκ0.le h12.defect_nonneg
    rwa [mul_add, mul_div_cancel₀ _ hκ0.ne'] at this
  have h14 : κ * defect s t α β p ≤ 2 * D ^ 2 * X := by
    have hm := hs.norm_sq_pos (hp hpp)
    rw [defect_eq hm.ne']
    have e1 : 0 ≤ κ * (‖secondPart s t α β p‖ ^ 2 / (‖s p‖ ^ 2 + ‖t p‖ ^ 2)) := by positivity
    have e2 := mul_le_mul_of_nonneg_left h11 hm.le
    have e3 := mul_le_mul_of_nonneg_right (hs.norm_sq_le (hp hpp)) hX.le
    linarith
  have h15 : B * (κ * defect s t α β p + B) ≤ B * (Y + B) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  refine ⟨?_, ?_, ?_, fun i j => ?_⟩
  · have e1 : κ * |defect s t α β p| ≤ Y := by
      rw [← abs_of_pos hκ0, ← abs_mul]
      exact abs_le.2 ⟨by linarith [show 0 ≤ 2 * D ^ 2 * X by positivity], by linarith⟩
    linarith
  · have e1 := mul_le_mul_of_nonneg_left h12.secondPart_le hκ0.le
    have e2 : κ * (B * (defect s t α β p + B / κ)) = B * (κ * defect s t α β p + B) := by
      field_simp
    rw [e2] at e1
    linarith [sq_nonneg (κ * ‖secondPart s t α β p‖ - 1 / 2)]
  · have e2 : B * κ * (defect s t α β p + B / κ) = B * (κ * defect s t α β p + B) := by
      field_simp
    have e1 := h12.gradientSq_le
    rw [e2] at e1
    linarith
  · refine (h9 i j).trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add_left h10 1) hC.le
    linarith

end SeibergWitten.MovingField
