/-
The length of a solution of the Seiberg-Witten equations far from its zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureNearZeros
import Canon.Lemmas.SeibergWitten.MovingField.Decay
import Canon.Lemmas.SeibergWitten.MovingField.GradientBounds

/-!
# The length of the spinor far from its zeros

A field without zeros is the square of a vacuum, which is unique up to a phase. So the length of the
part of a spinor along the vacuum depends on the field only. For a solution and a large parameter
this length is nearly one at a fixed distance from the points where it is small.

## Main results

* `SeibergWitten.MovingField.norm_firstPart_eq`: other vacua of the same field.
* `SeibergWitten.MovingField.IsThickSolution.congr`: solutions with bounded mass, for another vacuum
  of the same field.
* `SeibergWitten.MovingField.exists_abs_norm_firstPart_sub_one_le`: far from the zeros.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set SeibergWitten.ZeroLine Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {s t s' t' α β : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- Vacua of the same field have the same length. -/
theorem norm_sq_eq_of_field_eq (hc : ‖s' p‖ ^ 2 - ‖t' p‖ ^ 2 = ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
    (hw : conj (s' p) * t' p = conj (s p) * t p) :
    ‖s' p‖ ^ 2 = ‖s p‖ ^ 2 ∧ ‖t' p‖ ^ 2 = ‖t p‖ ^ 2 := by
  have h1 := congrArg (‖·‖ ^ 2) hw
  simp only [norm_mul, norm_conj, mul_pow] at h1
  have h2 : ‖s' p‖ ^ 2 + ‖t' p‖ ^ 2 = ‖s p‖ ^ 2 + ‖t p‖ ^ 2 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).1 (by
      linear_combination (‖s' p‖ ^ 2 - ‖t' p‖ ^ 2 + (‖s p‖ ^ 2 - ‖t p‖ ^ 2)) * hc + 4 * h1)
  constructor <;> linarith

/-- The part of a spinor along another vacuum of the same field has the same length. -/
theorem norm_firstPart_eq (hc : ‖s' p‖ ^ 2 - ‖t' p‖ ^ 2 = ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
    (hw : conj (s' p) * t' p = conj (s p) * t p) :
    ‖firstPart s' t' α β p‖ = ‖firstPart s t α β p‖ := by
  obtain ⟨h1, h2⟩ := norm_sq_eq_of_field_eq hc hw
  have h3 (s t : ℂ) : ‖conj s * α p + conj t * β p‖ ^ 2 = ‖s‖ ^ 2 * ‖α p‖ ^ 2 +
      ‖t‖ ^ 2 * ‖β p‖ ^ 2 + 2 * (conj s * t * (α p * conj (β p))).re := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
    ring
  rw [firstPart, firstPart, norm_div, norm_div, h1, h2]
  congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h3, h3, h1, h2, hw]

/-- Solutions with bounded mass, for another vacuum of the same field. -/
theorem IsThickSolution.congr {D D' κ : ℝ} {U : Set (ℂ × ℂ)} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (h : IsThickSolution s t α β A D κ U) (hκ : 0 ≤ κ) (h' : IsVacuumOn D' U s' t')
    (hU : ∀ p ∈ U, ‖s' p‖ ^ 2 - ‖t' p‖ ^ 2 = ‖s p‖ ^ 2 - ‖t p‖ ^ 2 ∧
      conj (s' p) * t' p = conj (s p) * t p) :
    IsThickSolution s' t' α β A (max D D') κ U where
  isVacuumOn := h'.mono (le_max_right _ _)
  isSolutionOn := h.isSolutionOn.congr (fun p hp => (hU p hp).1) fun p hp => (hU p hp).2
  integral_defect_le Q hQ hQU := by
    refine le_trans (le_of_eq ?_) ((h.integral_defect_le Q hQ hQU).trans (le_max_left _ _))
    refine setIntegral_congr_fun hQ.measurableSet fun p hp => ?_
    obtain ⟨h1, h2⟩ := norm_sq_eq_of_field_eq (hU p (hQU hp)).1 (hU p (hQU hp)).2
    simp only [defect, h1, h2]
  integral_curvature_le Q hQ hQU := (h.integral_curvature_le Q hQ hQU).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ)

/-- **Far from its zeros** the part of the spinor along the field has nearly the length one. -/
theorem exists_abs_norm_firstPart_sub_one_le (D : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, IsThickSolution s t α β A D κ U →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, 3 / 4 ≤ ‖firstPart s t α β q‖ ^ 2) →
        |‖firstPart s t α β p‖ - 1| ≤ ε := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_isBoundedAt D (half_pos hr)
  obtain ⟨K₂, hK₂, h2⟩ := exists_le_exp D K₁
  have h3 : Tendsto (fun κ : ℝ => √κ * (r / 4) / K₂) atTop atTop :=
    (Real.tendsto_sqrt_atTop.atTop_mul_const (by positivity)).atTop_div_const hK₂
  have h4 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).add
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun κ : ℝ => 1 / κ) atTop (𝓝 0))).const_mul
      K₂
  rw [add_zero, mul_zero] at h4
  obtain ⟨K₃, h5⟩ := eventually_atTop.1 (h4.eventually_lt_const hε)
  refine ⟨max (max K₁ K₂) (max K₃ (max (K₁ * D) (K₁ * D / ε))),
    hK₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)), fun κ hκ U s t α β A p hx hp hq => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ := (max_le_iff.1 hκ).imp max_le_iff.1
    fun h => (max_le_iff.1 h).imp id max_le_iff.1
  have hκ0 : 0 < κ := hK₁.trans_le k1
  have h6 {q : ℂ × ℂ} (hq : q ∈ ball p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hq])).trans hp
  have h7 : ball p (r / 2) ⊆ U := fun q hq => h6 hq (mem_closedBall_self (half_pos hr).le)
  have h8 := (h2 κ k2 (hx.isVacuumOn.subset isOpen_ball h7) (hx.isSolutionOn.subset h7)
    (fun q hq => h1 κ k1 hx (h6 hq)) (by positivity : 0 ≤ r / 4)
    (closedBall_subset_ball (by linarith)) fun q hq' => le_trans (by norm_num)
      (hq q (closedBall_subset_closedBall (by linarith) hq'))).1.trans (h5 κ k3).le
  obtain ⟨-, -, -, h9, -⟩ := (h1 κ k1 hx (h6 (mem_ball_self (half_pos hr)))).sizes hx.isVacuumOn
    (hp (mem_closedBall_self hr.le)) hκ0 k4
  rw [div_le_iff₀ hε] at k5
  have h10 := le_of_mul_le_mul_left (h9.trans k5) hκ0
  have h11 := norm_nonneg (firstPart s t α β p)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end SeibergWitten.MovingField
