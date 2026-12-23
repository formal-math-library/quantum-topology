/-
Bounds for solutions that are nearly as long as the vacuum, and for their mass.
-/
import Canon.Lemmas.SeibergWitten.MovingField.AwayFromZeros

/-!
# The mass of long solutions

Where a solution for a large field is nearly as long as the vacuum, its mass, its derivatives and
its curvature are bounded. Near its zeros the equations bound the mass by two components of the
curvature, if the component of the field along the first factor is positive.

## Main results

* `SeibergWitten.MovingField.exists_le_of_defect_le`
* `SeibergWitten.MovingField.exists_mul_abs_defect_le`
-/

open Complex Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.MovingField

/-- **Bounds where the spinor is nearly as long as the vacuum**, from a crude bound of the
curvature. -/
theorem exists_le_of_defect_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2) →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, defect s t α β q ≤ ε) →
        κ * |defect s t α β p| ≤ K ∧ κ * ‖secondPart s t α β p‖ ≤ K ∧
          gradientSq A α p + gradientSq A β p ≤ K ∧ ∀ i j, |curvature A i j p| ≤ K := by
  obtain ⟨C, hC, h1⟩ := exists_secondPart_le D (half_pos hr)
  obtain ⟨K, hK, h2⟩ := exists_le_of_half_le D (half_pos hr)
  rcases le_or_gt D 0 with hD | hD
  · exact ⟨1, 1, one_pos, one_pos, fun κ _ U s t α β A p hs _ _ hp =>
      absurd (hs.pos (hp (mem_closedBall_self hr.le))) hD.not_gt⟩
  set M := 4 * D ^ 2 * C * (1 / (4 * D) + 1)
  have hM : 0 < M := by positivity
  refine ⟨1 / (4 * D), K + C + M, by positivity, by positivity,
    fun κ hκ U s t α β A p hs h hA hp hd => ?_⟩
  have hκ0 : 0 < κ := by linarith
  suffices hu : ∀ q ∈ closedBall p (r / 2), 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2 by
    obtain ⟨h3, h4, h5, h6⟩ := h2 κ (by linarith) hs h hA
      ((closedBall_subset_closedBall (by linarith)).trans hp) hu
    exact ⟨by linarith, by linarith, by linarith, fun i j => (h6 i j).trans (by linarith)⟩
  intro q hq
  have hqr : closedBall q (r / 2) ⊆ closedBall p r :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])
  have hqU : q ∈ closedBall p r := hqr (mem_closedBall_self (half_pos hr).le)
  obtain ⟨h3, h4⟩ := h1 κ (by linarith) hs h (hqr.trans hp)
  have hm := hs.norm_sq_pos (hp hqU)
  have h5 := hs.one_le q (hp hqU)
  have h6 := hd q hqU
  have h7 := defect_eq (α := α) (β := β) hm.ne'
  set m := ‖s q‖ ^ 2 + ‖t q‖ ^ 2
  set d := defect s t α β q
  have h8 : C / κ ≤ 1 := (div_le_one hκ0).2 (by linarith)
  have h9 : ‖secondPart s t α β q‖ ^ 2 ≤ 1 / (4 * D ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hκ0
    have h10 := mul_le_mul_of_nonneg_left (by linarith : d + C / κ ≤ 1 / (4 * D) + 1) hC.le
    have h11 := mul_le_mul_of_nonneg_right (h4.trans h10) (by positivity : 0 ≤ 4 * D ^ 2)
    have h12 : C * (1 / (4 * D) + 1) * (4 * D ^ 2) = M := by ring
    linarith
  have h10 : ‖secondPart s t α β q‖ ^ 2 / m ≤ 1 / (4 * D) := by
    rw [div_le_iff₀ hm]
    refine h9.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h11 : 1 / (2 * D) ≤ m / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h12 : 1 / (4 * D) + 1 / (4 * D) = 1 / (2 * D) := by
    field_simp
    norm_num
  refine le_of_mul_le_mul_left ?_ hm
  linarith

/-- **The mass is bounded by the curvature** where the component of the field along the first factor
is positive. -/
theorem exists_mul_abs_defect_le (D : ℝ) {r k₁ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) : ∃ K N : ℝ,
    0 < K ∧ 0 < N ∧ ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, IsVacuumOn D U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      closedBall p r ⊆ U → k₁ ≤ ‖s p‖ ^ 2 - ‖t p‖ ^ 2 →
      κ * |defect s t α β p| ≤ K - N * (curvature A 0 1 p + curvature A 2 3 p) := by
  obtain ⟨C, hC, h1⟩ := exists_secondPart_le D hr
  obtain ⟨B, hB, h2⟩ := exists_norm_sq_le D hr
  rcases le_or_gt D 0 with hD | hD
  · exact ⟨1, 1, one_pos, one_pos, fun κ _ U s t α β A p hs _ hp =>
      absurd (hs.pos (hp (mem_closedBall_self hr.le))) hD.not_gt⟩
  set M := k₁ * C + 2 * D ^ 2 * C + (2 * D ^ 2 + B) ^ 2 * C / (2 * k₁)
  have hM : 0 < M := by positivity
  refine ⟨C + 1 + 4 * D ^ 2 / k₁ * (M * D), 4 * D ^ 2 / k₁, by positivity, by positivity,
    fun κ hκ U s t α β A p hs h hp hk => ?_⟩
  have h0 : 0 < 4 * D ^ 2 / k₁ * (M * D) := by positivity
  have hκ0 : 0 < κ := by linarith
  have hpU := hp (mem_closedBall_self hr.le)
  obtain ⟨h3, h4⟩ := h1 κ (by linarith) hs h hp
  have h5 := h2 κ (by linarith) hs h hp
  have h6 := hs.one_le p hpU
  have h7 := hs.norm_sq_le hpU
  have h8 : curvature A 0 1 p + curvature A 2 3 p =
    κ * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - (‖s p‖ ^ 2 - ‖t p‖ ^ 2)) := h.trace_eq p hpU
  have h9 : ‖t p * α p‖ - ‖s p * β p‖ ≤ ‖secondPart s t α β p‖ := by
    rw [secondPart, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have h10 : defect s t α β p = ‖s p‖ ^ 2 + ‖t p‖ ^ 2 - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := rfl
  rw [norm_mul, norm_mul] at h9
  set v := ‖secondPart s t α β p‖
  set d := defect s t α β p
  set F := curvature A 0 1 p + curvature A 2 3 p
  set m := ‖s p‖ ^ 2 + ‖t p‖ ^ 2
  set c := ‖s p‖ ^ 2 - ‖t p‖ ^ 2
  have hv : 0 ≤ v := norm_nonneg _
  have h11 : m * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c) ≤ -(c * d) + (2 * D ^ 2 + B) * v := by
    have e1 : m * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c) = -(c * d) + 2 * (‖t p‖ * ‖α p‖ + ‖s p‖ * ‖β p‖) *
        (‖t p‖ * ‖α p‖ - ‖s p‖ * ‖β p‖) := by
      rw [h10]
      ring
    have e2 : 2 * (‖t p‖ * ‖α p‖ + ‖s p‖ * ‖β p‖) ≤ 2 * D ^ 2 + B := by
      linarith [sq_nonneg (‖t p‖ - ‖α p‖), sq_nonneg (‖s p‖ - ‖β p‖)]
    rw [e1]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left h9 (by positivity)).trans
      (mul_le_mul_of_nonneg_right e2 hv)) _
  have h12 : -C ≤ κ * d := by
    have e1 := mul_le_mul_of_nonneg_left h3 hκ0.le
    rw [mul_add, mul_div_cancel₀ _ hκ0.ne'] at e1
    linarith
  have h13 : (κ * v) ^ 2 ≤ C * (κ * d + C) := by
    have e1 := mul_le_mul_of_nonneg_left h4 hκ0.le
    have e2 : κ * (C * (d + C / κ)) = C * (κ * d + C) := by field_simp
    linarith
  have h14 : (2 * D ^ 2 + B) * (κ * v) ≤ k₁ / 2 * (κ * d + C) +
      (2 * D ^ 2 + B) ^ 2 * C / (2 * k₁) := by
    have e1 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ k₁ / (2 * C) by positivity)
    have e2 : k₁ / (2 * C) * (C * (κ * d + C)) = k₁ / 2 * (κ * d + C) := by field_simp
    have e3 : 0 ≤ (k₁ * (κ * v) - (2 * D ^ 2 + B) * C) ^ 2 / (2 * C * k₁) := by positivity
    have e4 : (k₁ * (κ * v) - (2 * D ^ 2 + B) * C) ^ 2 / (2 * C * k₁) = k₁ / (2 * C) * (κ * v) ^ 2 -
        (2 * D ^ 2 + B) * (κ * v) + (2 * D ^ 2 + B) ^ 2 * C / (2 * k₁) := by
      field_simp
      ring
    linarith
  have h15 : m * F ≤ -(k₁ / 2 * |κ * d|) + M := by
    have e1 := mul_le_mul_of_nonneg_left h11 hκ0.le
    have e2 : k₁ / 2 * |κ * d| ≤ (c - k₁ / 2) * (κ * d) + k₁ / 2 * C + 2 * D ^ 2 * C := by
      have e3 : c ≤ 2 * D ^ 2 := by linarith [sq_nonneg ‖t p‖]
      rcases le_or_gt 0 (κ * d) with e4 | e4
      · have e5 : 0 ≤ k₁ / 2 * C + 2 * D ^ 2 * C := by positivity
        rw [abs_of_nonneg e4]
        linarith [mul_nonneg (sub_nonneg.2 hk) e4]
      · have e5 : 0 ≤ k₁ / 2 * C := by positivity
        rw [abs_of_neg e4]
        linarith [mul_le_mul_of_nonneg_left h12 (hk₁.le.trans hk),
          mul_le_mul_of_nonneg_right e3 hC.le]
    rw [h8]
    linarith
  -- the length of the vacuum is bounded from both sides
  have h16 : k₁ / 2 * |κ * d| ≤ m * (M * D - F) := by
    have e1 := mul_le_mul_of_nonneg_left h6 hM.le
    linarith
  have h17 : 0 ≤ M * D - F :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ k₁ / 2 * |κ * d|).trans h16)
      (hs.norm_sq_pos hpU)
  have h18 := h16.trans (mul_le_mul_of_nonneg_right h7 h17)
  have h19 : |κ * d| ≤ 4 * D ^ 2 / k₁ * (M * D - F) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk₁]
    linarith
  rw [abs_mul, abs_of_pos hκ0] at h19
  linarith

end SeibergWitten.MovingField
