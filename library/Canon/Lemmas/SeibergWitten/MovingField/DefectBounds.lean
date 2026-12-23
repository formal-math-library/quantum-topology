/-
A bound of the curvature of solutions for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.MovingField.Parts

/-!
# The curvature and the defect

If the curvature of a solution for a large field `κ (c, w)` is at most `M κ` near a point, then at
the point it is at most a multiple of `M` times `κ |h| + 1`, where `h` is the difference of the
squares of the lengths of the vacuum and the spinor. No bound of the mass is needed.

## Main result

* `SeibergWitten.MovingField.exists_curvature_le_mul`
-/

open Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.MovingField

variable {κ D : ℝ} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- The components of the curvature, if the excess and the second part of the spinor are bounded by
the defect. -/
private theorem abs_curvature_le_of_excess_le {B S Y : ℝ} (hs : IsVacuumOn D U s t)
    (h : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β)
    (hp : p ∈ U) (hκ : 1 ≤ κ) (hS : 0 ≤ S) (hB : -B ≤ κ * defect s t α β p) (hBκ : B * D ≤ κ)
    (hv : κ * ‖secondPart s t α β p‖ ^ 2 ≤ S * (defect s t α β p + S / κ))
    (hE : excess s t α β A κ p ≤ Y * (1 + κ * |defect s t α β p|)) (i j : Fin 4) :
    |curvature A i j p| ≤ (Y + 1 + 8 * D ^ 3 * (1 + S * (1 + S)) +
      2 * D ^ 2 * (D + D ^ 2 * (S * (1 + S)))) * (1 + κ * |defect s t α β p|) := by
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hD := hs.pos hp
  have hm := hs.norm_sq_pos hp
  have h1 := hs.one_le p hp
  have h2 := hs.norm_sq_le hp
  have h3 := defect_eq (α := α) (β := β) hm.ne'
  have h4 : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 = ‖s p‖ ^ 2 + ‖t p‖ ^ 2 - defect s t α β p := by
    rw [defect]
    ring
  have h5 := abs_curvature_le_parts (α := α) (β := β) hs h hp hκ0.le
  rw [h4] at h5
  rw [excess] at hE
  generalize √(1 + ∑ k, antiSelfDual A p k ^ 2) = F at *
  generalize defect s t α β p = d at *
  generalize ‖s p‖ ^ 2 + ‖t p‖ ^ 2 = m at *
  generalize ‖firstPart s t α β p‖ = g at *
  generalize ‖secondPart s t α β p‖ = v at *
  have e1 : -d ≤ m := by
    have e2 := mul_le_mul_of_nonneg_left h1 hκ0.le
    refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ hD) hκ0
    have e3 := mul_le_mul_of_nonneg_left hB hD.le
    linarith
  have e2 : 0 ≤ v ^ 2 / m := by positivity
  have e3 : m * g ^ 2 = m - d - v ^ 2 / m := by linarith
  have e4 : g ≤ 2 := by
    refine (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ hm) zero_le_two).2
    linarith
  have e5 := h5 (by linarith) e4 i j
  have hd0 := abs_nonneg d
  have hd1 : |d| ≤ κ * |d| := le_mul_of_one_le_left hd0 hκ
  have hd2 : κ * d ≤ κ * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) hκ0.le
  have hD1 : m⁻¹ ≤ D := by rwa [inv_le_comm₀ hm hD, ← one_div, div_le_iff₀' hD]
  have e6 : κ * v ≤ (1 + S * (1 + S)) * (1 + κ * |d|) := by
    have e7 := mul_le_mul_of_nonneg_left hv hκ0.le
    have e8 : κ * (S * (d + S / κ)) = S * (κ * d + S) := by field_simp
    rw [e8] at e7
    have e9 := mul_le_mul_of_nonneg_left hd2 hS
    have e10 : 0 ≤ (1 + S ^ 2) * (κ * |d|) := by positivity
    linarith [sq_nonneg (κ * v - 1 / 2)]
  have e7 : κ * |1 - g ^ 2| ≤ (D + D ^ 2 * (S * (1 + S))) * (1 + κ * |d|) := by
    have e8 : 1 - g ^ 2 = m⁻¹ * (d + m⁻¹ * v ^ 2) := by
      field_simp
      field_simp at e3
      linarith
    have e9 : |1 - g ^ 2| ≤ D * (|d| + D * v ^ 2) := by
      rw [e8, abs_mul, abs_of_pos (inv_pos.2 hm)]
      refine mul_le_mul hD1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hD.le
      rw [abs_of_nonneg (by positivity : 0 ≤ m⁻¹ * v ^ 2)]
      gcongr
    have e10 : κ * v ^ 2 ≤ S * (κ * |d| + S) := by
      refine hv.trans (mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self d).trans hd1) ?_) hS)
      exact div_le_self hS hκ
    have e11 := mul_le_mul_of_nonneg_left e9 hκ0.le
    have e12 := mul_le_mul_of_nonneg_left e10 (by positivity : 0 ≤ D ^ 2)
    have e13 : 0 ≤ D ^ 2 * S + D ^ 2 * S ^ 2 * (κ * |d|) + D := by positivity
    linarith
  have e8 := mul_le_mul_of_nonneg_left e6 (by positivity : 0 ≤ 8 * D ^ 3)
  have e9 := mul_le_mul_of_nonneg_left e7 (by positivity : 0 ≤ 2 * D ^ 2)
  linarith

/-- The excess is bounded by the defect, if the curvature is at most `M κ`. -/
private theorem exists_excess_le_mul_defect (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧
    ∀ κ, 1 ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}
      {M : ℝ}, 1 ≤ M → IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (M * κ) ^ 2) →
      closedBall p r ⊆ U → -K ≤ κ * defect s t α β p ∧
        excess s t α β A κ p ≤ K * M * (1 + κ * |defect s t α β p|) := by
  obtain ⟨Q, hQ, h1⟩ := exists_norm_sq_le D (half_pos hr)
  obtain ⟨B, hB, h2⟩ := exists_defect_nonneg D (half_pos hr)
  obtain ⟨L, hL, h4⟩ := exists_le_flatLaplacian_excess D
  obtain ⟨C, hC, h5⟩ := exists_abs_flatLaplacian_le D
  obtain ⟨N, hN1, hND, hNB, hNL, hNC⟩ : ∃ N, 1 ≤ N ∧ D ≤ N ∧ B ≤ N ∧ L * (1 + Q) ≤ N ∧ C ≤ N := by
    have : 0 < L * (1 + Q) := by positivity
    have := abs_nonneg D
    have := le_abs_self D
    refine ⟨1 + |D| + B + L * (1 + Q) + C, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hN0 : 0 < N := one_pos.trans_le hN1
  obtain ⟨a, ha⟩ : ∃ a, a = 9 * N ^ 2 * (2 + B) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1024 * (2 + B) * N / r ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  refine ⟨B + a * (1 + 9 * N ^ 2) + N ^ 2 + Z, by positivity,
    fun κ hκ {U s t α β A p M} hM hs h hA hp => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hb {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have hq0 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : q ∈ U :=
    hb hq (mem_closedBall_self (half_pos hr).le)
  have h6 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : -B ≤ κ * defect s t α β q := by
    have := mul_nonneg hκ0.le (h2 κ hκ hs h (hb hq))
    rw [mul_add, mul_div_cancel₀ _ hκ0.ne'] at this
    linarith
  have h7 := le_defect_of_le_flatLaplacian (E := excess s t α β A κ) (h := defect s t α β)
    (q := fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) (D := N) (E₀ := (2 + B) * (M * κ)) hN1 hκ0 hs.isOpen
    (contDiffOn_excess hs h) (hs.contDiffOn_defect h) (half_pos hr) (fun q hq => hq0 hq)
    (by positivity) (fun q hq => ?_) fun q hq => ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have h8 := h6 (mem_closedBall_self (half_pos hr).le)
    generalize defect s t α β p = d at *
    have h9 : 8 * ((2 + B) * (M * κ)) * Real.exp (-(√(κ / N) * (r / 2) / 4)) ≤ M * Z := by
      refine (mul_le_mul_of_nonneg_left (exp_neg_le (l := κ / N) (s := r / 2) (by positivity)
        (by positivity)).1 (by positivity)).trans_eq ?_
      rw [hZ]
      field_simp
      norm_num
    have h10 : 9 * N ^ 2 * ((2 + B) * (M * κ)) * (d + 9 * N ^ 2 / κ) =
        M * (a * (κ * d + 9 * N ^ 2)) := by
      rw [ha]
      field_simp
    rw [h10] at h7
    have h11 : N ^ 2 ≤ M * N ^ 2 := le_mul_of_one_le_left (by positivity) hM
    have h12 := mul_le_mul_of_nonneg_left (le_abs_self d) (by positivity : 0 ≤ M * a * κ)
    have h13 : 0 ≤ M * (a + B + (a * (9 * N ^ 2) + N ^ 2 + Z + B) * (κ * |d|)) := by positivity
    have h14 : 0 ≤ a * (1 + 9 * N ^ 2) + N ^ 2 + Z := by positivity
    exact ⟨by linarith, by linarith⟩
  · have e1 := h6 hq
    have e2 : √(1 + ∑ k, antiSelfDual A q k ^ 2) ≤ 1 + M * κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := hA q (hq0 hq)
      have : 0 ≤ M * κ := by positivity
      linarith [add_sq 1 (M * κ)]
    have e3 : 1 ≤ M * κ := one_le_mul_of_one_le_of_one_le hM hκ
    have e4 : B ≤ B * (M * κ) := le_mul_of_one_le_right hB.le e3
    rw [excess]
    linarith
  · have e1 : ‖α q‖ ^ 2 + ‖β q‖ ^ 2 + defect s t α β q = ‖s q‖ ^ 2 + ‖t q‖ ^ 2 := by
      rw [defect]
      ring
    rw [e1]
    exact (hs.one_le q (hq0 hq)).trans (mul_le_mul_of_nonneg_right hND (by positivity))
  · linarith [h6 hq]
  · refine le_trans ?_ (h4 hκ0 hs h q (hq0 hq))
    have e1 := mul_le_mul_of_nonneg_left (h1 κ hκ hs h (hb hq)) (by positivity : 0 ≤ L * κ)
    have e2 := mul_le_mul_of_nonneg_right hNL hκ0.le
    linarith
  · rw [flatLaplacian_defect hs h (hq0 hq)]
    have e1 : 0 ≤ κ * ‖secondPart s t α β q‖ ^ 2 := by positivity
    linarith [le_of_abs_le (h5 hs q (hq0 hq)), gradientSq_nonneg (A := A) (p := q) α,
      gradientSq_nonneg (A := A) (p := q) β]

/-- **The size of the curvature**, from a crude bound. -/
theorem exists_curvature_le_mul (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} {M : ℝ},
      1 ≤ M → IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (M * κ) ^ 2) →
      closedBall p r ⊆ U → -K ≤ κ * defect s t α β p ∧
        ∀ i j, |curvature A i j p| ≤ K * M * (1 + κ * |defect s t α β p|) := by
  obtain ⟨B, hB, h1⟩ := exists_excess_le_mul_defect D hr
  obtain ⟨S, hS, h2⟩ := exists_secondPart_le D hr
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + 8 * |D| ^ 3 * (1 + S * (1 + S)) +
    2 * |D| ^ 2 * (|D| + |D| ^ 2 * (S * (1 + S))) := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  refine ⟨1 + S + B * |D| + B + Z, by positivity, fun κ hκ {U s t α β A p M} hM hs h hA hp => ?_⟩
  have hpU := hp (mem_closedBall_self hr.le)
  rw [abs_of_pos (hs.pos hpU)] at *
  have hBD : 0 ≤ B * D := mul_nonneg hB.le (hs.pos hpU).le
  obtain ⟨h3, h4⟩ := h1 κ (by linarith) hM hs h hA hp
  refine ⟨by linarith, fun i j => (abs_curvature_le_of_excess_le hs h hpU (by linarith) hS.le h3
    (by linarith) (h2 κ (by linarith) hs h hp).2 h4 i j).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (by have : 0 ≤ κ := by linarith
                                           positivity)
  have h5 : Z ≤ Z * M := le_mul_of_one_le_right hZ0.le hM
  have h6 : 0 ≤ (1 + S + B * D) * M := by positivity
  linarith

end SeibergWitten.MovingField
