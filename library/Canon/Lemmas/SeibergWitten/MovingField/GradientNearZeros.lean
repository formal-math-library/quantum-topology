/-
The derivatives of solutions of the Seiberg-Witten equations where the field may vanish.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FieldCurvature
import Canon.Lemmas.SeibergWitten.MovingField.GradientDensity
import Canon.Lemmas.SeibergWitten.MovingField.SpinorNearZeros

/-!
# The derivatives of the spinor where the field may vanish

The square of the length of the derivative of a solution is at most a constant times `κ`, if its
curvature is. The field has bounded derivatives and may vanish.

## Main result

* `SeibergWitten.MovingField.exists_gradientSq_le_mul`
-/

open EmbeddedContact Metric SeibergWitten.ZeroLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- The length of a bounded field. -/
private theorem sqrt_field_le {D x : ℝ} {z : ℂ} (hx : ‖x‖ ≤ D) (hz : ‖z‖ ≤ D) :
    √(x ^ 2 + 4 * ‖z‖ ^ 2) ≤ 3 * D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hx
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Real.norm_eq_abs, sq_abs] at h1
  linarith [sq_nonneg D]

/-- The size of a solution and its curvature, where the field may vanish. -/
theorem exists_isSizedAt_of_sum_sq_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ D ≤ K ∧
    ∀ κ, 1 ≤ κ → ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U →
      IsSolutionOn κ c w U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2 ∧
        ∀ n ≤ 2, ‖iteratedFDeriv ℝ n c q‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w q‖ ≤ D) →
      closedBall p r ⊆ U → ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ K ∧ IsSizedAt K κ A α β p := by
  obtain ⟨K, hK, h1⟩ := exists_norm_sq_le_sqrt_add D hr
  refine ⟨1 + 10 * |D| + K, by positivity, by linarith [le_abs_self D, abs_nonneg D],
    fun κ hκ U c w α β A p hU hc hw h hD hp => ?_⟩
  have hpU := hp (mem_closedBall_self hr.le)
  obtain ⟨h2, h3⟩ := hD p hpU
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have h4 : √(c p ^ 2 + 4 * ‖w p‖ ^ 2) ≤ 3 * |D| := by
    have h5 := h3 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h5
    exact sqrt_field_le (h5.1.trans (le_abs_self D)) (h5.2.trans (le_abs_self D))
  have h5 : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ 3 * |D| + K := by
    refine (h1 κ hκ hU (hc.of_le (by norm_cast)) (hw.of_le (by norm_cast))
      (fun q hq n hn => (hD q hq).2 n hn) h hp).trans (add_le_add h4 ?_)
    exact mul_le_of_le_one_right hK.le (Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num))
  have h6 {x : ℝ} (hx : x ^ 2 ≤ 3 * |D| + K) : x ≤ 1 + 10 * |D| + K := by
    nlinarith [abs_nonneg D, sq_nonneg (x - 1)]
  refine ⟨by linarith [abs_nonneg D], h6 (by linarith [sq_nonneg ‖β p‖]),
    h6 (by linarith [sq_nonneg ‖α p‖]), fun i j => (abs_curvature_le_field h hpU hκ0 i j).trans ?_⟩
  have h7 : √(1 + ∑ k, antiSelfDual A p k ^ 2) ≤ 1 + |D| * κ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, ← sq_abs D] at h2
    have : 0 ≤ |D| * κ := by positivity
    linarith
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h5 h4) hκ0
  have : 0 ≤ |D| * κ := by positivity
  linarith

/-- **The derivatives of the spinor** where the field may vanish. -/
theorem exists_gradientSq_le_mul (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ}, IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U →
      IsSolutionOn κ c w U A α β → (∀ q ∈ U, ∑ i, antiSelfDual A q i ^ 2 ≤ (D * κ) ^ 2 ∧
        ∀ n ≤ 2, ‖iteratedFDeriv ℝ n c q‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w q‖ ≤ D) →
      closedBall p r ⊆ U → gradientSq A α p + gradientSq A β p ≤ K * κ := by
  obtain ⟨B, hB, hDB, h1⟩ := exists_isSizedAt_of_sum_sq_le D (half_pos hr)
  set C := 160 * B ^ 2 + 64 * B
  set N := C + 144 / (r / 2) ^ 2 + 1
  have hN : 0 ≤ N := by positivity
  refine ⟨C + N * (5 * B ^ 2) + N * B, by positivity,
    fun κ hκ U c w α β A p hU hc hw h hD hp => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hball {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have h2 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) := h1 κ hκ hU hc hw h hD (hball hq)
  have hq0 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : q ∈ U :=
    hball hq (mem_closedBall_self (by positivity))
  have hA {q : ℂ × ℂ} (hq : q ∈ U) := h.contDiffOn_form.contDiffAt (hU.mem_nhds hq)
  have hα {q : ℂ × ℂ} (hq : q ∈ U) := h.contDiffOn_first.contDiffAt (hU.mem_nhds hq)
  have hβ {q : ℂ × ℂ} (hq : q ∈ U) := h.contDiffOn_second.contDiffAt (hU.mem_nhds hq)
  have hψ {q : ℂ × ℂ} (hq : q ∈ U) : ContDiffAt ℝ 2 (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) q :=
    (contDiffAt_norm_sq_add_norm_sq h hU hq).of_le (by norm_cast)
  have hG0 (q : ℂ × ℂ) : 0 ≤ gradientSq A α q + gradientSq A β q :=
    add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)
  have hH (q : ℂ × ℂ) : 0 ≤ ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q :=
    add_nonneg (Finset.sum_nonneg fun j _ => gradientSq_nonneg _)
      (Finset.sum_nonneg fun j _ => gradientSq_nonneg _)
  have key := add_le_of_density (p := p)
    (f := fun q => N * κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) + -(N * κ * B))
    (u := fun q => gradientSq A α q + gradientSq A β q)
    (H := fun q => ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q) (a := C * κ) (b := C * κ)
    (c := N * κ * (κ * (5 * B ^ 2))) (k := 0) (l := κ) hU
    (fun q hq => (((contDiffAt_gradientSq (hA hq) (hα hq)).add (contDiffAt_gradientSq
      (hA hq) (hβ hq))).of_le (by norm_cast)).contDiffWithinAt)
    (fun q hq => ((contDiffAt_const.mul (hψ hq)).add contDiffAt_const).contDiffWithinAt)
    (half_pos hr) (fun q hq => hq0 hq) (by positivity)
      (by positivity) (by positivity) le_rfl hκ0
  have h3 := key (fun q hq => ⟨hG0 q, hH q, ?_⟩) (fun q hq => ?_) (fun q hq => ?_)
    (fun q hq => ?_)
  · have h4 : (C * κ + N * κ * (κ * (5 * B ^ 2))) / κ = C + N * κ * (5 * B ^ 2) := by field_simp
    have h5 : C ≤ C * κ := le_mul_of_one_le_right (by positivity) hκ
    have h6 : 0 ≤ N * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
    rw [h4] at h3
    linarith
  · have := mul_le_mul_of_nonneg_left (h2 hq).1 (by positivity : 0 ≤ N * κ)
    linarith
  · refine (sum_fderiv_density_sq_le (hA (hq0 hq)) (hα (hq0 hq)) (hβ (hq0 hq))).trans ?_
    linarith [mul_nonneg (hG0 q) (hH q)]
  · have h4 := le_flatLaplacian_density hκ0.le hU hc hw h (hq0 hq) (B := B) (fun n hn =>
      ((hD q (hq0 hq)).2 n (by lia)).imp (·.trans hDB) (·.trans hDB)) (h2 hq).2
    linarith
  · rw [flatLaplacian_add (contDiffAt_const.mul (hψ (hq0 hq))) contDiffAt_const,
      flatLaplacian_const_mul (hψ (hq0 hq)), flatLaplacian_const]
    have h4 := mul_le_mul_of_nonneg_left (le_flatLaplacian_norm_sq hκ0.le h hU (hq0 hq))
      (by positivity : 0 ≤ N * κ)
    have h5 := (hD q (hq0 hq)).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h5
    have h6 := sqrt_field_le (h5.1.trans hDB) (h5.2.trans hDB)
    have h7 := hG0 q
    set G := gradientSq A α q + gradientSq A β q
    set Q := ‖α q‖ ^ 2 + ‖β q‖ ^ 2
    set m := √(c q ^ 2 + 4 * ‖w q‖ ^ 2)
    have h8 : -(5 * B ^ 2) ≤ 2 * Q * (Q - m) := by
      have : m ^ 2 ≤ (3 * B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
      nlinarith [sq_nonneg (2 * Q - m), sq_nonneg B]
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ N * κ * κ)
    have h10 : C * κ + 144 / (r / 2) ^ 2 + 0 + κ ≤ N * κ := by
      have : 144 / (r / 2) ^ 2 ≤ 144 / (r / 2) ^ 2 * κ := le_mul_of_one_le_right (by positivity) hκ
      linarith
    have h11 := mul_le_mul_of_nonneg_right h10 h7
    have h12 : 0 ≤ N * κ * G := by positivity
    linarith

end SeibergWitten.MovingField
