/-
The curvature of a solution whose zeros tend to a flat ray, at the first scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.HalfCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.OffRay

/-!
# The curvature at the first scale

If the zeros of a solution are near enough to a flat ray, then its curvature is at most twice the
size of the perturbation, also near the ray: first it is bounded by a number that depends on the
mass, and the barrier of `HalfCurvature` makes a universal number of it.

## Main result

* `SeibergWitten.FlatRay.exists_sum_sq_le_of_isNearRay`: **the curvature** at the first scale.
-/

open Complex Metric SeibergWitten.MovingField SeibergWitten.ZeroLine

noncomputable section

namespace SeibergWitten.FlatRay

/-- The part of the curvature that the equations do not determine is bounded by the curvature. -/
theorem sum_antiSelfDual_sq_le {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} {K : ℝ}
    (h : ∀ i j, |MovingField.curvature A i j p| ≤ K) :
    ∑ i, antiSelfDual A p i ^ 2 ≤ 12 * K ^ 2 := by
  have h1 (i j) := abs_le.1 (h i j)
  have h2 {x y : ℝ} (hx : -K ≤ x ∧ x ≤ K) (hy : -K ≤ y ∧ y ≤ K) : (x - y) ^ 2 ≤ 4 * K ^ 2 := by
    nlinarith
  have h3 {x y : ℝ} (hx : -K ≤ x ∧ x ≤ K) (hy : -K ≤ y ∧ y ≤ K) : (x + y) ^ 2 ≤ 4 * K ^ 2 := by
    nlinarith
  simp only [Fin.sum_univ_three, antiSelfDual, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linarith [h2 (h1 0 1) (h1 2 3), h3 (h1 0 2) (h1 1 3), h2 (h1 0 3) (h1 1 2)]

/-- **The curvature at the first scale**. -/
theorem exists_sum_sq_le_of_isNearRay (D : ℝ) : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ → IsFlatProfile (1 / 100) L k →
      IsNearRay D η L κ k A α β → ‖p.1‖ ≤ L - 2 → ‖p.2‖ ≤ 1 →
        ∑ i, antiSelfDual A p i ^ 2 ≤ (2 * κ) ^ 2 := by
  obtain ⟨D', H₁⟩ := exists_sum_sq_le_of_integral_le D
  obtain ⟨K₂, hK₂, H₂⟩ := exists_norm_sq_le_rayLength_add
  obtain ⟨C, hC, H₃⟩ := exists_fieldExcess_le_add
  set M := |D'| + K₂ + 1 with hM
  have hM0 : 0 < M := by positivity
  set η := min (1 / (64 * M)) (1 / (4 * C)) with hη
  have hη0 : 0 < η := by positivity
  have hMη : 64 * M * η ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
    field_simp
  have hCη : C * η ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
    field_simp
  have hη1 : η ≤ 1 := by nlinarith [abs_nonneg D']
  obtain ⟨K, hK, H₄⟩ := exists_curvature_le_of_isNearRay D (η := 2 / 3 * η) (by positivity)
  have hev : ∀ᶠ κ : ℝ in Filter.atTop, κ ^ (-(1 / 3) : ℝ) ≤ min η (1 / 4) :=
    (tendsto_rpow_neg_atTop (by norm_num)).eventually_le_const (by positivity)
  obtain ⟨K₃, hK₃⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 / 3 * η, max K₃ (4 + 20 * K), by positivity, by positivity,
    fun {L κ k α β A p} hκ hk h hp1 hp2 => ?_⟩
  have hκK : 4 + 20 * K ≤ κ := (le_max_right _ _).trans hκ
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hεη, hε⟩ := le_min_iff.1 (hK₃ κ ((le_max_left _ _).trans hκ))
  set ε := κ ^ (-(1 / 3) : ℝ)
  have hε1 : ε ≤ 1 := by linarith
  obtain hp3 | hp3 := le_total η ‖p.2‖
  · have h1 := sum_antiSelfDual_sq_le
      (H₄ (by linarith) hk h (by linarith) (by linarith) (by linarith)).2
    nlinarith
  set E := fieldExcess κ (rayFst k) (raySnd k) α β A
  set len := fieldLength κ (rayFst k) (raySnd k)
  have hlen (q : ℂ × ℂ) : rayLength k q ≤ len q := sqrt_le_fieldLength hκ0
  have hE (q : ℂ × ℂ) : E q = √(1 + ∑ i, antiSelfDual A q i ^ 2) -
    κ * (len q - (‖α q‖ ^ 2 + ‖β q‖ ^ 2)) := rfl
  have hq {q : ℂ × ℂ} (hq : q ∈ closedBall p.1 (1 / 2) ×ˢ closedBall (0 : ℂ) η) :
      ‖q.1‖ ≤ L - 1 ∧ ‖q.2‖ ≤ 1 := by
    have h1 := mem_closedBall_iff_norm.1 hq.1
    have h2 := mem_closedBall_zero_iff.1 hq.2
    exact ⟨by linarith [norm_le_norm_add_norm_sub' q.1 p.1], by linarith⟩
  have h1 := H₃ (R := 1 / 2) (M := M) (N := 1 + 5 * K) hκ1 hk h.isSolutionOn (by norm_num) hM0.le
    (by positivity) hη1 hεη (by linarith) (by linarith) hp3 (fun q hq' h2 => ?_) fun q hq' => ?_
  · have h2 : √(1 + ∑ i, antiSelfDual A p i ^ 2) ≤ 2 * κ := by
      have h3 := hk.rayLength_le (p := p) (by linarith)
      have h4 : len p ≤ rayLength k p + ε := fieldLength_le hκ0
      have h5 := mul_le_mul_of_nonneg_left (by linarith : len p ≤ 13 / 10) hκ0.le
      have h6 : 0 ≤ κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := by positivity
      linarith [hE p, mul_le_mul_of_nonneg_right hCη hκ0.le]
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (by positivity)] at h3
    linarith
  · obtain ⟨h3, h4⟩ := H₄ (by linarith) hk h (hq hq').1 (by linarith) (by linarith [(hq hq').2])
    have h5 : √(1 + ∑ i, antiSelfDual A q i ^ 2) ≤ 1 + 4 * K :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sum_antiSelfDual_sq_le h4]⟩
    have h6 := (mul_le_mul_of_nonneg_left (neg_le_abs (rayLength k q - (‖α q‖ ^ 2 + ‖β q‖ ^ 2)))
      hκ0.le).trans h3
    have h7 := mul_le_mul_of_nonneg_left (hlen q) hκ0.le
    change E q ≤ _
    linarith [hE q]
  · have h3 := H₁ (p := q) hκ1 hk h.isSolutionOn h.integral_curvature_le (by linarith [(hq hq').1])
      (by linarith [(hq hq').2])
    have h4 : √(1 + ∑ i, antiSelfDual A q i ^ 2) ≤ 1 + |D'| * κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (D' * κ) ^ 2 = (|D'| * κ) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      have h5 : 0 ≤ |D'| * κ := by positivity
      linarith
    have h5 := H₂ hκ1 hk h.isSolutionOn (hq hq').1 (hq hq').2
    have h6 : κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2 - len q) ≤ κ * K₂ :=
      mul_le_mul_of_nonneg_left (by linarith [hlen q, mul_le_mul_of_nonneg_left hε1 hK₂.le]) hκ0.le
    change E q ≤ _
    rw [hM]
    linarith [hE q]

end SeibergWitten.FlatRay
