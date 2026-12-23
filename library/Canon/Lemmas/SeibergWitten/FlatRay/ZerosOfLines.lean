/-
Lines have zeros only near a ray, near a flat zero of the field.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.FromLines
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface

/-!
# The zeros of lines near a flat zero of the field

Let the perturbation of the Seiberg-Witten equations on the product of a line with a three-manifold
grow, and let the zeros of the solutions tend to a surface. Near a flat zero of the field this
surface is the product of the line with a ray, and there are no other zeros for large perturbations.

## Main results

* `SeibergWitten.FlatRay.alphaPart_ne_zero`: spinors near the field have a part along it.
* `SeibergWitten.MovingField.exists_alphaField_ne_zero`: **no zeros off the ray**.
-/

open Complex Filter Manifold Metric Set
open SeibergWitten.FlatRay SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.SpinorFlow SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.FlatRay

/-- The vector of a spinor in terms of its parts in flat coordinates. -/
private theorem sum_spinorVector_mul_frame {v m n : Fin 3 → ℝ} {w φ : ℍ[ℝ]}
    (hw : IsFlatFrame v n 1 (imQ m) w) (h0 : v ⬝ᵥ m = 0) {κ : ℝ} (hκ : 0 < κ) {α β : ℂ}
    (hα : spinorInner n φ w = √(2 * κ) * α) (hβ : spinorInner n φ (-(imQ m * w)) = √(2 * κ) * β)
    (a b c : ℝ) : ∑ k, spinorVector n φ k * (a • v + b • m - c • (v ⨯₃ m)) k =
      2 * κ * (a * (‖α‖ ^ 2 - ‖β‖ ^ 2) - 2 * b * (conj α * β).im - 2 * c * (conj α * β).re) := by
  have h1 : spinorSMul n I φ = -(φ * imQ n) := by
    simp [spinorSMul]
  have h2 (ψ : ℍ[ℝ]) : ⟪ψ, φ * imQ n⟫ = -(spinorInner n ψ φ).im := by
    rw [← neg_eq_iff_eq_neg, ← inner_neg_right, ← h1, Quaternion.inner_def]
    rfl
  have h3 : spinorInner n (imQ (a • v + b • m - c • (v ⨯₃ m)) * φ) φ =
      a * spinorInner n (imQ v * φ) φ + b * spinorInner n (imQ m * φ) φ -
        c * spinorInner n (imQ v * (imQ m * φ)) φ := by
    rw [← mul_assoc (imQ v), imQ_mul_imQ_eq, h0]
    simp only [← imQCLM_apply, ← spinorForm_apply, map_sub, map_add, map_smul, add_mul, sub_mul,
      smul_mul_assoc, real_smul]
    simp
  have h4 : (√(2 * κ) : ℂ) ^ 2 = 2 * κ := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have h5 := hw.spinorInner_imQ_mul φ
  have h6 := hw.spinorInner_imQ_mul (imQ m * φ)
  rw [sum_spinorVector_mul_eq, h2, h3]
  simp only [hw.spinorInner_eq_add _ φ, h5, h6, hα, hβ, map_mul, conj_ofReal]
  generalize (√(2 * κ) : ℂ) = s at h4
  refine (congrArg (fun x : ℂ => -x.im) (?_ : _ = (2 * κ : ℝ) * (a * (I * (conj β * β -
    conj α * α)) + b * (conj α * β - conj β * α) + c * (I * (conj α * β + conj β * α))))).trans ?_
  · push_cast
    linear_combination (a * (I * (conj β * β - conj α * α)) + b * (conj α * β - conj β * α) +
      c * (I * (conj α * β + conj β * α))) * h4
  · rw [im_ofReal_mul, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    ring

/-- **A spinor near the field** has a part along it. -/
theorem alphaPart_ne_zero {v m n d : Fin 3 → ℝ} {w φ : ℍ[ℝ]} (hw : IsFlatFrame v n 1 (imQ m) w)
    (h0 : v ⬝ᵥ m = 0) {k : ℝ → ℝ} {p : ℂ × ℂ} {κ ρ δ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (h : k p.1.im • v + ((1 - deriv k p.1.im) * p.2.re) • m - p.2.im • (v ⨯₃ m) = ρ • d) {α β : ℂ}
    (hα : spinorInner n φ w = √(2 * κ) * α) (hβ : spinorInner n φ (-(imQ m * w)) = √(2 * κ) * β)
    (h1 : |‖α‖ ^ 2 - ‖β‖ ^ 2 - rayFst k p| ≤ δ) (h2 : ‖conj α * β - raySnd k p‖ ≤ δ)
    (hδ : 3 * δ < rayLength k p) : alphaPart d n φ ≠ 0 := by
  intro h3
  have h4 := sum_spinorVector_mul_frame hw h0 hκ hα hβ (k p.1.im)
    ((1 - deriv k p.1.im) * p.2.re) p.2.im
  have h5 : ∑ k, spinorVector n φ k * (ρ • d) k ≤ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ρ, ← Finset.mul_sum]
    rw [sum_spinorVector_mul, h3, norm_zero, zero_pow two_ne_zero, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hρ (neg_nonpos.2 (sq_nonneg _))
  have h6 : (1 - deriv k p.1.im) * p.2.re = -2 * (raySnd k p).im := by
    simp [raySnd]
    ring
  have h7 : p.2.im = -2 * (raySnd k p).re := by
    simp [raySnd]
  have h8 : rayLength k p ^ 2 = k p.1.im ^ 2 + 4 * ‖raySnd k p‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [h] at h4
  rw [h4, h6, h7] at h5
  have h9 : 0 ≤ rayLength k p := Real.sqrt_nonneg _
  have h10 : |k p.1.im| ≤ rayLength k p := abs_le_of_sq_le_sq (by nlinarith) h9
  have h11 : 2 * ‖raySnd k p‖ ≤ rayLength k p := by
    refine abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (k p.1.im)]) h9 |>.2
  rw [rayFst] at h1
  generalize raySnd k p = W at *
  generalize conj α * β = Z at *
  generalize ‖α‖ ^ 2 - ‖β‖ ^ 2 = A at *
  generalize k p.1.im = a at *
  generalize rayLength k p = L at *
  have h12 : 0 ≤ δ := (norm_nonneg _).trans h2
  have h13 : -(‖W‖ * δ) ≤ W.re * (Z.re - W.re) + W.im * (Z.im - W.im) := by
    have h14 := (abs_le.1 (abs_real_inner_le_norm W (Z - W))).1
    rw [Complex.inner, mul_re, conj_re, conj_im, sub_re, sub_im] at h14
    linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg W)]
  have h14 : -(|a| * δ) ≤ a * (A - a) := by
    refine le_trans (neg_le_neg ?_) (neg_abs_le _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have h15 := nonpos_of_mul_nonpos_right h5 (by positivity)
  have h16 : ‖W‖ ^ 2 = W.re * W.re + W.im * W.im := by rw [Complex.sq_norm, normSq_apply]
  have h17 := mul_le_mul_of_nonneg_right h10 h12
  have h18 := mul_le_mul_of_nonneg_right h11 h12
  have h19 := mul_pos (h12.trans_lt (by linarith : δ < L)) (sub_pos.2 hδ)
  linarith

end SeibergWitten.FlatRay

/-- The field as a multiple of its direction. -/
theorem SeibergWitten.MovingPath.smul_fieldDirection {Y : Type*} (W : ℝ → Y → Fin 3 → ℝ) (t : ℝ)
    (y : Y) : √(W t y ⬝ᵥ W t y) • fieldDirection W t y = W t y := by
  rcases eq_or_ne (W t y) 0 with h | h
  · simp [fieldDirection, h]
  · have h1 : 0 < W t y ⬝ᵥ W t y := by simpa using Matrix.dotProduct_self_star_pos_iff.2 h
    rw [fieldDirection, smul_inv_smul₀ (Real.sqrt_ne_zero'.2 h1)]

namespace SeibergWitten.MovingField

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {f : ℝ × ℂ → Y} {R a c : ℝ}
  (hf : IsFlatRegion e v m (ball 0 R) f) (hR : 0 < R) (hi : InjOn f (ball 0 R))
  (hw : IsFlatFrame v n 1 (imQ m) w) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ q ∈ ball 0 R, direction he u (f q) = n) (ha : 0 < a) (hc : 0 < c)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ i t, ∀ p ∈ ball 0 R, W i t (f p) = (r i * a) •
    ((c * p.1 ^ 3) • v + ((1 - 3 * c * p.1 ^ 2) * p.2.re) • m - p.2.im • (v ⨯₃ m)))
  {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p ∈ ball (0 : ℝ × ℂ) R,
    η ≤ ‖p.2‖ ∨ p.1 ≤ -η → δ ≤ ‖σ t (f p)‖)

include hf hR hi hw hu hn ha hc hr hW hσ

/-- **No zeros off the ray**: near a flat zero of the field the zeros of lines tend to a ray. -/
theorem exists_alphaField_ne_zero {E : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HasZeroLimitOver he u (f '' ball 0 R) E r W σ z) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∀ ρ > 0, ∀ᶠ i in atTop, ∀ t, ∀ p : ℝ × ℂ, |p.1| ≤ l →
      ‖p.2‖ ≤ l → ρ ≤ ‖p.2‖ ∨ p.1 ≤ -ρ →
        alphaField he u (fieldDirection (W i)) (z i) t (f p) ≠ 0 := by
  refine ⟨min (R / 3) √(1 / (38400 * c)), by positivity, fun l hl hll ρ hρ => ?_⟩
  have hlR : l * 3 ≤ R := by linarith [hll.trans (min_le_left _ _)]
  have hk : IsFlatProfile (1 / 100) 3 fun t => c * l ^ 2 * t ^ 3 := by
    refine isFlatProfile_cube (by positivity) (by norm_num) ?_
    have h1 := pow_le_pow_left₀ hl.le (hll.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at h1
    linarith
  set τ := ρ / (2 * l) with hτ
  have hτ0 : 0 < τ := by positivity
  set k₁ := c * l ^ 2 * τ ^ 3
  have hk₁ : 0 < k₁ := by positivity
  obtain ⟨ε₁, K₁, hε₁, hK₁, H₁⟩ := exists_norm_sub_le_of_isLongOffRay (η := min 1 τ)
    (δ := min τ k₁ / 4) (by positivity) (by positivity)
  obtain ⟨ε₂, K₂, hε₂, hK₂, H₂⟩ := exists_norm_sub_le_of_im_le (η := min 1 τ)
    (δ := min τ k₁ / 4) hτ0.le hk₁ (by positivity) (by positivity)
  have h2 : Tendsto (fun i => l ^ 3 * (r i * a / 2)) atTop atTop :=
    ((hr.atTop_mul_const ha).atTop_div_const two_pos).const_mul_atTop (by positivity)
  filter_upwards [exists_eventually_isLongOffRay hf hi hw hu hn ha hl hr hW hσ hz hlR
    (by linarith) (lt_min hε₁ hε₂), h2.eventually_ge_atTop K₁, h2.eventually_ge_atTop K₂,
    hr.eventually_gt_atTop 0] with i h hκ₁ hκ₂ hri t p hp1 hp2 hp
  set κ := r i * a / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set q : ℂ × ℂ := ((p.1 / l : ℝ) * I, l⁻¹ • p.2)
  have hq1 : q.1.im = p.1 / l := by simp [q]
  have hq2 : ‖q.1‖ = |p.1| / l := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hl]
  have hq3 : ‖q.2‖ = ‖p.2‖ / l := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, div_eq_inv_mul]
  have hq4 : ((t : ℂ), (0 : ℂ)) + l • q = (t + p.1 * I, p.2) := by
    refine Prod.ext ?_ (by simp [q, hl.ne'])
    change (t : ℂ) + l • ((p.1 / l : ℝ) * I) = _
    rw [real_smul, ← mul_assoc, ← ofReal_mul, mul_div_cancel₀ _ hl.ne']
  have hpR : p ∈ ball 0 R := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    constructor <;> linarith
  have h3 : 0 < min 1 τ ∧ min 1 τ ≤ 1 := ⟨by positivity, min_le_left _ _⟩
  have h4 : 2 * τ = ρ / l := by
    rw [hτ]
    field_simp
  have h5 : ‖q.1‖ ≤ 3 - min 1 τ := by
    have : |p.1| / l ≤ 1 := (div_le_one hl).2 hp1
    linarith
  have h6 : ‖q.2‖ ≤ 2 - min 1 τ := by
    have : ‖p.2‖ / l ≤ 1 := (div_le_one hl).2 hp2
    linarith
  obtain ⟨⟨h7, h8⟩, h9⟩ : (_ ∧ _) ∧
      3 * (min τ k₁ / 4) < rayLength (fun t => c * l ^ 2 * t ^ 3) q := by
    rcases hp with hp | hp
    · have h7 : 2 * τ ≤ ‖q.2‖ := by
        rw [h4, hq3]
        gcongr
      refine ⟨H₁ hκ₁ hk ((h t).mono (min_le_left _ _)) h5 h6 ((min_le_right _ _).trans
        (by linarith)), ?_⟩
      have h8 := hk.le_rayLength (p := q) (by linarith [h3.1])
      linarith [min_le_left τ k₁]
    · have h7 : q.1.im ≤ -(2 * τ) := by
        rw [h4, hq1, ← neg_div]
        gcongr
      refine ⟨H₂ hκ₂ hk (fun x hx _ => ?_) ((h t).mono (min_le_right _ _)) h5 h6
        (by linarith [min_le_right 1 τ]), ?_⟩
      · have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0.le hx 3)
          (by positivity : 0 ≤ c * l ^ 2)
        linarith
      · have h8 : |rayFst (fun t => c * l ^ 2 * t ^ 3) q| ≤ rayLength _ q :=
          Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
        have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0.le
          (by linarith : τ ≤ -q.1.im) 3) (by positivity : 0 ≤ c * l ^ 2)
        have h10 := (neg_le_abs _).trans h8
        rw [rayFst] at h10
        linarith [min_le_right τ k₁]
  have h10 (w' : ℍ[ℝ]) : spinorInner n ((z i t).2 (f p)) w' =
      √(2 * (l * κ)) * zoomSection t l (coordinatePart κ n w' f (z i)) q := by
    have h10 : ((t : ℂ) + p.1 * I).re = t ∧ ((t : ℂ) + p.1 * I).im = p.1 := by simp
    have h11 : (√l : ℂ) ≠ 0 ∧ (√(2 * κ) : ℂ) ≠ 0 :=
      ⟨ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hl), ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2
        (by positivity))⟩
    rw [zoomSection, hq4, coordinatePart, mul_left_comm 2, Real.sqrt_mul hl.le, h10.1, h10.2]
    push_cast
    field_simp [h11.1]
    exact (mul_div_cancel_right₀ _ h11.2).symm
  rw [alphaField, hn p hpR]
  refine alphaPart_ne_zero hw hf.dotProduct_eq_zero (k := fun t => c * l ^ 2 * t ^ 3) (p := q)
    (κ := l * κ) (ρ := √(W i t (f p) ⬝ᵥ W i t (f p)) / (l * (r i * a))) (by positivity)
    (by positivity) ?_ (h10 w) (h10 _) h7 h8 h9
  have h11 : (√(W i t (f p) ⬝ᵥ W i t (f p)) / (l * (r i * a))) • fieldDirection (W i) t (f p) =
      (l * (r i * a))⁻¹ • W i t (f p) := by
    rw [div_eq_inv_mul, mul_smul, smul_fieldDirection]
  have h12 : deriv (fun t : ℝ => c * l ^ 2 * t ^ 3) q.1.im = 3 * c * p.1 ^ 2 := by
    simp only [deriv_const_mul_field, deriv_pow_field, hq1]
    push_cast
    field_simp
  have h13 : q.2.re = l⁻¹ * p.2.re ∧ q.2.im = l⁻¹ * p.2.im := by simp [q]
  rw [h11, hW i t p hpR, h12, hq1, h13.1, h13.2, smul_smul]
  match_scalars <;> field_simp

end SeibergWitten.MovingField
