/-
The supremum of solutions of scalar equations with mass on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BallBound

/-!
# The supremum of solutions of scalar equations with mass

On the product of the line with a closed framed three-manifold let `x` solve the equation with the
potential `|φ|²` up to a small error, where the spinor `φ` has mass. Then `x` and its gradient are
bounded by the error, if they grow slowly: at a point where they are nearly largest, the mean over a
ball of the size of the mass is small in comparison. The mass may change slowly.

## Main definition

* `SeibergWitten.VortexSurface.IsSlowScale`: functions that change slowly.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_sq_le_of_hasScaleMass`: the bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Filter
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Two values of a function that changes slowly. -/
private theorem scale_bounds {a b q S r : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (hS : 1 ≤ S)
    (hra : r ≤ a ^ 3) (hrb : r ≤ b ^ 3) (h : |b ^ 2 - a ^ 2| ≤ q * S ^ 3 / a * r) :
    b ^ 2 ≤ (1 + q) * S ^ 3 * a ^ 2 ∧ a ≤ (1 + q) * S * b := by
  have h1 : 1 ≤ S ^ 3 := one_le_pow₀ hS
  obtain ⟨h2, h3⟩ := abs_le.1 h
  have h4 : 0 ≤ q * S ^ 3 / a := by positivity
  constructor
  · have h5 : q * S ^ 3 / a * r ≤ q * S ^ 3 * a ^ 2 :=
      (mul_le_mul_of_nonneg_left hra h4).trans_eq (by field_simp)
    have h6 : a ^ 2 ≤ S ^ 3 * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) h1
    linarith
  · by_contra! h5
    have h6 : a * (a ^ 2 - b ^ 2) ≤ q * S ^ 3 * b ^ 3 := by
      have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrb h4) ha.le
      have h8 : a * (q * S ^ 3 / a * b ^ 3) = q * S ^ 3 * b ^ 3 := by field_simp
      have h9 := mul_le_mul_of_nonneg_left h2 ha.le
      linarith
    have h7 : b ≤ (1 + q) * S * b := le_mul_of_one_le_left hb.le (by nlinarith)
    have h8 : ((1 + q) * S * b) ^ 2 < a ^ 2 := pow_lt_pow_left₀ h5 (by positivity) two_ne_zero
    have h9 : q * (2 + q) * S ^ 2 * b ^ 2 ≤ ((1 + q) * S * b) ^ 2 - b ^ 2 := by
      have h10 : b ^ 2 ≤ S ^ 2 * b ^ 2 := le_mul_of_one_le_left (sq_nonneg b) (one_le_pow₀ hS)
      linarith
    have h10 : S * b * (q * S ^ 2 * b ^ 2) ≤ a * (q * (2 + q) * S ^ 2 * b ^ 2) := by
      refine mul_le_mul ?_ ?_ (by positivity) ha.le
      · have : 0 ≤ q * S * b := by positivity
        linarith
      · have : 0 ≤ q * (1 + q) * S ^ 2 * b ^ 2 := by positivity
        linarith
    have h11 := mul_lt_mul_of_pos_left (h9.trans_lt (sub_lt_sub_right h8 (b ^ 2))) ha
    linarith

private theorem le_of_ball {C₁ C₂ C₃ c₀ q G S a B n I J v : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (h₃ : 0 < C₃) (hc : 0 < c₀) (hq : 0 ≤ q) (hG : 1024 * (C₁ * C₂ * C₃ * (1 + q) ^ 2) / c₀ ^ 4 = G)
    (hS : 1 + 12 * G = S) (ha : 0 < a) (hn : 0 ≤ n) (hv : v ≤ C₁ * (S ^ 3 / a) ^ 4)
    (hJ : J ≤ C₂ * ((B * ((1 + q) * S ^ 2 * a)) ^ 2 +
      (1 + q) * S ^ 3 * a ^ 2 * (6 * n) / (S ^ 2) ^ 8) * v) (hI : I ≤ 1024 * J)
    (h : a ^ 2 * n ≤ C₃ * ((1 / (c₀ / a)) ^ 4 * I + (2 * B * a) ^ 2)) :
    n ≤ 2 * (G * S ^ 16 + 4 * C₃) * B ^ 2 := by
  have hG0 : 0 < G := hG ▸ by positivity
  have hS0 : 0 < S := by linarith
  have h1 : (B * ((1 + q) * S ^ 2 * a)) ^ 2 + (1 + q) * S ^ 3 * a ^ 2 * (6 * n) / (S ^ 2) ^ 8 ≤
      (1 + q) ^ 2 * a ^ 2 * (S ^ 4 * B ^ 2 + 6 * n / S ^ 13) := by
    have h2 : (1 + q) * S ^ 3 * a ^ 2 * (6 * n) / (S ^ 2) ^ 8 =
        (1 + q) * (a ^ 2 * (6 * n / S ^ 13)) := by
      field_simp
    have h3 : 0 ≤ q * (1 + q) * (a ^ 2 * (6 * n / S ^ 13)) := by positivity
    rw [h2]
    linarith
  have h2 : C₃ * ((1 / (c₀ / a)) ^ 4 * I) ≤ a ^ 2 * (G * (S ^ 16 * B ^ 2 + 6 * n / S)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hI.trans
      (mul_le_mul_of_nonneg_left (hJ.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h₂.le) (by positivity))))
          (by norm_num))) (by positivity)) h₃.le).trans_eq ?_
    rw [← hG]
    field_simp
  have h3 : n ≤ G * (S ^ 16 * B ^ 2 + 6 * n / S) + 4 * C₃ * B ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos ha 2)
    linarith
  have h4 : G * (6 * n / S) ≤ n / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hS0 two_pos]
    have h5 := mul_le_mul_of_nonneg_left (by linarith : 12 * G ≤ S) hn
    linarith
  linarith

private theorem le_of_small_ball {C₃ c₀ S a B n₀ n₁ I J d T : ℝ} (h₃ : 0 < C₃) (hc : 0 < c₀)
    (hS : 1 ≤ S) (ha : 1 ≤ a) (hI : 0 ≤ I) (hd : 0 < d) (hdT : d ≤ T) (hda : d / 4 < S ^ 3 / a)
    (h : T ^ 6 * n₀ ≤ d ^ 6 * n₁) (hJ : J ≤ 25 * T ^ 4 * I)
    (h1 : a ^ 2 * n₁ ≤ C₃ * ((1 / (c₀ * d / (4 * S ^ 3))) ^ 4 * J + (2 * B * a) ^ 2)) :
    n₀ ≤ 4 * C₃ * B ^ 2 + 102400 * C₃ * S ^ 18 / c₀ ^ 4 * I / T ^ 2 := by
  have hT : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have ha0 : 0 < a := by linarith
  have h2 : d ^ 2 ≤ 16 * S ^ 6 := by
    have h3 : S ^ 3 / a ≤ S ^ 3 := div_le_self (by positivity) ha
    calc d ^ 2 ≤ (4 * S ^ 3) ^ 2 := pow_le_pow_left₀ hd.le (by linarith) 2
      _ = _ := by ring
  have h3 : n₁ ≤ C₃ * ((1 / (c₀ * d / (4 * S ^ 3))) ^ 4 * (25 * T ^ 4 * I) + 4 * B ^ 2) := by
    refine le_of_mul_le_mul_left (h1.trans ?_) (pow_pos ha0 2)
    have h4 : (1 / (c₀ * d / (4 * S ^ 3))) ^ 4 * J ≤
        a ^ 2 * ((1 / (c₀ * d / (4 * S ^ 3))) ^ 4 * (25 * T ^ 4 * I)) :=
      (mul_le_mul_of_nonneg_left hJ (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
    have h5 := mul_le_mul_of_nonneg_left h4 h₃.le
    linarith
  have h4 : d ^ 6 ≤ T ^ 6 := pow_le_pow_left₀ hd.le hdT 6
  refine le_of_mul_le_mul_left (h.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_))
    (pow_pos hT 6)
  have h5 : d ^ 6 * (C₃ * ((1 / (c₀ * d / (4 * S ^ 3))) ^ 4 * (25 * T ^ 4 * I) + 4 * B ^ 2)) =
      d ^ 2 * (6400 * C₃ * S ^ 12 / c₀ ^ 4 * T ^ 4 * I) + d ^ 6 * (4 * C₃ * B ^ 2) := by
    field_simp
    ring
  have h6 : T ^ 6 * (4 * C₃ * B ^ 2 + 102400 * C₃ * S ^ 18 / c₀ ^ 4 * I / T ^ 2) =
      16 * S ^ 6 * (6400 * C₃ * S ^ 12 / c₀ ^ 4 * T ^ 4 * I) + T ^ 6 * (4 * C₃ * B ^ 2) := by
    field_simp
    ring
  rw [h5, h6]
  gcongr

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The function `Λ` is bounded and at least `Λ₀`, and it changes slowly: on balls of radius `S / Λ`
it is comparable with its value at the centre, up to powers of `S`. -/
structure IsSlowScale (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (K Λ₀ : ℝ) (Λ : ℝ → Y → ℝ) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × Y => Λ z.1 z.2
  le (t : ℝ) (y : Y) : Λ₀ ≤ Λ t y
  exists_le : ∃ B, ∀ t y, Λ t y ≤ B
  exists_rate : ∃ r, ∀ t y, r ≤ Λ t y ^ 3 ∧ ∀ i, Λ t y * |pathDeriv e Λ t y (unit i)| ≤ K * r

/-- The lower bound may be diminished. -/
theorem IsSlowScale.mono {K Λ₀ Λ₁ : ℝ} {Λ : ℝ → Y → ℝ} (h : IsSlowScale e K Λ₁ Λ) (h₀ : Λ₀ ≤ Λ₁) :
    IsSlowScale e K Λ₀ Λ :=
  { h with le := fun t y => h₀.trans (h.le t y) }

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- The mean over a small ball is at most the mean over a large one. -/
private theorem integral_le_of_half_le {p : ℝ → Y → ℍ[ℝ]} {Λ x ψ χ : ℝ → Y → ℝ} {a : ℝ}
    {μ : Measure (ℝ × Y)} [IsFiniteMeasureOnCompacts μ] (ha : 0 ≤ a)
    (hp : Continuous fun z : ℝ × Y => p z.1 z.2) (hx : Continuous fun z : ℝ × Y => x z.1 z.2)
    (hΛ : Continuous fun z : ℝ × Y => Λ z.1 z.2) (hχ : IsTestField Set.univ χ)
    (hψ : ∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧ 0 ≤ χ t y)
    (h : ∀ t y, ψ t y ≠ 0 → 1 / 2 ≤ χ t y ∧ a ≤ 2 * Λ t y) :
    ∫ z, ψ z.1 z.2 ^ 6 * (‖p z.1 z.2‖ ^ 2 + (a * x z.1 z.2) ^ 2) ∂μ ≤
      1024 * ∫ z, χ z.1 z.2 ^ 8 * (‖p z.1 z.2‖ ^ 2 + (Λ z.1 z.2 * x z.1 z.2) ^ 2) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (pow_nonneg (hψ _ _).1 6)
    (by positivity)) (Integrable.const_mul (((hχ.1.continuous.pow 8).mul ((hp.norm.pow 2).add
      ((hΛ.mul hx).pow 2))).integrable_of_hasCompactSupport (hχ.2.1.mono fun z hz h => hz (by
        simp [show χ z.1 z.2 = 0 from h]))) _) (ae_of_all _ fun z => ?_)
  simp only
  by_cases h8 : ψ z.1 z.2 = 0
  · rw [h8, zero_pow (by norm_num), zero_mul]
    exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (hψ _ _).2.2 8) (by positivity))
  obtain ⟨h9, h10⟩ := h _ _ h8
  have h11 : (1 / 2) ^ 8 ≤ χ z.1 z.2 ^ 8 := pow_le_pow_left₀ (by norm_num) h9 8
  have h12 : (a * x z.1 z.2) ^ 2 ≤ 4 * (Λ z.1 z.2 * x z.1 z.2) ^ 2 := by
    have h13 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h10 2) (sq_nonneg (x z.1 z.2))
    linarith
  refine (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (hψ z.1 z.2).1 (hψ z.1 z.2).2.1)).trans ?_
  have h13 := mul_le_mul_of_nonneg_right h11
    (by positivity : 0 ≤ ‖p z.1 z.2‖ ^ 2 + (Λ z.1 z.2 * x z.1 z.2) ^ 2)
  linarith [sq_nonneg ‖p z.1 z.2‖]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] [BorelSpace Y] in
/-- The mean over a ball is at most a mean with a weight. -/
private theorem integral_le_of_abs_le {p : ℝ → Y → ℍ[ℝ]} {x ψ : ℝ → Y → ℝ} {a L T : ℝ}
    {μ : Measure (ℝ × Y)} (ha : 0 ≤ a) (haL : a ≤ L) (hT : 1 ≤ T)
    (hi : Integrable (fun z : ℝ × Y => (‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2) /
      (1 + z.1 ^ 2) ^ 2) μ) (hψ : ∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧ (ψ t y ≠ 0 → |t| ≤ 2 * T)) :
    ∫ z, ψ z.1 z.2 ^ 6 * (‖p z.1 z.2‖ ^ 2 + (a * x z.1 z.2) ^ 2) ∂μ ≤ 25 * T ^ 4 *
      ∫ z : ℝ × Y, (‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2) / (1 + z.1 ^ 2) ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg
    (pow_nonneg (hψ _ _).1 6) (by positivity)) (hi.const_mul _) (ae_of_all _ fun z => ?_)
  simp only
  by_cases h7 : ψ z.1 z.2 = 0
  · rw [h7, zero_pow (by norm_num), zero_mul]
    positivity
  have h9 := (hψ z.1 z.2).2.2 h7
  have h10 : (1 + z.1 ^ 2) ^ 2 ≤ 25 * T ^ 4 := by
    have h11 : z.1 ^ 2 ≤ (2 * T) ^ 2 := sq_le_sq' (abs_le.1 h9).1 (abs_le.1 h9).2
    calc (1 + z.1 ^ 2) ^ 2 ≤ (5 * T ^ 2) ^ 2 := by
          gcongr
          nlinarith
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have h11 : (a * x z.1 z.2) ^ 2 ≤ (L * x z.1 z.2) ^ 2 := by
    rw [mul_pow, mul_pow]
    gcongr
  have h12 : ψ z.1 z.2 ^ 6 * (‖p z.1 z.2‖ ^ 2 + (a * x z.1 z.2) ^ 2) ≤
      ‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hψ _ _).1 (hψ _ _).2.1)).trans
      (add_le_add_right h11 _)
  calc _ ≤ (‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2) * (1 + z.1 ^ 2) ^ 2 := by gcongr
    _ ≤ (‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2) * (25 * T ^ 4) := by gcongr
    _ = _ := by ring

/-- The energy on a ball where the solution is not much larger than `n`. -/
private theorem exists_integral_le_of_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K c C₁ : ℝ) {q : ℝ}
    (hq : 0 ≤ q) : ∃ C Λ₀ : ℝ, 0 < C ∧ ∀ (B S a n : ℝ) (φ p : ℝ → Y → ℍ[ℝ]) (Λ x χ : ℝ → Y → ℝ),
      0 ≤ B → 1 ≤ S → 0 < a → 0 ≤ n →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => φ z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
      Continuous (fun z : ℝ × Y => Λ z.1 z.2) → HasScaleMass K Λ φ e → IsTestField Set.univ χ →
      (∀ t y, 0 ≤ χ t y ∧ χ t y ≤ 1) → (∀ t y, χ t y ≠ 0 → Λ₀ ≤ Λ t y ∧ 0 < Λ t y ∧
        Λ t y ^ 2 ≤ (1 + q) * S ^ 3 * a ^ 2 ∧ a ≤ (1 + q) * S * Λ t y ∧
        ‖pathGradient e χ t y‖ ≤ C₁ / (S ^ 3 / a) ∧ ‖p t y‖ ^ 2 / Λ t y ^ 2 + x t y ^ 2 ≤ 6 * n ∧
        ‖p t y - star (pathGradient e x t y)‖ ≤ B * Λ t y ∧
        ‖∑ k, unit k * pathDeriv e p t y (unit k) - (‖φ t y‖ ^ 2 * x t y : ℝ)‖ ≤
          B * Λ t y ^ 2 + c * (‖p t y‖ + |x t y|)) →
      ∫ z : ℝ × Y, χ z.1 z.2 ^ 8 * (‖p z.1 z.2‖ ^ 2 + (Λ z.1 z.2 * x z.1 z.2) ^ 2)
        ∂(volume.prod (frameVolume e)) ≤ C * ((B * ((1 + q) * S ^ 2 * a)) ^ 2 +
          (1 + q) * S ^ 3 * a ^ 2 * (6 * n) / (S ^ 2) ^ 8) *
            (volume.prod (frameVolume e)).real {z | χ z.1 z.2 ≠ 0} := by
  obtain ⟨C, Λ₀, hC, H⟩ := exists_integral_le_of_hasScaleMass he K c (|C₁| * (1 + q))
  refine ⟨C, Λ₀, hC, fun B S a n φ p Λ x χ hB hS ha hn hφ hp hx hΛ hm hχ hχ1 h => ?_⟩
  have hS0 : 0 < S := by linarith
  refine (H (B * ((1 + q) * S ^ 2 * a)) (S ^ 2) (√((1 + q) * S ^ 3 * a ^ 2 * (6 * n)))
    φ p Λ x χ (one_le_pow₀ hS) hφ hp hx hΛ hm hχ hχ1 fun t y hty => ?_).trans_eq (by
      rw [Real.sq_sqrt (by positivity)])
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := h t y hty
  have b8 : Λ t y ≤ (1 + q) * S ^ 2 * a := by
    refine le_of_sq_le_sq (b2.trans ?_) (by positivity)
    calc _ ≤ (1 + q) * S ^ 3 * a ^ 2 * ((1 + q) * S) := le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (by linarith) hS)
      _ = _ := by ring
  refine ⟨b0, b4.trans ?_, ?_, b6.trans (mul_le_mul_of_nonneg_left b8 hB), ?_⟩
  · rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ |C₁| * S ^ 2)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity : 0 ≤ a * S ^ 2)
    linarith
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : 0 ≤ ‖p t y‖ ^ 2 / Λ t y ^ 2 := by positivity
    rw [mul_pow, sq_abs]
    exact mul_le_mul b2 (by linarith) (sq_nonneg _) (by positivity)
  · have h1 := abs_real_inner_le_norm (1 : ℍ[ℝ])
      (∑ k, unit k * pathDeriv e p t y (unit k) - (‖φ t y‖ ^ 2 * x t y : ℝ))
    rw [Quaternion.inner_def, one_mul, Quaternion.re_star, Quaternion.re_sub,
      Quaternion.re_coe, norm_one, one_mul] at h1
    refine h1.trans (b7.trans (add_le_add_left ?_ _))
    have h2 := mul_le_mul_of_nonneg_left b8 (mul_nonneg hB b1.le)
    linarith

/-- The value at the centre of a ball where the solution is not much larger elsewhere. -/
private theorem exists_norm_sq_le_of_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K c C₁ : ℝ) :
    ∃ C Λ₀ : ℝ, 0 < C ∧ ∀ (B s a n : ℝ) (φ p : ℝ → Y → ℍ[ℝ]) (Λ x ψ : ℝ → Y → ℝ) (t₀ : ℝ) (y₀ : Y),
      0 ≤ B → Λ₀ ≤ a → 0 < a → 0 < s → s * a ≤ 1 → 0 ≤ n →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
      IsTestField Set.univ ψ → ψ t₀ y₀ = 1 → (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧
        ‖pathGradient e ψ t y‖ ≤ C₁ / s) → ‖p t₀ y₀‖ ^ 2 + (a * x t₀ y₀) ^ 2 = a ^ 2 * n →
      (∀ t y, ψ t y ≠ 0 → 0 < Λ t y ∧ Λ t y ^ 2 ≤ 2 * a ^ 2 ∧
        ‖p t y‖ ^ 2 / Λ t y ^ 2 + x t y ^ 2 ≤ 6 * n ∧ ‖φ t y‖ ≤ K * Λ t y ∧
        ‖p t y - star (pathGradient e x t y)‖ ≤ B * Λ t y ∧
        ‖∑ k, unit k * pathDeriv e p t y (unit k) - (‖φ t y‖ ^ 2 * x t y : ℝ)‖ ≤
          B * Λ t y ^ 2 + c * (‖p t y‖ + |x t y|)) →
      a ^ 2 * n ≤ C * ((1 / s) ^ 4 * ∫ z : ℝ × Y, ψ z.1 z.2 ^ 6 *
        (‖p z.1 z.2‖ ^ 2 + (a * x z.1 z.2) ^ 2) ∂(volume.prod (frameVolume e)) +
          (2 * B * a) ^ 2) := by
  obtain ⟨C, Λ₀, hC, H⟩ := exists_norm_sq_le_of_ball he (2 * |K|) c C₁
  refine ⟨C, Λ₀, hC, fun B s a n φ p Λ x ψ t₀ y₀ hB hΛa ha hs hsa hn hp hx hψ hψ0 hψ1 hpn h => ?_⟩
  rw [← hpn]
  refine H a (2 * B * a) s φ p x ψ t₀ y₀ hΛa hs hsa hp hx hψ hψ0 hψ1 fun t y hty => ?_
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h t y hty
  have h8 : Λ t y ≤ 2 * a := le_of_sq_le_sq (by linarith [sq_nonneg a]) (by positivity)
  refine ⟨b4.trans ?_, b5.trans ?_, b6.trans (add_le_add_left ?_ _), ?_⟩
  · have h9 := mul_le_mul_of_nonneg_right (le_abs_self K) b1.le
    linarith [mul_le_mul_of_nonneg_left h8 (abs_nonneg K)]
  · linarith [mul_le_mul_of_nonneg_left h8 hB]
  · linarith [mul_le_mul_of_nonneg_left b2 hB]
  · rw [hpn]
    have h9 : ‖p t y‖ ^ 2 = Λ t y ^ 2 * (‖p t y‖ ^ 2 / Λ t y ^ 2) := by
      have := b1.ne'
      field_simp
    have h10 := mul_le_mul_of_nonneg_right b2 (by positivity : 0 ≤ ‖p t y‖ ^ 2 / Λ t y ^ 2)
    have h11 := mul_le_mul_of_nonneg_left b3 (sq_nonneg a)
    have h12 : 0 ≤ a ^ 2 * n := by positivity
    have h13 : 0 ≤ a ^ 2 * x t y ^ 2 := by positivity
    linarith

/-- **Solutions of an equation with mass are bounded by the error**, together with their
gradient. -/
theorem exists_norm_sq_le_of_hasScaleMass
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K c : ℝ) :
    ∃ C Λ₀ : ℝ, 0 < C ∧ ∀ (B : ℝ) (φ p : ℝ → Y → ℍ[ℝ]) (Λ x : ℝ → Y → ℝ), IsSlowScale e K Λ₀ Λ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => φ z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
      HasScaleMass K Λ φ e → (∀ t y, ‖φ t y‖ ≤ K * Λ t y ∧
        ‖p t y - star (pathGradient e x t y)‖ ≤ B * Λ t y ∧
        ‖∑ k, unit k * pathDeriv e p t y (unit k) - (‖φ t y‖ ^ 2 * x t y : ℝ)‖ ≤
          B * Λ t y ^ 2 + c * (‖p t y‖ + |x t y|)) →
      Integrable (fun z : ℝ × Y => (‖p z.1 z.2‖ ^ 2 + x z.1 z.2 ^ 2) / (1 + z.1 ^ 2) ^ 2)
        (volume.prod (frameVolume e)) →
      ∀ t y, ‖p t y‖ ^ 2 + (Λ t y * x t y) ^ 2 ≤ C * (B * Λ t y) ^ 2 := by
  obtain ⟨C₁, r₀, hC₁, hr₀, H₁⟩ := exists_ballCutoff he
  set q := 2 * C₁ * |K| with hq
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨C₂, Λ₂, hC₂, H₂⟩ := exists_integral_le_of_le he K c C₁ hq0
  obtain ⟨C₃, Λ₃, hC₃, H₃⟩ := exists_norm_sq_le_of_le he K c C₁
  set c₀ := 1 / (1 + q + 2 * C₁ ^ 2) with hc₀
  have hc : 0 < c₀ := by positivity
  have hc1 : c₀ + c₀ * q + 2 * (C₁ ^ 2 * c₀) = 1 := by
    rw [hc₀]
    field_simp
  have hcq : 0 ≤ c₀ * q := by positivity
  have hcC : 0 ≤ C₁ ^ 2 * c₀ := by positivity
  set G := 1024 * (C₁ * C₂ * C₃ * (1 + q) ^ 2) / c₀ ^ 4 with hG
  have hG0 : 0 < G := by positivity
  set S := 1 + 12 * G with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  clear_value c₀ G S
  refine ⟨2 * (G * S ^ 16 + 4 * C₃), max (max Λ₂ Λ₃) (max 1 (S ^ 3 / r₀)), by positivity,
    fun B φ p Λ x hΛ hφ hp hx hm hpx hi t₀ y₀ => ?_⟩
  have hΛ1 (t : ℝ) (y : Y) : (Λ₂ ≤ Λ t y ∧ Λ₃ ≤ Λ t y) ∧ 1 ≤ Λ t y ∧ S ^ 3 / r₀ ≤ Λ t y := by
    simpa only [max_le_iff] using hΛ.le t y
  have hΛ0 (t : ℝ) (y : Y) : 0 < Λ t y := one_pos.trans_le (hΛ1 t y).2.1
  obtain ⟨L, hL⟩ := hΛ.exists_le
  obtain ⟨r, hr⟩ := hΛ.exists_rate
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hpx t₀ y₀).1) (hΛ0 t₀ y₀)
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hpx t₀ y₀).2.1) (hΛ0 t₀ y₀)
  have hKr : 0 ≤ K * r := (mul_nonneg (hΛ0 t₀ y₀).le (abs_nonneg _)).trans ((hr t₀ y₀).2 0)
  rw [abs_of_nonneg hK] at hq
  have hL1 : 1 ≤ L := (hΛ1 t₀ y₀).2.1.trans (hL t₀ y₀)
  have := isFiniteMeasure_frameVolume he
  set μ := (volume : Measure ℝ).prod (frameVolume e)
  have hΛs := hΛ.contMDiff
  have hΛd (t : ℝ) (y : Y) (i : Fin 4) :
      |pathDeriv e (fun t y => Λ t y ^ 2) t y (unit i)| ≤ 2 * (K * r) := by
    have h1 := pathDeriv_comp (e := e) (g := fun x : ℝ => x ^ 2)
      (hΛs.mdifferentiableAt (x := (t, y)) (by simp)) (differentiableAt_pow 2) (unit i)
    have h2 := (hr t y).2 i
    rw [h1, fderiv_eq_smul_deriv]
    norm_num [abs_mul, abs_of_pos (hΛ0 t y)]
    linarith
  -- the size of the solution on the scale of the mass
  let n (z : ℝ × Y) : ℝ := ‖p z.1 z.2‖ ^ 2 / Λ z.1 z.2 ^ 2 + x z.1 z.2 ^ 2
  have hn : Continuous n := ((hp.continuous.norm.pow 2).div (hΛs.continuous.pow 2)
    fun z => (pow_pos (hΛ0 z.1 z.2) 2).ne').add (hx.continuous.pow 2)
  have hn0 (z : ℝ × Y) : 0 ≤ n z := by positivity
  have hn1 (z : ℝ × Y) :
      ‖p z.1 z.2‖ ^ 2 + (Λ z.1 z.2 * x z.1 z.2) ^ 2 = Λ z.1 z.2 ^ 2 * n z := by
    have := (hΛ0 z.1 z.2).ne'
    simp only [n]
    field_simp
  suffices h : n (t₀, y₀) ≤ 2 * (G * S ^ 16 + 4 * C₃) * B ^ 2 by
    rw [hn1 (t₀, y₀)]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)
  have hi' : Integrable (fun z : ℝ × Y => (‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2) /
      (1 + z.1 ^ 2) ^ 2) μ := by
    have hw : Continuous fun z : ℝ × Y => (1 + z.1 ^ 2) ^ 2 := by fun_prop
    refine (hi.const_mul (L ^ 2)).mono' (((hp.continuous.norm.pow 2).add
      ((continuous_const.mul hx.continuous).pow 2)).div hw
        fun z => by positivity).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : 1 * ‖p z.1 z.2‖ ^ 2 ≤ L ^ 2 * ‖p z.1 z.2‖ ^ 2 := by
      gcongr
      exact one_le_pow₀ hL1
    linarith
  set I := ∫ z : ℝ × Y, (‖p z.1 z.2‖ ^ 2 + (L * x z.1 z.2) ^ 2) / (1 + z.1 ^ 2) ^ 2 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun z => by positivity
  have key (T : ℝ) (hT : 1 ≤ T) (hT' : |t₀| ≤ T) : n (t₀, y₀) ≤
      2 * (G * S ^ 16 + 4 * C₃) * B ^ 2 + 102400 * C₃ * S ^ 18 / c₀ ^ 4 * I / T ^ 2 := by
    have hT0 : 0 < T := by linarith
    obtain ⟨z₁, hz₁, hmax⟩ := ((isCompact_Icc (a := t₀ - T) (b := t₀ + T)).prod
      (isCompact_univ (X := Y))).exists_isMaxOn ⟨(t₀, y₀), ⟨by constructor <;> linarith, trivial⟩⟩
        (f := fun z : ℝ × Y => (T - |z.1 - t₀|) ^ 6 * n z) (Continuous.continuousOn (by fun_prop))
    have hd0 : 0 ≤ T - |z₁.1 - t₀| :=
      sub_nonneg.2 (abs_le.2 ⟨by linarith [hz₁.1.1], by linarith [hz₁.1.2]⟩)
    have hdT : T - |z₁.1 - t₀| ≤ T := by linarith [abs_nonneg (z₁.1 - t₀)]
    have h0 : T ^ 6 * n (t₀, y₀) ≤ (T - |z₁.1 - t₀|) ^ 6 * n z₁ := by
      have := hmax (a := (t₀, y₀)) ⟨by constructor <;> linarith, trivial⟩
      simpa using this
    have hmax' (z : ℝ × Y) (hz : |z.1 - t₀| ≤ T) :
        (T - |z.1 - t₀|) ^ 6 * n z ≤ (T - |z₁.1 - t₀|) ^ 6 * n z₁ :=
      hmax (a := z) ⟨⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩, trivial⟩
    clear hmax
    set d := T - |z₁.1 - t₀| with hd
    have h1 : 0 ≤ 102400 * C₃ * S ^ 18 / c₀ ^ 4 * I / T ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (G * S ^ 16 + 4 * C₃) * B ^ 2 := by positivity
    rcases hd0.eq_or_lt with h | hd1
    · rw [← h] at h0
      have : n (t₀, y₀) ≤ 0 := by
        by_contra! h3
        have := mul_pos (pow_pos hT0 6) h3
        linarith
      linarith
    -- the values near the point
    have h3 (z : ℝ × Y) (hz : |z.1 - z₁.1| < d / 4) : n z ≤ 6 * n z₁ := by
      have h4 : |z.1 - t₀| ≤ |z.1 - z₁.1| + |z₁.1 - t₀| := abs_sub_le _ _ _
      have h5 : (3 / 4 * d) ^ 6 * n z ≤ d ^ 6 * n z₁ :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 6) (hn0 z)).trans
          (hmax' z (by linarith))
      refine le_of_mul_le_mul_left ?_ (pow_pos (by linarith : 0 < 3 / 4 * d) 6)
      have := mul_nonneg (pow_nonneg hd0 6) (hn0 z₁)
      linarith
    have ha0 : 0 < Λ z₁.1 z₁.2 := hΛ0 _ _
    have ha1 := hΛ1 z₁.1 z₁.2
    have hra := (hr z₁.1 z₁.2).1
    have hna := hn1 z₁
    have hLa := hL z₁.1 z₁.2
    have hlip {s : ℝ} {ψ : ℝ → Y → ℝ} (h : ∀ (f : ℝ → Y → ℝ) (M : ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
        (∀ t y i, |pathDeriv e f t y (unit i)| ≤ M) →
          ∀ t y, ψ t y ≠ 0 → |f t y - f z₁.1 z₁.2| ≤ C₁ * s * M) (t : ℝ) (y : Y)
        (ht : ψ t y ≠ 0) : |Λ t y ^ 2 - Λ z₁.1 z₁.2 ^ 2| ≤ C₁ * s * (2 * (K * r)) :=
      h (fun t y => Λ t y ^ 2) _ (hΛs.pow 2) hΛd t y ht
    generalize Λ z₁.1 z₁.2 = a at ha0 ha1 hra hna hLa hlip
    obtain ⟨⟨-, ha3⟩, ha1, har⟩ := ha1
    rw [div_le_iff₀ hr₀] at har
    have h4 {s : ℝ} (hs : 0 < s) (hsa : s * a ≤ c₀) (hsd : s ≤ d / 4) : ∃ ψ : ℝ → Y → ℝ,
        (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧ (ψ t y ≠ 0 → |t - z₁.1| < s ∧ a ≤ 2 * Λ t y)) ∧
        (∀ (f : ℝ → Y → ℝ) (M : ℝ),
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) →
          (∀ t y i, |pathDeriv e f t y (unit i)| ≤ M) →
            ∀ t y, ψ t y ≠ 0 → |f t y - f z₁.1 z₁.2| ≤ C₁ * s * M) ∧
        a ^ 2 * n z₁ ≤ C₃ * ((1 / s) ^ 4 * ∫ z, ψ z.1 z.2 ^ 6 *
          (‖p z.1 z.2‖ ^ 2 + (a * x z.1 z.2) ^ 2) ∂μ + (2 * B * a) ^ 2) := by
      have hsr : s ≤ r₀ := le_of_mul_le_mul_right (by linarith : s * a ≤ r₀ * a) ha0
      obtain ⟨ψ, hψ, hψ0, hψ1, -, hψ3⟩ := H₁ z₁.1 z₁.2 s hs hsr
      have h5 (t : ℝ) (y : Y) (h : ψ t y ≠ 0) : |t - z₁.1| < s :=
        not_le.1 fun h6 => h ((hψ1 t y).2.2.2 h6)
      have h6 (t : ℝ) (y : Y) (h : ψ t y ≠ 0) : Λ t y ^ 2 ≤ 2 * a ^ 2 ∧ a ≤ 2 * Λ t y := by
        have h7 : C₁ * s * (2 * (K * r)) ≤ c₀ * q * 1 ^ 3 / a * r := by
          have h8 : s ≤ c₀ / a := (le_div_iff₀ ha0).2 hsa
          calc _ ≤ C₁ * (c₀ / a) * (2 * (K * r)) := by gcongr
            _ = _ := by
              rw [hq]
              ring
        obtain ⟨h8, h9⟩ := scale_bounds ha0 (hΛ0 t y) hcq le_rfl hra (hr t y).1
          ((hlip hψ3 t y h).trans h7)
        have h10 : c₀ * q * a ^ 2 ≤ 1 * a ^ 2 := by
          gcongr
          linarith
        have h11 : c₀ * q * Λ t y ≤ 1 * Λ t y :=
          mul_le_mul_of_nonneg_right (by linarith) (hΛ0 t y).le
        constructor <;> linarith
      refine ⟨ψ, fun t y => ⟨(hψ1 t y).1, (hψ1 t y).2.1, fun h => ⟨h5 t y h, (h6 t y h).2⟩⟩, hψ3,
        ?_⟩
      exact H₃ B s a (n z₁) φ p Λ x ψ z₁.1 z₁.2 hB ha3 ha0 hs (by linarith) (hn0 z₁) hp hx hψ hψ0
        (fun t y => ⟨(hψ1 t y).1, (hψ1 t y).2.1, (hψ1 t y).2.2.1⟩) hna fun t y h => ⟨hΛ0 t y,
          (h6 t y h).1, h3 (t, y) ((h5 t y h).trans_le hsd), hpx t y⟩
    rcases le_or_gt (S ^ 3 / a) (d / 4) with h | h
    · have hs : 0 < S ^ 3 / a := by positivity
      obtain ⟨χ, hχ, hχ0, hχ1, hχ2, hχ3⟩ := H₁ z₁.1 z₁.2 (S ^ 3 / a) hs
        ((div_le_iff₀ ha0).2 (by linarith))
      obtain ⟨ψ, hψ1, hψ3, h5⟩ := h4 (s := c₀ / a) (by positivity) (div_mul_cancel₀ _ ha0.ne').le
        (le_trans (div_le_div_of_nonneg_right (by linarith) ha0.le) h)
      have h6 (t : ℝ) (y : Y) (h : χ t y ≠ 0) :
          Λ t y ^ 2 ≤ (1 + q) * S ^ 3 * a ^ 2 ∧ a ≤ (1 + q) * S * Λ t y :=
        scale_bounds ha0 (hΛ0 t y) hq0 hS1 hra (hr t y).1 ((hlip hχ3 t y h).trans_eq (by
          rw [hq]
          ring))
      have h7 := H₂ B S a (n z₁) φ p Λ x χ hB hS1 ha0 (hn0 z₁) hφ hp hx hΛs.continuous hm hχ
        (fun t y => ⟨(hχ1 t y).1, (hχ1 t y).2.1⟩) fun t y hty => ⟨(hΛ1 t y).1.1, hΛ0 t y,
          (h6 t y hty).1, (h6 t y hty).2, (hχ1 t y).2.2.1,
            h3 (t, y) ((not_le.1 fun h9 => hty ((hχ1 t y).2.2.2 h9)).trans_le h), (hpx t y).2⟩
      have h8 := le_of_ball hC₁ hC₂ hC₃ hc hq0 hG.symm hS.symm ha0 (hn0 z₁) hχ2 h7 ?_ h5
      · have h9 : n (t₀, y₀) ≤ n z₁ := le_of_mul_le_mul_left (h0.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hd0 hdT 6) (hn0 z₁))) (pow_pos hT0 6)
        linarith
      · refine integral_le_of_half_le ha0.le hp.continuous hx.continuous hΛs.continuous hχ
          (fun t y => ⟨(hψ1 t y).1, (hψ1 t y).2.1, (hχ1 t y).1⟩) fun t y hty =>
            ⟨?_, ((hψ1 t y).2.2 hty).2⟩
        have h10 := hψ3 χ (C₁ / (S ^ 3 / a)) hχ.1 (fun t y i =>
          (abs_pathDeriv_le_norm_pathGradient χ t y i).trans (hχ1 t y).2.2.1) t y hty
        have h11 : C₁ * (c₀ / a) * (C₁ / (S ^ 3 / a)) ≤ C₁ ^ 2 * c₀ := by
          calc _ = C₁ ^ 2 * c₀ / S ^ 3 := by field_simp
            _ ≤ _ := div_le_self hcC hS3
        rw [hχ0] at h10
        linarith [(abs_le.1 h10).1]
    · have hsd : c₀ * d / (4 * S ^ 3) ≤ d / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left (by linarith : c₀ ≤ S ^ 3) hd1.le
        linarith
      obtain ⟨ψ, hψ1, -, h5⟩ := h4 (by positivity) (by
        rw [lt_div_iff₀ ha0] at h
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h.le hc.le
        linarith) hsd
      have h6 := integral_le_of_abs_le ha0.le hLa hT hi' fun t y => ⟨(hψ1 t y).1, (hψ1 t y).2.1,
        fun h7 => by
          have h8 := ((hψ1 t y).2.2 h7).1
          have h9 := abs_sub_le t z₁.1 t₀
          have h10 := abs_sub_abs_le_abs_sub t t₀
          linarith⟩
      have h7 := le_of_small_ball hC₃ hc hS1 ha1 hI hd1 hdT h h0 h6 h5
      have h8 : 0 ≤ 2 * (G * S ^ 16 + 2 * C₃) * B ^ 2 := by positivity
      linarith
  refine ge_of_tendsto (x := atTop) (f := fun T : ℝ =>
    2 * (G * S ^ 16 + 4 * C₃) * B ^ 2 + 102400 * C₃ * S ^ 18 / c₀ ^ 4 * I / T ^ 2) ?_ ?_
  · have h1 := (tendsto_const_nhds (x := 2 * (G * S ^ 16 + 4 * C₃) * B ^ 2)).add
      ((tendsto_const_nhds (x := 102400 * C₃ * S ^ 18 / c₀ ^ 4 * I)).div_atTop
        (tendsto_pow_atTop (α := ℝ) two_ne_zero))
    rwa [add_zero] at h1
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop |t₀|] with T h1 h2
    exact key T h1 h2

end SeibergWitten.VortexSurface
