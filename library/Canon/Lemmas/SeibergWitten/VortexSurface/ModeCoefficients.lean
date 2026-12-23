/-
Products of modes along a holomorphic curve with other variations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.Plane
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# The coefficients of variations near modes

The modes along a holomorphic curve have nearly the products of the normal fields and the spinors on
the curve. Multiplication from the right by the unit fields `v` and `n` takes them to modes again,
up to small terms. A variation that is near a mode of the second type determines its spinor on the
curve, and this depends linearly on the variation.

## Main results

* `SeibergWitten.VortexSurface.exists_pathMean_modeValue_le`: modes with small entries.
* `SeibergWitten.VortexSurface.exists_pathMean_turnPair_mode_sub_le`: modes are nearly complex
  linear.
* `SeibergWitten.VortexSurface.exists_sqrt_curveIntegral_sub_mul_le`: the spinor on the curve of a
  multiple of a variation.
* `SeibergWitten.VortexSurface.exists_abs_integral_inner_snd_mode_sub_le`: products of spinors.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

variable {κ ρ r : ℝ} {g : ℂ → ℝ} {v n : Fin 3 → ℝ} {q w q' w' : ℍ[ℝ]}

/-- Modes depend linearly on their entries. -/
theorem modeValue_sub : modeValue κ g ρ r q w - modeValue κ g ρ r q' w' =
    modeValue κ g ρ r (q - q') (w - w') :=
  pair_ext (by simp [modeValue, smul_sub]) (by simp [modeValue, smul_sub])

/-- The complex structure on modes. -/
theorem turnPair_modeValue : turnPair v n (modeValue κ g ρ r q w) =
    modeValue κ g ρ r (q * imQ v) (w * imQ n) :=
  pair_ext (by simp [turnPair, modeValue]) (by simp [turnPair, modeValue])

/-- The complex structure is an isometry. -/
theorem norm_turnPair (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (V : SpinorPair) :
    ‖turnPair v n V‖ = ‖V‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖V.fst * imQ v‖ ^ 2 + ‖V.snd * imQ n‖ ^ 2 = _
  rw [norm_mul, norm_mul, norm_imQ hv, norm_imQ hn, mul_one, mul_one]

/-- The complex structure is antisymmetric. -/
theorem inner_turnPair (V W : SpinorPair) : ⟪turnPair v n V, W⟫ = -⟪V, turnPair v n W⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, neg_add]
  exact congrArg₂ _ (inner_mul_imQ _ _ _) (inner_mul_imQ _ _ _)

/-- The length of the spinor of a mode. -/
theorem norm_snd_modeValue : ‖(modeValue κ g ρ r q w).snd‖ = ‖modeValue κ g ρ r 0 w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [modeValue]

/-- **The length of modes** decays exponentially. -/
theorem exists_norm_modeValue_le (hg : IsProfile κ g) (hκ : 0 < κ) : ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ (ρ r : ℝ) (q w : ℍ[ℝ]), 0 ≤ ρ → 0 ≤ r →
      ‖modeValue κ g ρ r q w‖ ≤ C * ρ * Real.exp (-(b * (ρ * r))) * (‖q‖ + ‖w‖) := by
  obtain ⟨F, -, -, ⟨c, C, hc, h1⟩, -, h2⟩ := exists_modeDensity hg hκ
  have hC : 0 ≤ C := by
    have h3 := (h1 0 le_rfl).1
    rw [h2 0 le_rfl, mul_zero, neg_zero, Real.exp_zero, mul_one] at h3
    exact (by positivity : (0 : ℝ) ≤ _).trans h3
  refine ⟨c / 2, √C, half_pos hc, Real.sqrt_nonneg C, fun ρ r q w hρ hr => ?_⟩
  have hx : 0 ≤ ρ * r := mul_nonneg hρ hr
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 := (h1 _ hx).1
  have h4 : Real.exp (-(c * (ρ * r))) = Real.exp (-(c / 2 * (ρ * r))) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [h2 _ hx, h4] at h3
  have h7 (E s : ℝ) : (√C * ρ * E * s) ^ 2 = ρ ^ 2 * (C * E ^ 2 * s ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC]
    ring
  rw [norm_modeValue_sq, h7]
  generalize √(κ / 2) * (1 - (ρ * r * Real.exp (g (ρ * r : ℝ))) ^ 2) = x at *
  generalize Real.exp (g (ρ * r : ℝ)) * (1 + (ρ * r) ^ 2 * slope g (ρ * r)) = y at *
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)))
    (sq_nonneg ρ)
  have h6 : 0 ≤ x ^ 2 * (2 * ‖q‖ * ‖w‖ + ‖w‖ ^ 2) + y ^ 2 * (2 * ‖q‖ * ‖w‖ + ‖q‖ ^ 2) := by
    positivity
  linarith

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hg : IsProfile κ g) (hκ : 0 < κ)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hσ hd in
/-- Multiples of a spinor on the curve. -/
theorem IsTestField.spread_mul {x M : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
    (hX : IsTestField Ω (spread σ d foot x))
    (hM : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => M p.1 p.2) :
    IsTestField univ (fun t y => x t y * M t y) ∧
      IsTestField Ω (spread σ d foot fun t y => x t y * M t y) := by
  have h1 : IsTestField univ fun t y => x t y * M t y := hx.bilin (.mul ℝ ℍ[ℝ]) hM
  refine ⟨h1, hX.of_eq_zero (contMDiff_spread hσ.contMDiff hd h1.1) fun t y h => ?_⟩
  rcases smul_eq_zero.1 h with h | h <;> simp [spread, h]

include hn hn1 hv hvl hv1 hσ hd hc hg hκ

/-- **Modes with small entries.** -/
theorem exists_pathMean_modeValue_le : ∃ C, 0 ≤ C ∧ ∀ (K ρ : ℝ) (q w x : ℝ → Y → ℍ[ℝ]), 0 ≤ K →
    1 ≤ ρ → IsTestField univ x → IsTestField Ω (spread σ d foot x) →
    (∀ t y, ‖q t y‖ + ‖w t y‖ ≤ K * (1 + ρ * ‖σ t y‖) * ‖spread σ d foot x t y‖) →
      pathMean e (fun t y => modeValue κ g ρ ‖σ t y‖ (q t y) (w t y)) ≤
        C * K * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) := by
  obtain ⟨b, C, hb, hC, h1⟩ := exists_norm_modeValue_le hg hκ
  obtain ⟨C', hC', h2⟩ := exists_integral_mul_exp_le hn hn1 hv hvl hv1 hσ hd hc hb
  refine ⟨C * (1 + 2 / b) * √C', by positivity, fun K ρ q w x hK hρ hx hX h3 => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX
  have h5 (p : ℝ × Y) : ‖modeValue κ g ρ ‖σ p.1 p.2‖ (q p.1 p.2) (w p.1 p.2)‖ ^ 2 ≤
      (C * (1 + 2 / b) * K) ^ 2 * (ρ ^ 2 * (‖spread σ d foot x p.1 p.2‖ ^ 2 *
        Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))))) := by
    have h6 := h1 ρ ‖σ p.1 p.2‖ (q p.1 p.2) (w p.1 p.2) hρ0.le (norm_nonneg _)
    have h7 : (1 + ρ * ‖σ p.1 p.2‖) * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))) ≤
        (1 + 2 / b) * Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖))) := by
      have h8 : Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))) ≤ Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hb.le)
          (by positivity)))
      linarith [mul_exp_neg_le hb (ρ * ‖σ p.1 p.2‖)]
    have h8 : Real.exp (-(b * (ρ * ‖σ p.1 p.2‖))) =
        Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖))) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h9 : ‖modeValue κ g ρ ‖σ p.1 p.2‖ (q p.1 p.2) (w p.1 p.2)‖ ≤ C * (1 + 2 / b) * K *
        (ρ * (‖spread σ d foot x p.1 p.2‖ * Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖))))) := by
      refine h6.trans ((mul_le_mul_of_nonneg_left (h3 _ _) (by positivity)).trans ?_)
      calc _ = C * K * ρ * ‖spread σ d foot x p.1 p.2‖ *
            ((1 + ρ * ‖σ p.1 p.2‖) * Real.exp (-(b * (ρ * ‖σ p.1 p.2‖)))) := by ring
        _ ≤ C * K * ρ * ‖spread σ d foot x p.1 p.2‖ *
            ((1 + 2 / b) * Real.exp (-(b / 2 * (ρ * ‖σ p.1 p.2‖)))) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h9 2).trans_eq ?_
    rw [h8]
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  have h10 : (C * (1 + 2 / b) * √C' * K) ^ 2 = (C * (1 + 2 / b) * K) ^ 2 * C' := by
    rw [mul_right_comm, mul_pow _ (√C'), Real.sq_sqrt hC']
  rw [pathMean_sq, mul_pow _ (√(curveIntegral _ _ _ _)), Real.sq_sqrt hA, h10]
  refine (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) ?_ (.of_forall h5)).trans ?_
  · exact (((hX.integrable_mul_norm_sq he (Real.continuous_exp.comp
      ((hσ.contMDiff.continuous.norm.const_mul ρ).const_mul b).neg)).congr
        (.of_forall fun p => mul_comm _ _)).const_mul _).const_mul _
  · rw [integral_const_mul, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h2 ρ x hρ hx hX) (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm

/-- **Modes are nearly complex linear** in the normal field. -/
theorem exists_pathMean_turnPair_mode_sub_le : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (η : ℝ → Y → ℍ[ℝ]),
    1 ≤ ρ → IsTestField univ η → IsTestField Ω (spread σ d foot η) →
      pathMean e (fun t y => turnPair (v t y) (direction he u y)
          (mode v e κ g ρ σ (normalField he u v σ d foot η) t y) -
        mode v e κ g ρ σ (normalField he u v σ d foot fun s z =>
          η s z * imQ (direction he u z)) t y) ≤
        C / ρ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_pathMean_modeValue_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_field_sub_foot_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C₂, hC₂, h2⟩ := hσ.exists_norm_normalVector_add_le hn1 hv1 hK
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hα (t : ℝ) (y : Y) (w : ℍ[ℝ]) : ‖alphaPart (v t y) (direction he u y) w‖ ≤ ‖w‖ :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (norm_sq_eq (φ := w) (hv1 t y) (hn1 y)).symm) (norm_nonneg w)
  refine ⟨C₀ * (C₂ + 4 * K * C₁ + C₁), by positivity, fun ρ η hρ hη hη' => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  simp only [mode, turnPair_modeValue, modeValue_sub]
  rw [mul_div_assoc]
  refine h0 ((C₂ + 4 * K * C₁ + C₁) / ρ) ρ _ _ η (by positivity) hρ hη hη' fun t y => ?_
  have h3 : spread σ d foot (fun s z => η s z * imQ (direction he u z)) t y =
      spread σ d foot η t y * imQ (direction he u (foot (t, y)).2) := by
    simp only [spread, smul_mul_assoc]
  have h10 : (C₂ + 4 * K * C₁ + C₁) * ‖σ t y‖ * ‖spread σ d foot η t y‖ ≤
      (C₂ + 4 * K * C₁ + C₁) / ρ * (1 + ρ * ‖σ t y‖) * ‖spread σ d foot η t y‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
    have : 0 ≤ C₂ + 4 * K * C₁ + C₁ := by positivity
    linarith
  refine le_trans ?_ h10
  rcases eq_or_ne (spread σ d foot η t y) 0 with h4 | h4
  · simp [normalField, h3, h4, alphaPart, normalVector]
  obtain ⟨hp, hp1, -, hp3⟩ := hη'.foot_mem hd (p := (t, y)) h4
  have h5 := (h1 (t, y) hp1 hp3).2
  rw [normalField, normalField, h3]
  generalize spread σ d foot η t y = W at *
  have h6 : ‖alphaPart (v t y) (direction he u y) W * imQ (direction he u y) -
      alphaPart (v t y) (direction he u y) (W * imQ (direction he u (foot (t, y)).2))‖ ≤
        C₁ * ‖σ t y‖ * ‖W‖ := by
    have h7 : alphaPart (v t y) (direction he u y) W * imQ (direction he u y) -
        alphaPart (v t y) (direction he u y) (W * imQ (direction he u (foot (t, y)).2)) =
          alphaPart (v t y) (direction he u y)
            (W * (imQ (direction he u y) - imQ (direction he u (foot (t, y)).2))) := by
      simp only [alphaPart]
      rw [smul_mul_assoc, ← smul_sub]
      congr 1
      noncomm_ring
    rw [h7]
    refine (hα t y _).trans ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h5 (norm_nonneg W)
  have h7 := h2 t y hp _ (imQ_mul_alphaPart (φ := W) (hv1 t y) (hn1 y))
  have h8 := hα t y W
  generalize alphaPart (v t y) (direction he u y) W = a at *
  generalize alphaPart (v t y) (direction he u y) (W * imQ (direction he u (foot (t, y)).2)) = b
    at *
  have h9 := hK.norm_normalVector_le t y (a * imQ (direction he u y) - b)
  have h11 : normalVector e σ t y (a * imQ (direction he u y) - b) =
      normalVector e σ t y (a * imQ (direction he u y)) - normalVector e σ t y b := by
    have h12 (x : ℍ[ℝ]) := normalVector_eq_adjoint (e := e) (σ := σ) (t, y) x
    simp only [h12, map_sub]
  rw [h11] at h9
  have h12 : ‖star (normalVector e σ t y a) * imQ (v t y) * imQ (v t y) -
      star (normalVector e σ t y b) * imQ (v t y)‖ =
        ‖(normalVector e σ t y (a * imQ (direction he u y)) +
          imQ (v t y) * normalVector e σ t y a) -
            (normalVector e σ t y (a * imQ (direction he u y)) - normalVector e σ t y b)‖ := by
    rw [← sub_mul, norm_mul, norm_imQ (hv1 t y), mul_one, ← norm_star, star_sub, star_mul,
      star_star, star_star, star_imQ, ← norm_neg]
    congr 1
    noncomm_ring
  rw [h12]
  have h13 := norm_sub_le_of_le h7 h9
  have h14 := mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_four hK0)
  have h15 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hC₂ (norm_nonneg (σ t y)))
  linarith

/-- The spinors of modes control the spinors on the curve. -/
theorem exists_sqrt_curveIntegral_le_pathMean : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ)
    (x : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ → IsTestField univ x → IsTestField Ω (spread σ d foot x) →
      √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) ≤
        C * pathMean e fun t y => modeValue κ g ρ ‖σ t y‖ 0 (spread σ d foot x t y) := by
  obtain ⟨F, hF, hF0, ⟨b, C₁, hb, hF1⟩, hF2⟩ := exists_spinorDensity hg hκ
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_radial_sub_le hn hn1 hv hvl hv1 hσ hd hc hF hF0 hb hF1
  have hc0 := integral_norm_modeValue_sq_pos hg hκ (a := 0) (b := 1) (.inr one_ne_zero)
  have hFc : ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 0 1‖ ^ 2 = ∫ z : ℂ, F ‖z‖ := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [norm_modeValue_sq, hF2 _ (norm_nonneg z)]
  rw [hFc] at hc0
  set c := ∫ z : ℂ, F ‖z‖
  refine ⟨√(2 / c), max 1 (2 * C / c), Real.sqrt_nonneg _, fun ρ x hρ hx hX => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
  have h2 := abs_le.1 (h1 ρ x hρ0 hx hX)
  have hA := curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hx hX
  have h3 : C / ρ ≤ c / 2 := by
    have h4 : 2 * C / c ≤ ρ := (le_max_right _ _).trans hρ
    rw [div_le_iff₀ hc0] at h4
    rw [div_le_iff₀ hρ0]
    linarith
  have h4 : pathMean e (fun t y => modeValue κ g ρ ‖σ t y‖ 0 (spread σ d foot x t y)) ^ 2 =
      ρ ^ 2 * ∫ p : ℝ × Y, F (ρ * ‖σ p.1 p.2‖) * ‖spread σ d foot x p.1 p.2‖ ^ 2
        ∂(volume.prod (frameVolume e)) := by
    rw [pathMean_sq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [norm_modeValue_sq, hF2 _ (mul_nonneg hρ0.le (norm_nonneg (σ p.1 p.2))), norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (pathMean_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), h4, div_mul_eq_mul_div, le_div_iff₀ hc0]
  linarith [mul_le_mul_of_nonneg_right h3 hA]

/-- **The spinor on the curve** of a variation and of its multiple. -/
theorem exists_sqrt_curveIntegral_sub_mul_le (K : ℝ) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ) (M x x' : ℝ → Y → ℍ[ℝ]) (V V' : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => M p.1 p.2) →
      (∀ t y, ‖M t y‖ ≤ 1) → (∀ t y k, ‖pathDeriv e M t y (unit k)‖ ≤ K) → IsTestField Ω V →
      IsTestField Ω V' → (∀ t y, (V' t y).snd = (V t y).snd * M t y) → IsTestField univ x →
      IsTestField Ω (spread σ d foot x) → IsTestField univ x' →
      IsTestField Ω (spread σ d foot x') →
        √(curveIntegral e σ foot fun t y => ‖x' t y - x t y * M t y‖ ^ 2) ≤
          C * (pathMean e (fun t y => V t y - comode he u κ g ρ σ (spread σ d foot x) t y) +
            pathMean e (fun t y => V' t y - comode he u κ g ρ σ (spread σ d foot x') t y) +
            ρ⁻¹ * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_pathMean_modeValue_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sub_foot_le hn hn1 hv hv1 hσ hd hc K
  obtain ⟨C₂, ρ₂, hC₂, h2⟩ :=
    exists_sqrt_curveIntegral_le_pathMean hn hn1 hv hvl hv1 hσ hd hc hg hκ
  refine ⟨C₂ * (1 + C₀ * C₁), max 1 ρ₂, by positivity,
    fun ρ M x x' V V' hρ hM hM1 hMK hV hV' hVM hx hX hx' hX' => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hxM, hXM⟩ := hx.spread_mul hσ hd hX hM
  have hz : (spread σ d foot fun t y => x' t y - x t y * M t y) = fun t y =>
      spread σ d foot x' t y - spread σ d foot (fun t y => x t y * M t y) t y :=
    funext fun t => funext fun y => smul_sub _ _ _
  have hZ : IsTestField Ω (spread σ d foot fun t y => x' t y - x t y * M t y) := by
    rw [hz]
    exact hX'.sub hXM
  have h3 := h2 ρ _ ((le_max_right _ _).trans hρ) (hx'.sub hxM) hZ
  have hT {q : ℝ → Y → ℍ[ℝ]} (hq : IsTestField Ω q) :
      IsTestField Ω fun t y => modeValue κ g ρ ‖σ t y‖ 0 (q t y) :=
    hq.of_eq_zero (contMDiff_modeValue hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      (q := fun _ _ => 0) contMDiff_const hq.1) fun t y h => by simp [modeValue, h]
  have f1 := hV.sub (isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hX)
  have f2 := hV'.sub (isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hX')
  have f3 := hT ((hX.bilin (.mul ℝ ℍ[ℝ]) hM).sub hXM)
  have f4 := hT (hX'.sub (hX.bilin (.mul ℝ ℍ[ℝ]) hM))
  have h4 := f1.pathMean_le_add he f2 zero_le_one zero_le_one
    (F := fun t y => modeValue κ g ρ ‖σ t y‖ 0
      (spread σ d foot x' t y - spread σ d foot x t y * M t y)) fun t y => ?_
  · have h5 := f4.pathMean_le_add he f3 zero_le_one zero_le_one
      (F := fun t y => modeValue κ g ρ ‖σ t y‖ 0
        (spread σ d foot (fun t y => x' t y - x t y * M t y) t y)) fun t y => ?_
    · have h6 := h0 (C₁ / ρ) ρ (fun _ _ => 0) (fun t y => spread σ d foot x t y * M t y -
        spread σ d foot (fun t y => x t y * M t y) t y) x (by positivity) hρ1 hx hX fun t y => ?_
      · rw [one_mul, one_mul] at h4 h5
        have hA := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2)
        have p1 := pathMean_nonneg (e := e) fun t y =>
          V t y - comode he u κ g ρ σ (spread σ d foot x) t y
        have p2 := pathMean_nonneg (e := e) fun t y =>
          V' t y - comode he u κ g ρ σ (spread σ d foot x') t y
        rw [mul_assoc]
        refine h3.trans (mul_le_mul_of_nonneg_left (h5.trans ((add_le_add h4 h6).trans ?_)) hC₂)
        generalize √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) = A at *
        generalize pathMean e (fun t y => V t y - comode he u κ g ρ σ (spread σ d foot x) t y) = P₁
          at *
        generalize pathMean e (fun t y => V' t y - comode he u κ g ρ σ (spread σ d foot x') t y) =
          P₂ at *
        have h7 : C₀ * (C₁ / ρ) * A = C₀ * C₁ * (ρ⁻¹ * A) := by ring
        have h8 : 0 ≤ ρ⁻¹ * A + C₀ * C₁ * (P₁ + P₂) := by positivity
        rw [h7]
        linarith
      · rw [norm_zero, zero_add]
        have h7 : spread σ d foot x t y * M t y - spread σ d foot (fun t y => x t y * M t y) t y =
            spread σ d foot x t y * (M t y - M (foot (t, y)).1 (foot (t, y)).2) := by
          simp only [spread, mul_sub, smul_mul_assoc]
        rw [h7, norm_mul, mul_comm]
        rcases eq_or_ne (spread σ d foot x t y) 0 with h8 | h8
        · rw [h8, norm_zero, mul_zero, mul_zero]
        obtain ⟨-, hp1, -, hp3⟩ := hX.foot_mem hd (p := (t, y)) h8
        refine mul_le_mul_of_nonneg_right ((h1 M hM hMK (t, y) hp1 hp3).trans ?_) (norm_nonneg _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
        linarith
    · rw [one_mul, one_mul]
      refine (norm_le_norm_add_norm_sub' _ (modeValue κ g ρ ‖σ t y‖ 0
        (spread σ d foot x' t y - spread σ d foot x t y * M t y))).trans_eq ?_
      rw [modeValue_sub, sub_self, hz, sub_sub_sub_cancel_left]
      rfl
  · rw [one_mul, one_mul]
    have h5 : (modeValue κ g ρ ‖σ t y‖ 0
        (spread σ d foot x' t y - spread σ d foot x t y * M t y)).snd =
          (V t y - comode he u κ g ρ σ (spread σ d foot x) t y).snd * M t y -
            (V' t y - comode he u κ g ρ σ (spread σ d foot x') t y).snd := by
      simp only [WithLp.sub_snd, hVM, comode, modeValue, WithLp.smul_snd, WithLp.toLp_snd, sub_mul,
        smul_sub, smul_mul_assoc]
      abel
    rw [← norm_snd_modeValue (q := 0), h5]
    refine norm_sub_le_of_le ?_ (WithLp.norm_snd_le _ _)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hM1 t y)).trans (WithLp.norm_snd_le _ _)

/-- **Products of spinors** with those of modes. -/
theorem exists_abs_integral_inner_snd_mode_sub_le : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (x η : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair), 1 ≤ ρ → IsTestField Ω V → IsTestField univ x →
    IsTestField Ω (spread σ d foot x) → IsTestField univ η → IsTestField Ω (spread σ d foot η) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
      |∫ p : ℝ × Y, ⟪(V p.1 p.2).snd,
          (mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2).snd⟫
            ∂(volume.prod (frameVolume e)) - (∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 0 1‖ ^ 2) *
              curveIntegral e σ foot fun t y => ⟪x t y, η t y⟫| ≤
        C * (pathMean e (fun t y => V t y - comode he u κ g ρ σ (spread σ d foot x) t y) +
          ρ⁻¹ * √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2)) *
            √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_pathMean_modeValue_le hn hn1 hv hvl hv1 hσ hd hc hg hκ
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_field_sub_foot_le hn hn1 hv hvl hv1 hσ hd hc
  obtain ⟨F, hF, hF0, ⟨b, C₂, hb, hF1⟩, hF2⟩ := exists_spinorDensity hg hκ
  obtain ⟨C₃, hC₃, h2⟩ := exists_abs_integral_inner_sub_le hn hn1 hv hvl hv1 hσ hd hc hF hF0 hb hF1
  have hFc : ∫ z : ℂ, ‖modeValue κ g 1 ‖z‖ 0 1‖ ^ 2 = ∫ z : ℂ, F ‖z‖ := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [norm_modeValue_sq, hF2 _ (norm_nonneg z)]
  rw [hFc]
  refine ⟨C₀ + C₀ * (C₀ * (2 * C₁)) + C₃, by positivity,
    fun ρ x η V hρ hV hx hX hη hη' hηv => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hT {q : ℝ → Y → ℍ[ℝ]} (hq : IsTestField Ω q) :
      IsTestField Ω fun t y => modeValue κ g ρ ‖σ t y‖ 0 (q t y) :=
    hq.of_eq_zero (contMDiff_modeValue hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
      (q := fun _ _ => 0) contMDiff_const hq.1) fun t y h => by simp [modeValue, h]
  have hh := isTestField_normalField (he := he) (u := u) hn hv hη'
  have f1 := (hV.sub (isTestField_comode hg hρ0 hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    hX)).isCompactPath
  have f2 := (hT hh).isCompactPath
  have f3 := (hT hX).isCompactPath
  have f4 := (hT (hh.sub hη')).isCompactPath
  have f5 := (hT hη').isCompactPath
  have h3 (p : ℝ × Y) : ⟪(V p.1 p.2).snd,
      (mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2).snd⟫ =
        ⟪V p.1 p.2 - comode he u κ g ρ σ (spread σ d foot x) p.1 p.2,
          modeValue κ g ρ ‖σ p.1 p.2‖ 0 (normalField he u v σ d foot η p.1 p.2)⟫ +
        ⟪modeValue κ g ρ ‖σ p.1 p.2‖ 0 (spread σ d foot x p.1 p.2),
          modeValue κ g ρ ‖σ p.1 p.2‖ 0 (normalField he u v σ d foot η p.1 p.2 -
            spread σ d foot η p.1 p.2)⟫ +
        ρ ^ 2 * (F (ρ * ‖σ p.1 p.2‖) *
          ⟪spread σ d foot x p.1 p.2, spread σ d foot η p.1 p.2⟫) := by
    rw [hF2 _ (mul_nonneg hρ0.le (norm_nonneg (σ p.1 p.2)))]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, comode, mode, modeValue,
      WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd, smul_zero,
      inner_zero_right, zero_add, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, smul_sub]
    ring
  have g1 := f1.abs_integral_inner_le he f2
  have g2 := f3.abs_integral_inner_le he f4
  have g3 := h2 ρ x η hρ0 hx hX hη hη'
  have i1 := f1.integrable_inner he f2
  have i2 := f3.integrable_inner he f4
  have i3 := ((hX.isCompactPath.of_eq_zero (g := fun t y => F (ρ * ‖σ t y‖) • spread σ d foot x t y)
    ((hF.continuous.comp (hσ.contMDiff.continuous.norm.const_mul ρ)).smul hX.1.continuous)
      fun t y h => by rw [h, smul_zero]).integrable_inner he hη'.isCompactPath).const_mul (ρ ^ 2)
  simp only [real_inner_smul_left] at i3
  have j1 := h0 1 ρ (fun _ _ => 0) (normalField he u v σ d foot η) η zero_le_one hρ hη hη'
    fun t y => by
      rw [norm_zero, zero_add, one_mul]
      refine (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
        (norm_sq_eq (φ := spread σ d foot η t y) (hv1 t y) (hn1 y)).symm) (norm_nonneg _)).trans ?_
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
  have j2 := h0 1 ρ (fun _ _ => 0) (spread σ d foot x) x zero_le_one hρ hx hX fun t y => by
    rw [norm_zero, zero_add, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
  have j3 := h0 (2 * C₁ / ρ) ρ (fun _ _ => 0) (fun t y => normalField he u v σ d foot η t y -
    spread σ d foot η t y) η (by positivity) hρ hη hη' fun t y => by
      have h4 : normalField he u v σ d foot η t y - spread σ d foot η t y =
          -betaPart (v t y) (direction he u y) (spread σ d foot η t y) := by
        rw [normalField, sub_eq_iff_eq_add, eq_neg_add_iff_add_eq, add_comm, alphaPart_add_betaPart]
      rw [norm_zero, zero_add, h4, norm_neg]
      rcases eq_or_ne (spread σ d foot η t y) 0 with h5 | h5
      · simp [h5, betaPart]
      obtain ⟨-, hp1, -, hp3⟩ := hη'.foot_mem hd (p := (t, y)) h5
      have h6 : imQ (v (foot (t, y)).1 (foot (t, y)).2) * spread σ d foot η t y =
          spread σ d foot η t y * imQ (direction he u (foot (t, y)).2) := by
        rw [spread, mul_smul_comm, hηv, smul_mul_assoc]
      have h7 := h1 (t, y) hp1 hp3
      refine (norm_betaPart_le_of_mul_eq (hv1 t y) (hn1 _) h6).trans
        (mul_le_mul_of_nonneg_right ((add_le_add h7.1 h7.2).trans ?_) (norm_nonneg _))
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
      linarith
  have h4 : ∫ p : ℝ × Y, ⟪(V p.1 p.2).snd,
      (mode v e κ g ρ σ (normalField he u v σ d foot η) p.1 p.2).snd⟫
        ∂(volume.prod (frameVolume e)) = _ :=
    (integral_congr_ae (.of_forall h3)).trans (integral_add' (i1.add i2) i3)
  rw [integral_add i1 i2, integral_const_mul] at h4
  rw [h4]
  have hA := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2)
  have hB := Real.sqrt_nonneg (curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)
  have hP := pathMean_nonneg (e := e) fun t y =>
    V t y - comode he u κ g ρ σ (spread σ d foot x) t y
  have k1 := g1.trans (mul_le_mul_of_nonneg_left j1 hP)
  have k2 := g2.trans (mul_le_mul j2 j3 (pathMean_nonneg _) (by positivity))
  generalize √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) = A at *
  generalize √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) = E at *
  generalize pathMean e (fun t y => V t y - comode he u κ g ρ σ (spread σ d foot x) t y) = N at *
  have k3 := abs_add_three _ _ _ |>.trans (add_le_add (add_le_add k1 k2) g3)
  rw [← add_sub_assoc] at k3
  have k4 : 0 ≤ ((C₀ * (C₀ * (2 * C₁)) + C₃) * N + C₀ * (ρ⁻¹ * A)) * E := by positivity
  simp only [div_eq_mul_inv] at k3
  linarith

end SeibergWitten.VortexSurface
