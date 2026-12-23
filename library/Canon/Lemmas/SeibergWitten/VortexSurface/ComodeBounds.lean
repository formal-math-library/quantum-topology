/-
Bounds for the modes of the second type along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowComode

/-!
# Bounds for the modes of the second type

The modes of the second type decay exponentially away from the curve. Their one-forms are nearly
orthogonal to the direction of the vortex.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_comode_le`
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hg : IsProfile κ g) (hκ : 0 < κ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
include hn hn1 hv hvl hσ

/-- The derivatives of a normal section solve the equation of holomorphic functions at the curve. -/
theorem exists_norm_sum_star_unit_mul_le : ∃ C, 0 ≤ C ∧ ∀ t y, (t, y) ∈ Ω →
    ‖∑ k, star (unit k) * pathDeriv e σ t y (unit k)‖ ≤ C * ‖σ t y‖ := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨|C| * K + 4 * K * K + K + K, by positivity, fun t y hy => ?_⟩
  have h1 : ∑ k, star (unit k) * pathDeriv e σ t y (unit k) =
      (pathDirac he u P σ t y -
        (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)) +
      (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y) +
      (1 / 2 : ℝ) • (star (P t y) * σ t y * imQ (direction he u y)) + dirac he u y 0 (σ t y) 0 := by
    have h2 := pathDirac_eq_sum (he := he) (u := u) 0 σ t y
    simp only [spinorDeriv, Pi.zero_apply, inner_zero_left, mul_zero, zero_smul, sub_zero] at h2
    rw [pathDirac_eq_sub 0 P, h2, Pi.zero_apply, Pi.zero_apply, sub_zero]
    abel
  have h3 : ‖pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y‖ ≤ 8 * K * ‖σ t y‖ := by
    refine (norm_sum_le_of_le _ (n := fun _ => 2 * K * ‖σ t y‖) fun k _ => ?_).trans_eq
      (by simp; ring)
    rw [norm_smul, norm_unit, mul_one, pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (by simp)),
      Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) two_pos.le
    simpa [norm_unit] using hK.norm_deriv_le t y (unit k)
  have h4 := hK.norm_le t y
  have h5 := norm_nonneg (σ t y)
  rw [h1]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (r₁ := |C| * K * ‖σ t y‖)
    ((hC t y hy).trans ?_) (r₂ := 4 * K * K * ‖σ t y‖) ?_) (r₂ := K * ‖σ t y‖) ?_)
      (hK.norm_dirac_le y (σ t y))).trans_eq (by ring)
  · rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) h4 h5 (abs_nonneg C)) h5
  · rw [norm_smul, norm_mul, norm_star, Real.norm_of_nonneg (by norm_num)]
    nlinarith [mul_le_mul h3 (hK.norm_spinor_le t y) (norm_nonneg _) (by positivity)]
  · rw [norm_smul, norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right (hK.norm_form_le t y) h5, mul_nonneg hK0 h5]

include hv1

/-- The one-form of a mode of the second type is nearly orthogonal to the vortex. -/
theorem exists_abs_inner_comodeForm_le : ∃ C, 0 ≤ C ∧ ∀ t y, (t, y) ∈ Ω → ∀ w,
    |⟪comodeForm e (direction he u y) σ t y w, imQ (v t y)⟫| ≤ C * ‖σ t y‖ * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sum_star_unit_mul_le hn hn1 hv hvl hσ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  refine ⟨C + 4 * K, add_nonneg hC0 (by linarith [hK.one_le]), fun t y hy w => ?_⟩
  have h1 (q : ℍ[ℝ]) : ⟪q.im, imQ (v t y)⟫ = ⟪q, imQ (v t y)⟫ := by
    simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 (q : ℍ[ℝ]) : imQ (v t y) * q = q * imQ (direction he u y) -
      (2 : ℝ) • (betaPart (v t y) (direction he u y) q * imQ (direction he u y)) := by
    have h3 := imQ_mul_alphaPart (φ := q) (hv1 t y) (hn1 y)
    have h4 := imQ_mul_betaPart (φ := q) (hv1 t y) (hn1 y)
    conv_lhs => rw [← alphaPart_add_betaPart (v t y) (direction he u y) q, mul_add, h3, h4]
    conv_rhs => enter [1]; rw [← alphaPart_add_betaPart (v t y) (direction he u y) q, add_mul]
    rw [two_smul]
    abel
  have h3 (a b : ℍ[ℝ]) : ⟪a * imQ (direction he u y), b * imQ (direction he u y)⟫ = ⟪a, b⟫ := by
    rw [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg_one,
      inner_neg_right, neg_neg]
  have h4 (k : Fin 4) : ⟪unit k * w * imQ (direction he u y) * star (pathDeriv e σ t y (unit k)),
      imQ (v t y)⟫ = ⟪w, star (unit k) * pathDeriv e σ t y (unit k)⟫ -
        2 * ⟪unit k * w, betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))⟫ := by
    rw [inner_mul_star_left, h2, inner_sub_right, inner_smul_right, h3, h3]
    congr 1
    simp [Quaternion.inner_def]
    ring
  have h5 : ⟪∑ k, unit k * w * imQ (direction he u y) * star (pathDeriv e σ t y (unit k)),
      imQ (v t y)⟫ = ⟪w, ∑ k, star (unit k) * pathDeriv e σ t y (unit k)⟫ - 2 * ∑ k,
        ⟪unit k * w, betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))⟫ := by
    rw [sum_inner, inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => h4 k
  have h6 := (abs_real_inner_le_norm w _).trans
    (mul_le_mul_of_nonneg_left (hC t y hy) (norm_nonneg w))
  have h7 : |∑ k, ⟪unit k * w, betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))⟫| ≤
      4 * K * ‖σ t y‖ * ‖w‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      K * ‖σ t y‖ * ‖w‖) fun k _ => ?_).trans_eq (by simp; ring))
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_unit, one_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [norm_unit] using hK.norm_betaPart_le t y (unit k)
  rw [comodeForm, real_inner_smul_left, h1, h5, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
  have h8 := abs_sub ⟪w, ∑ k, star (unit k) * pathDeriv e σ t y (unit k)⟫ (2 * ∑ k,
    ⟪unit k * w, betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))⟫)
  rw [abs_mul, abs_two] at h8
  have h9 : 0 ≤ C * ‖σ t y‖ * ‖w‖ := by positivity
  linarith

include hg hκ

/-- **Modes of the second type** decay exponentially, and are nearly orthogonal to the direction of
the vortex. -/
theorem exists_norm_comode_le : ∃ C c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ →
    ∀ (w : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y), (t, y) ∈ Ω →
      ‖comode he u κ g ρ σ w t y‖ ≤ C * ρ * Real.exp (-(c * ρ * ‖σ t y‖)) * ‖w t y‖ ∧
      ∀ a b : ℝ, |⟪comode he u κ g ρ σ w t y, WithLp.toLp 2 (a + b • imQ (v t y), 0)⟫| ≤
        C * Real.exp (-(c * ρ * ‖σ t y‖)) * ‖w t y‖ * |b| := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := exists_norm_comode_sq_le hg hκ hn1 hσ
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_inner_comodeForm_le hn hn1 hv hvl hv1 hσ
  obtain ⟨C₃, δ, h3⟩ := hg.exists_radialBounds hκ
  have hC₃ := h3.nonneg
  have hE (c ρ x : ℝ) (hc : min (c₁ / 2) δ ≤ c) (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
      Real.exp (-(c * (ρ * x))) ≤ Real.exp (-(min (c₁ / 2) δ * ρ * x)) := by
    rw [mul_assoc]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (mul_nonneg hρ hx)))
  refine ⟨√C₁ + √(κ / 2) * C₂ * C₃, min (c₁ / 2) δ, 0, lt_min (half_pos hc₁) h3.pos,
    fun ρ hρ w t y hy => ⟨?_, fun a b => ?_⟩⟩
  · refine (le_of_pow_le_pow_left₀ two_ne_zero (b := √C₁ * ρ *
      Real.exp (-(c₁ / 2 * (ρ * ‖σ t y‖))) * ‖w t y‖) (by positivity) ((h1 ρ w t y hρ).trans_eq
        ?_)).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) hρ) (hE _ _ _ (min_le_left _ _) hρ
            (norm_nonneg _)) (Real.exp_pos _).le (by positivity)) (norm_nonneg _))
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₁, ← Real.exp_nat_mul]
    ring_nf
  · have hx : 0 ≤ ρ * ‖σ t y‖ := by positivity
    have h4 : ⟪comode he u κ g ρ σ w t y, WithLp.toLp 2 (a + b • imQ (v t y), 0)⟫ =
        -(√(κ / 2) * (ρ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2))) *
          (b * ⟪comodeForm e (direction he u y) σ t y (w t y), imQ (v t y)⟫) := by
      have h5 : ⟪comodeForm e (direction he u y) σ t y (w t y), (a : ℍ[ℝ])⟫ = 0 := by
        simp [comodeForm, Quaternion.inner_def]
      rw [← real_inner_smul_right, ← zero_add ⟪_, b • imQ (v t y)⟫, ← h5, ← inner_add_right]
      change ⟪modeValue κ g ρ ‖σ t y‖ (comodeForm e (direction he u y) σ t y (w t y)) _, _⟫ = _
      rw [modeValue, real_inner_smul_left, WithLp.prod_inner_apply]
      simp only [real_inner_smul_left, inner_zero_right, add_zero]
      ring
    have h5 : ρ * ‖σ t y‖ * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) ≤
        C₃ * Real.exp (-(min (c₁ / 2) δ * ρ * ‖σ t y‖)) := by
      refine ((mul_le_mul_of_nonneg_right ?_ (h3.one_sub_nonneg _ hx)).trans
        (h3.mul_one_sub_le _ hx)).trans (mul_le_mul_of_nonneg_left (hE _ _ _ (min_le_right _ _) hρ
          (norm_nonneg _)) hC₃)
      exact (by linarith : ρ * ‖σ t y‖ ≤ 1 + ρ * ‖σ t y‖).trans
        (le_self_pow₀ (by linarith) four_ne_zero)
    have h6 := h3.one_sub_nonneg _ hx
    rw [h4, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_mul]
    generalize 1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2 = X at *
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 t y hy (w t y))
      (abs_nonneg b)) (by positivity)).trans ?_
    have h7 := mul_le_mul_of_nonneg_left h5 (a := √(κ / 2) * C₂ * (‖w t y‖ * |b|)) (by positivity)
    have h8 : 0 ≤ √C₁ * Real.exp (-(min (c₁ / 2) δ * ρ * ‖σ t y‖)) * ‖w t y‖ * |b| := by positivity
    linarith

end SeibergWitten.VortexSurface
