/-
Sections whose vortices are near each other.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallDerivatives

/-!
# Sections with near vortices

Let the vortices of width `ρ⁻¹` along the zeros of two sections differ by at most `ε * ρ`, where
`ε ≥ ρ⁻¹` is small. Then the sections differ by terms of order `ε / ρ` near their zeros, and their
squared lengths by terms of order `ε / ρ ^ 2`. The derivative of a normal section is given by that
of its squared length, so the derivatives of the sections are near each other as well.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_smul_pathDeriv_sub_le`: the derivative of
  a normal section.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_norm_pathDeriv_sub_le`: sections with near
  vortices have near derivatives.
-/

open Manifold Set SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The square root is closer to one. -/
private theorem abs_sqrt_sub_one_le (x : ℝ) : |√x - 1| ≤ |x - 1| := by
  rcases le_total x 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, zero_sub, abs_neg, abs_one, abs_of_nonpos (by linarith)]
    linarith
  · have h1 : |x - 1| = |√x - 1| * (√x + 1) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ √x + 1), ← abs_mul]
      congr 1
      linarith [Real.mul_self_sqrt h]
    rw [h1]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg x])

/-- Two spinors with near components along near spinors `s` and `s'`. -/
private theorem norm_mul_norm_sub_le {s s' n x x' : ℍ[ℝ]} {g g' k k' A C K E : ℝ} (hn : ‖n‖ = 1)
    (h : ‖‖s‖ ^ 2 • x - (g • s + k • (s * n))‖ ≤ C * ‖s‖ ^ 3 * E)
    (h' : ‖‖s'‖ ^ 2 • x' - (g' • s' + k' • (s' * n))‖ ≤ C * ‖s'‖ ^ 3 * E)
    (hs : ‖s - s'‖ ≤ A) (hg : |g - g'| ≤ A * E) (hk : |k - k'| ≤ A * E)
    (hg' : |g'| ≤ K * ‖s'‖ * E) (hk' : |k'| ≤ K * ‖s'‖ * E) (hx : ‖x‖ ≤ K * E)
    (hx' : ‖x'‖ ≤ K * E) (hC : 0 ≤ C) (hK : 0 ≤ K) (hE : 0 ≤ E) :
    ‖s‖ * ‖x - x'‖ ≤ (9 * C * ‖s‖ ^ 2 + (7 * K + 2) * A) * E := by
  have hA := (norm_nonneg _).trans hs
  have hs0 := norm_nonneg s
  rcases le_or_gt ‖s‖ A with h1 | h1
  · have h2 := (norm_sub_le x x').trans (add_le_add hx hx')
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) hA
    nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg ‖s‖)) hE, mul_nonneg (mul_nonneg hK hA) hE,
      mul_nonneg hA hE]
  · have h2 : ‖s'‖ ≤ 2 * ‖s‖ := by
      linarith [norm_le_norm_add_norm_sub s s']
    have h3 : ‖s‖ ^ 2 • (x - x') = ‖s‖ ^ 2 • x - (g • s + k • (s * n)) -
        (‖s'‖ ^ 2 • x' - (g' • s' + k' • (s' * n))) + (‖s'‖ ^ 2 - ‖s‖ ^ 2) • x' +
          (g - g') • s + g' • (s - s') + (k - k') • (s * n) + k' • ((s - s') * n) := by
      rw [sub_mul]
      module
    have h4 : C * ‖s'‖ ^ 3 * E ≤ C * (2 * ‖s‖) ^ 3 * E := by gcongr
    have h5 : ‖(‖s'‖ ^ 2 - ‖s‖ ^ 2) • x'‖ ≤ A * (3 * ‖s‖) * (K * E) := by
      rw [norm_smul, Real.norm_eq_abs, sq_sub_sq, mul_comm (_ + _), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ‖s'‖ + ‖s‖), abs_sub_comm]
      gcongr
      · exact (abs_norm_sub_norm_le s s').trans hs
      · linarith
    have h6 {c : ℝ} (hc : |c| ≤ A * E) {y : ℍ[ℝ]} (hy : ‖y‖ = ‖s‖) : ‖c • y‖ ≤ A * E * ‖s‖ := by
      rw [norm_smul, hy]
      exact mul_le_mul_of_nonneg_right hc hs0
    have h7 {c : ℝ} (hc : |c| ≤ K * ‖s'‖ * E) {y : ℍ[ℝ]} (hy : ‖y‖ ≤ A) :
        ‖c • y‖ ≤ K * (2 * ‖s‖) * E * A := by
      rw [norm_smul]
      exact mul_le_mul (hc.trans (by gcongr)) hy (norm_nonneg y) (by positivity)
    have h8 := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_sub_le_of_le h (h'.trans h4)) h5) (h6 hg rfl)) (h7 hg' hs))
        (h6 hk (y := s * n) (by rw [norm_mul, hn, mul_one]))) (h7 hk' (y := (s - s') * n)
          (by rwa [norm_mul, hn, mul_one]))
    rw [← h3, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖s‖)] at h8
    refine le_of_mul_le_mul_left (a := ‖s‖) ?_ (hA.trans_lt h1)
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {κ K : ℝ} {f : ℂ → ℝ}

/-- The derivative of a normal section is given by that of its squared length. -/
theorem IsNormalSection.exists_norm_smul_pathDeriv_sub_le (hσ : IsNormalSection he u v Ω σ P B)
    (hK : HasFieldBounds he u v σ P B K) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) : ∃ C : ℝ, ∀ t y, (t, y) ∈ Ω → ∀ b : ℍ[ℝ],
      ‖‖σ t y‖ ^ 2 • pathDeriv e σ t y b - (⟪pathDeriv e σ t y b, σ t y⟫ • σ t y +
        ⟪pathDeriv e σ t y (imQ (v t y) * b), σ t y⟫ • (σ t y * imQ (direction he u y)))‖ ≤
          C * ‖σ t y‖ ^ 3 * ‖b‖ := by
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  refine ⟨K + (4 * K ^ 2 + |C| * K + 5 * K + K / 2), fun t y hy b => ?_⟩
  have hσ1 := hσ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)
  set n := imQ (direction he u y)
  have hN (w b : ℍ[ℝ]) : ⟪normalVector e σ t y w, b⟫ = ⟪pathDeriv e σ t y b, w⟫ := by
    rw [normalVector, pathDeriv_eq_sum σ t y b, sum_inner, sum_inner]
    simp only [real_inner_smul_left, mul_comm]
  have h1 := inner_smul_add_inner_smul (hv1 t y) (hn1 y) (hσ.imQ_mul t y) (pathDeriv e σ t y b)
  have h2 := congrArg (fun x => ⟪x, b⟫) (mul_imQ_mul_star_pathDirac (e := e) (he := he) hn1 hv1
    hσ.imQ_mul P t y)
  simp only [inner_sub_left, inner_add_left, inner_imQ_mul, hN, real_inner_smul_left] at h2
  set D := pathDeriv e σ t y b
  set D' := pathDeriv e σ t y (imQ (v t y) * b)
  set δ := pathDirac he u P σ t y
  have h3 : ‖σ t y‖ ^ 2 • D - (⟪D, σ t y⟫ • σ t y + ⟪D', σ t y⟫ • (σ t y * n)) =
      ‖σ t y‖ ^ 2 • betaPart (v t y) (direction he u y) D +
        (⟪σ t y * n * star δ, b⟫ - ⟪sectionTerm he u v σ t y, b⟫ +
          ‖σ t y‖ ^ 2 / 2 * ⟪P t y, b⟫) • (σ t y * n) := by
    have h4 : ‖σ t y‖ ^ 2 • D = ‖σ t y‖ ^ 2 • betaPart (v t y) (direction he u y) D +
        (⟪D, σ t y⟫ • σ t y + ⟪D, σ t y * n⟫ • (σ t y * n)) := by
      rw [h1]
      module
    rw [h4, h2]
    module
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hs := norm_nonneg (σ t y)
  have hb := norm_nonneg b
  have hσn : ‖σ t y * n‖ = ‖σ t y‖ := by rw [norm_mul, norm_imQ (hn1 y), mul_one]
  have hδ : ‖δ‖ ≤ (4 * K ^ 2 + |C| * K) * ‖σ t y‖ := by
    have h4 := (hC t y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
    have h5 : ‖(1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)‖ ≤
        4 * K * ‖σ t y‖ * K := by
      rw [pathGradient_norm_sq hσ1, Quaternion.star_smul, smul_mul_assoc, smul_smul,
        one_div_mul_cancel two_ne_zero, one_smul, norm_mul, norm_star]
      exact mul_le_mul (hK.norm_normalVector_le t y _) (hK.norm_spinor_le t y) (norm_nonneg _)
        (by positivity)
    have h6 := norm_le_norm_add_norm_sub
      ((1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)) δ
    rw [norm_sub_rev] at h6
    nlinarith [mul_le_mul_of_nonneg_left (hK.norm_le t y) (mul_nonneg (abs_nonneg C) hs)]
  have h4 := hK.norm_betaPart_le t y b
  have h5 : |⟪σ t y * n * star δ, b⟫| ≤ (4 * K ^ 2 + |C| * K) * ‖σ t y‖ ^ 2 * ‖b‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ hb)
    rw [norm_mul, hσn, norm_star]
    exact (mul_le_mul_of_nonneg_left hδ hs).trans_eq (by ring)
  have h6 : |⟪sectionTerm he u v σ t y, b⟫| ≤ 5 * K * ‖σ t y‖ ^ 2 * ‖b‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hK.norm_sectionTerm_le hn1 t y) hb)
  have h7 : |⟪P t y, b⟫| ≤ K * ‖b‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK.norm_form_le t y) hb)
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hσn, Real.norm_of_nonneg (sq_nonneg ‖σ t y‖), Real.norm_eq_abs]
  have h8 : |⟪σ t y * n * star δ, b⟫ - ⟪sectionTerm he u v σ t y, b⟫ +
      ‖σ t y‖ ^ 2 / 2 * ⟪P t y, b⟫| ≤
        (4 * K ^ 2 + |C| * K + 5 * K + K / 2) * ‖σ t y‖ ^ 2 * ‖b‖ := by
    have h9 : |‖σ t y‖ ^ 2 / 2 * ⟪P t y, b⟫| ≤ ‖σ t y‖ ^ 2 / 2 * (K * ‖b‖) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h7 (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    linarith
  have h9 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖σ t y‖)
  have h10 := mul_le_mul_of_nonneg_right h8 hs
  linarith

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The vortex as a function of the section in lengths `ρ⁻¹`, and a bounded term. -/
private theorem exists_vortexSpinor_eq (hf : IsProfile κ f) (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ) (σ B : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y), 0 ≤ ρ → ∃ c : ℝ, |c| ≤ C ∧
      vortexSpinor κ f ρ σ B t y = (ρ * √(2 * κ)) •
        (Real.exp (f ‖ρ • σ t y‖) • (ρ • σ t y)) + c • B t y := by
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  refine ⟨√(κ / 2) * C ^ 2, by positivity, fun ρ σ B t y hρ => ⟨√(κ / 2) *
    ((1 - (ρ * ‖σ t y‖ * Real.exp (f (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
      Real.exp (-f (ρ * ‖σ t y‖ : ℝ))), ?_, ?_⟩⟩
  · have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (hC.one_sub_mul_exp_neg_nonneg hr)]
    exact mul_le_mul_of_nonneg_left (hC.one_sub_mul_exp_neg_le_const hr) (Real.sqrt_nonneg _)
  · rw [vortexSpinor, norm_smul, Real.norm_of_nonneg hρ]
    module

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- **Near vortices have near sections.** -/
private theorem exists_norm_sub_le (hf : IsProfile κ f) (hκ : 0 < κ) {K M R : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (ρ ε m m₁ : ℝ) (z : ℂ) (n : Fin 3 → ℝ)
      (σ B σ₁ B₁ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y), 1 ≤ ρ → ε ∈ Icc ρ⁻¹ δ →
        ‖z‖ = 1 → n ⬝ᵥ n = 1 → ‖σ t y‖ ≤ K → ‖B t y‖ ≤ K → ‖B₁ t y‖ ≤ K →
        |m - 1| ≤ M * ‖σ t y‖ ^ 2 → |m₁ - 1| ≤ M * ‖σ₁ t y‖ ^ 2 →
        ‖√m • vortexSpinor κ f ρ σ B t y -
          spinorSMul n z (√m₁ • vortexSpinor κ f ρ σ₁ B₁ t y)‖ ≤ ε * ρ →
        ρ * ‖σ t y‖ ≤ R → ‖σ₁ t y‖ ≤ δ →
          ρ * ‖σ₁ t y‖ ≤ R + 1 ∧ ‖σ t y - spinorSMul n z (σ₁ t y)‖ ≤ C * ε / ρ := by
  obtain ⟨c₀, hc₀, hvor⟩ := exists_vortexSpinor_eq (Y := Y) hf hκ
  obtain ⟨C, ε₀, hC, hε₀, hrad⟩ := exists_norm_sub_le_of_radial hf hκ ℍ[ℝ] R
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + M * K ^ 2 + M := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + 2 * (L * (c₀ * K))) / √(2 * κ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min ε₀ C⁻¹ := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hε₀ (inv_pos.2 hC)
  have hδ {x : ℝ} (hx : x ≤ min 1 (η / (2 * (M + (D + M * R ^ 2) + 1)))) :
      (M + (D + M * R ^ 2) + 1) * x ≤ η / 2 := by
    have h := hx.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine ⟨C * (D + M * R ^ 2 + M * (R + 1) ^ 2), min 1 (η / (2 * (M + (D + M * R ^ 2) + 1))),
    by positivity, by positivity,
    fun ρ ε m m₁ z n σ B σ₁ B₁ t y hρ1 hε hz hn hσK hBK hBK₁ hm hm₁ h hσ hσ₁ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hε0 : 0 < ε := (inv_pos.2 hρ0).trans_le hε.1
  have hw := norm_spinorSMul (n := n) (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn) hz
  obtain ⟨c, hc, h1⟩ := hvor ρ σ B t y hρ0.le
  obtain ⟨c₁, hc₁, h2⟩ := hvor ρ σ₁ B₁ t y hρ0.le
  set q := ρ • σ t y
  set q₁ := ρ • spinorSMul n z (σ₁ t y)
  have hq₁ : ‖ρ • σ₁ t y‖ = ‖q₁‖ := by rw [norm_smul, norm_smul, hw]
  set X := Real.exp (f ‖q‖) • q
  set X₁ := Real.exp (f ‖q₁‖) • q₁ with hX₁
  have hX (q : ℍ[ℝ]) : ‖Real.exp (f ‖q‖) • q‖ ≤ 1 := by
    obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact (sq_le_one_iff₀ (by positivity)).1 (sub_nonneg.1 (hC.one_sub_nonneg ‖q‖ (norm_nonneg q)))
  have h3 : spinorSMul n z (√m₁ • vortexSpinor κ f ρ σ₁ B₁ t y) =
      √m₁ • ((ρ * √(2 * κ)) • X₁ + c₁ • spinorSMul n z (B₁ t y)) := by
    rw [h2, hq₁]
    simp only [spinorSMul_add, spinorSMul_smul, hX₁, q₁]
  rw [h1, h3] at h
  have hm' := (abs_sqrt_sub_one_le m).trans hm
  have hm₁' := (abs_sqrt_sub_one_le m₁).trans hm₁
  have hσK2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hσK 2) hM
  have hσ₁2 : M * ‖σ₁ t y‖ ^ 2 ≤ M * ‖σ₁ t y‖ := mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (norm_nonneg _) (hσ₁.trans (min_le_left _ _)) two_ne_zero) hM
  have hmL : √m ≤ L := by
    linarith [le_abs_self (√m - 1)]
  have hmL₁ : √m₁ ≤ L := by
    have h4 := mul_le_mul_of_nonneg_left (hσ₁.trans (min_le_left _ _)) hM
    linarith [le_abs_self (√m₁ - 1), mul_nonneg hM (sq_nonneg K)]
  have hterm {a c : ℝ} {x : ℍ[ℝ]} (ha : √a ≤ L) (hc : |c| ≤ c₀) (hx : ‖x‖ ≤ K) :
      ‖(√a * c) • x‖ ≤ L * (c₀ * K) := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_assoc]
    exact mul_le_mul ha (mul_le_mul hc hx (norm_nonneg x) hc₀) (by positivity) hL0
  have h4 : ‖√m • X - √m₁ • X₁‖ ≤ D * ε := by
    have h5 : (ρ * √(2 * κ)) • (√m • X - √m₁ • X₁) =
        √m • ((ρ * √(2 * κ)) • X + c • B t y) -
          √m₁ • ((ρ * √(2 * κ)) • X₁ + c₁ • spinorSMul n z (B₁ t y)) - (√m * c) • B t y +
            (√m₁ * c₁) • spinorSMul n z (B₁ t y) := by
      module
    have h6 := norm_add_le_of_le (norm_sub_le_of_le h (hterm hmL hc hBK))
      (hterm hmL₁ hc₁ ((hw (B₁ t y)).trans_le hBK₁))
    rw [← h5, norm_smul, Real.norm_of_nonneg (by positivity)] at h6
    have h7 := mul_le_mul_of_nonneg_right hε.1 hρ0.le
    rw [inv_mul_cancel₀ hρ0.ne'] at h7
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * (L * (c₀ * K)))
    rw [hD, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hρ0
    linarith
  have h5 : ‖X - X₁‖ ≤ D * ε + M * ‖σ t y‖ ^ 2 + M * ‖σ₁ t y‖ ^ 2 := by
    have h6 : X - X₁ = √m • X - √m₁ • X₁ - (√m - 1) • X + (√m₁ - 1) • X₁ := by module
    rw [h6]
    refine norm_add_le_of_le (norm_sub_le_of_le h4 ?_) ?_
    · exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hX q) |>.trans hm')
    · exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hX q₁) |>.trans hm₁')
  have hsq {x r : ℝ} (hx : 0 ≤ x) (hxr : ρ * x ≤ r) : M * x ^ 2 ≤ M * r ^ 2 * ε := by
    have h6 : x ≤ r * ε := by
      refine (le_mul_of_one_le_left hx ?_).trans
        ((mul_right_comm ρ ε x).trans_le (mul_le_mul_of_nonneg_right hxr hε0.le))
      rw [mul_comm, ← inv_le_iff_one_le_mul₀ hρ0]
      exact hε.1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hx h6 2).trans ?_) hM
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hε0.le (hε.2.trans (min_le_left _ _)) two_ne_zero) (sq_nonneg r)
  have hσ2 := hsq (norm_nonneg _) hσ
  have h6 : ‖X - X₁‖ ≤ η := by
    have h7 := hδ hε.2
    have h8 := hδ hσ₁
    have h9 : 0 ≤ (M + 1) * ε := by positivity
    have h10 : 0 ≤ (D + M * R ^ 2 + 1) * ‖σ₁ t y‖ := by positivity
    linarith
  have h7 := hrad q q₁ (by rwa [norm_smul, Real.norm_of_nonneg hρ0.le])
    (h6.trans (hη ▸ min_le_left _ _))
  have h8 : ρ * ‖σ₁ t y‖ ≤ R + 1 := by
    have h9 : C * η ≤ 1 := (mul_le_mul_of_nonneg_left (hη ▸ min_le_right _ _) hC.le).trans_eq
      (mul_inv_cancel₀ hC.ne')
    have h10 := h7.trans ((mul_le_mul_of_nonneg_left h6 hC.le).trans h9)
    have h11 := norm_le_norm_add_norm_sub q q₁
    rw [← hq₁, norm_smul, norm_smul, Real.norm_of_nonneg hρ0.le] at h11
    linarith
  refine ⟨h8, ?_⟩
  have h9 := hsq (norm_nonneg _) h8
  have h10 : ‖X - X₁‖ ≤ (D + M * R ^ 2 + M * (R + 1) ^ 2) * ε := by
    linarith
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ0.le] at h7
  rw [le_div_iff₀ hρ0]
  linarith [h7.trans (mul_le_mul_of_nonneg_left h10 hC.le)]

variable [T2Space Y] [CompactSpace Y] {v₁ : ℝ → Y → Fin 3 → ℝ} {Ω₁ : Set (ℝ × Y)}
  {σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]} {d d₁ ς : ℝ} {foot foot₁ : ℝ × Y → ℝ × Y}
  {R R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {μ μ₁ : ℝ → Y → ℝ}

/-- Sections with near vortices and the derivatives of their squared lengths. -/
private theorem IsNormalSection.exists_abs_inner_pathDeriv_sub_le
    (h : IsNormalSection he u v Ω σ P B) (h₁ : IsNormalSection he u v₁ Ω₁ σ₁ P₁ B₁)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hμ₁ : ∃ M, ∀ p ∈ Ω₁, |μ₁ p.1 p.2 - 1| ≤ M * ‖σ₁ p.1 p.2‖ ^ 2) {χ : ℝ → Y → ℝ}
    (hχ : HasBoundedDerivs e χ) (hχΩ : ∀ t y, 0 < χ t y → (t, y) ∈ Ω ∩ Ω₁) (r : ℝ) :
    ∃ C ρ₀ δ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ 0 < δ ∧ ∀ (ρ ε T : ℝ) (w : Y → ℂ), ρ₀ ≤ ρ → ε ∈ Icc ρ⁻¹ δ →
      (∀ y, ‖w y‖ = 1) →
      (∀ t y, T ≤ ς * t → 0 < χ t y → ‖√(μ t y) • vortexSpinor κ f ρ σ B t y -
        spinorSMul (direction he u y) (w y) (√(μ₁ t y) • vortexSpinor κ f ρ σ₁ B₁ t y)‖ ≤ ε * ρ) →
      ∀ t y, T + |ς| ≤ ς * t → 1 ≤ χ t y → ρ * ‖σ t y‖ ≤ r → ‖σ₁ t y‖ ≤ δ →
        ‖σ t y - spinorSMul (direction he u y) (w y) (σ₁ t y)‖ ≤ C * ε / ρ ∧
        ∀ b : ℍ[ℝ], |⟪pathDeriv e σ t y b, σ t y⟫ - ⟪pathDeriv e σ₁ t y b, σ₁ t y⟫| ≤
          C * ε / ρ * ‖b‖ := by
  obtain ⟨M, hM⟩ := hμ
  obtain ⟨M₁, hM₁⟩ := hμ₁
  obtain ⟨K, hK⟩ := h.exists_norm_le []
  obtain ⟨K₁, hK₁⟩ := h₁.exists_norm_le []
  have hσ : HasBoundedDerivs e σ :=
    ⟨h.contMDiff, fun l => (h.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  have hσ₁ : HasBoundedDerivs e σ₁ :=
    ⟨h₁.contMDiff, fun l => (h₁.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  have hF {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) :
      HasBoundedDerivs e fun t y => ‖σ t y‖ ^ 2 := hσ.comp he (contDiff_norm_sq ℝ)
  obtain ⟨A, hA0, hA⟩ := (((hF hσ).prodMk he (hF hσ₁)).comp he (contDiff_fst.sub contDiff_snd)
    ).exists_norm_pathDeriv_le he ((hσ.prodMk he hσ₁).prodMk he hχ)
  obtain ⟨C, δ, hC0, hδ, hC⟩ := exists_norm_sub_le (Y := Y) hf hκ (K := |K| + |K₁|)
    (M := |M| + |M₁|) (R := |r| + 1) (by positivity) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * (A + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hAc : A * c ≤ 1 / 2 ∧ c ≤ 1 / 2 := by
    rw [hc, mul_one_div, div_le_div_iff₀ (by positivity) two_pos,
      div_le_div_iff₀ (by positivity) two_pos]
    constructor <;> linarith
  refine ⟨max C (A * (C * (2 * |r| + 3) / c + c ^ 2)), max 1 (1 / δ), δ / 2, le_max_of_le_left hC0,
    by positivity, half_pos hδ, fun ρ ε T w hρ hε hw hv t y ht hχ1 hσr hσ₁δ => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρδ : 1 / δ ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hε0 : 0 < ε := (inv_pos.2 hρ0).trans_le hε.1
  have h1 (q : ℝ × Y) (hqt : |q.1 - t| ≤ c / ρ) (hq : ‖((σ q.1 q.2, σ₁ q.1 q.2), χ q.1 q.2) -
      ((σ t y, σ₁ t y), χ t y)‖ ≤ A * (c / ρ)) : ρ * ‖σ₁ q.1 q.2‖ ≤ |r| + 1 + 1 ∧
        ρ * ‖σ q.1 q.2‖ ≤ |r| + 1 ∧ ‖σ q.1 q.2 -
          spinorSMul (direction he u q.2) (w q.2) (σ₁ q.1 q.2)‖ ≤ C * ε / ρ := by
    have h2 : A * (c / ρ) ≤ 1 / 2 / ρ := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hAc.1 hρ0.le
    have h3 : 1 / 2 / ρ ≤ 1 / 2 := div_le_self (by norm_num) hρ1
    have h4 : 1 / 2 / ρ ≤ δ / 2 := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right ((one_div_le hδ hρ0).1 hρδ) two_pos.le
    have h5 : ‖σ q.1 q.2 - σ t y‖ ≤ 1 / 2 / ρ :=
      ((norm_fst_le _).trans (norm_fst_le _)).trans (hq.trans h2)
    have h6 : ‖σ₁ q.1 q.2 - σ₁ t y‖ ≤ 1 / 2 / ρ :=
      ((norm_snd_le _).trans (norm_fst_le _)).trans (hq.trans h2)
    have h7 : |χ q.1 q.2 - χ t y| ≤ 1 / 2 / ρ := (norm_snd_le _).trans (hq.trans h2)
    have h8 : 0 < χ q.1 q.2 := by linarith [neg_abs_le (χ q.1 q.2 - χ t y)]
    have h9 : T ≤ ς * q.1 := by
      have h10 : |ς * (q.1 - t)| ≤ |ς| := by
        rw [abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg ς) (hqt.trans ((div_le_self hc0.le hρ1).trans ?_))
        linarith [hAc.2]
      linarith [neg_abs_le (ς * (q.1 - t))]
    have h10 := hχΩ _ _ h8
    have h11 : ρ * ‖σ q.1 q.2‖ ≤ |r| + 1 := by
      have h12 := norm_le_norm_add_norm_sub (σ t y) (σ q.1 q.2)
      rw [norm_sub_rev] at h12
      have h13 := mul_le_mul_of_nonneg_left (h12.trans (add_le_add_right h5 _)) hρ0.le
      rw [mul_add, mul_div_cancel₀ _ hρ0.ne'] at h13
      linarith [le_abs_self r]
    have h12 : ‖σ₁ q.1 q.2‖ ≤ δ := by
      have h13 := norm_le_norm_add_norm_sub (σ₁ t y) (σ₁ q.1 q.2)
      rw [norm_sub_rev] at h13
      linarith
    have hKK {x : ℝ} (hx : x ≤ K ∨ x ≤ K₁) : x ≤ |K| + |K₁| := by
      rcases hx with hx | hx <;> linarith [le_abs_self K, le_abs_self K₁, abs_nonneg K,
        abs_nonneg K₁]
    have hMM {x m : ℝ} (hm : m ≤ M * x ^ 2 ∨ m ≤ M₁ * x ^ 2) : m ≤ (|M| + |M₁|) * x ^ 2 := by
      rcases hm with hm | hm <;> refine hm.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)) <;>
        linarith [le_abs_self M, le_abs_self M₁, abs_nonneg M, abs_nonneg M₁]
    obtain ⟨h13, h14⟩ := hC ρ ε (μ q.1 q.2) (μ₁ q.1 q.2) (w q.2) (direction he u q.2) σ B σ₁ B₁ q.1
      q.2 hρ1 ⟨hε.1, hε.2.trans (half_le_self hδ.le)⟩ (hw _) (hn1 _) (hKK (.inl (hK _ _).1))
      (hKK (.inl (hK _ _).2.2)) (hKK (.inr (hK₁ _ _).2.2)) (hMM (.inl (hM _ h10.1)))
      (hMM (.inr (hM₁ _ h10.2))) (hv _ _ h9 h8) h11 h12
    exact ⟨h13, h11, h14⟩
  have h2 := h1 (t, y) (by simp; positivity) (by
    rw [sub_self, norm_zero]
    positivity)
  refine ⟨h2.2.2.trans (by gcongr; exact le_max_left _ _), fun b => ?_⟩
  have h3 := hA (t, y) (c / ρ) (C * ε / ρ * ((2 * |r| + 3) / ρ)) (by positivity)
    (fun q hqt hq => by
      obtain ⟨h4, h5, h6⟩ := h1 q hqt hq
      have h7 := norm_spinorSMul (n := direction he u q.2)
        (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 q.2) (hw q.2) (σ₁ q.1 q.2)
      change |‖σ q.1 q.2‖ ^ 2 - ‖σ₁ q.1 q.2‖ ^ 2| ≤ _
      rw [sq_sub_sq, mul_comm, abs_mul, ← h7]
      refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans h6) ?_ (abs_nonneg _)
        ((norm_nonneg _).trans h6)
      rw [h7, abs_of_nonneg (by positivity), le_div_iff₀ hρ0]
      linarith) b
  have h4 : pathDeriv e (fun t y => ‖σ t y‖ ^ 2 - ‖σ₁ t y‖ ^ 2) t y b =
      2 * (⟪pathDeriv e σ t y b, σ t y⟫ - ⟪pathDeriv e σ₁ t y b, σ₁ t y⟫) := by
    rw [(hF hσ).pathDeriv_sub (hF hσ₁), pathDeriv_norm_sq hσ.mdifferentiableAt,
      pathDeriv_norm_sq hσ₁.mdifferentiableAt, mul_sub]
  change ‖pathDeriv e (fun t y => ‖σ t y‖ ^ 2 - ‖σ₁ t y‖ ^ 2) t y b‖ ≤ _ at h3
  rw [h4, norm_mul, Real.norm_two, Real.norm_eq_abs] at h3
  have h5 : C * ε / ρ * ((2 * |r| + 3) / ρ) / (c / ρ) + (c / ρ) ^ 2 ≤
      (C * (2 * |r| + 3) / c + c ^ 2) * ε / ρ := by
    have h6 : C * ε / ρ * ((2 * |r| + 3) / ρ) / (c / ρ) + (c / ρ) ^ 2 =
        (C * (2 * |r| + 3) / c * ε + c ^ 2 * ρ⁻¹) / ρ := by
      field_simp
    rw [h6, add_mul]
    gcongr
    exact hε.1
  have h6 : A * (C * ε / ρ * ((2 * |r| + 3) / ρ) / (c / ρ) + (c / ρ) ^ 2) * ‖b‖ ≤
      max C (A * (C * (2 * |r| + 3) / c + c ^ 2)) * ε / ρ * ‖b‖ := by
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h5 hA0).trans ?_) (norm_nonneg b)
    rw [mul_div_assoc', ← mul_assoc]
    gcongr
    exact le_max_right _ _
  linarith [abs_nonneg (⟪pathDeriv e σ t y b, σ t y⟫ - ⟪pathDeriv e σ₁ t y b, σ₁ t y⟫)]

/-- Complex multiples and the complex structure. -/
private theorem spinorSMul_mul_imQ (n : Fin 3 → ℝ) (z : ℂ) (x : ℍ[ℝ]) :
    spinorSMul n z (x * imQ n) = spinorSMul n z x * imQ n := by
  simp only [spinorSMul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    Quaternion.mul_coe_eq_smul]

/-- **Sections with near vortices have near derivatives**, up to the gauge transformation `w`. -/
theorem IsCurveSetting.exists_norm_pathDeriv_sub_le
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (h₁ : IsCurveSetting he u v₁ Ω₁ σ₁ P₁ B₁ d₁ foot₁ R₁) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hμ₁ : ∃ M, ∀ p ∈ Ω₁, |μ₁ p.1 p.2 - 1| ≤ M * ‖σ₁ p.1 p.2‖ ^ 2) {χ : ℝ → Y → ℝ}
    (hχ : HasBoundedDerivs e χ) (hχΩ : ∀ t y, 0 < χ t y → (t, y) ∈ Ω ∩ Ω₁) (r : ℝ) :
    ∃ C ρ₀ δ : ℝ, 0 < δ ∧ ∀ (ρ ε T : ℝ) (w : Y → ℂ), ρ₀ ≤ ρ → ε ∈ Icc ρ⁻¹ δ → (∀ y, ‖w y‖ = 1) →
      (∀ t y, T ≤ ς * t → 0 < χ t y → ‖√(μ t y) • vortexSpinor κ f ρ σ B t y -
        spinorSMul (direction he u y) (w y) (√(μ₁ t y) • vortexSpinor κ f ρ σ₁ B₁ t y)‖ ≤ ε * ρ) →
      ∀ t y, T + |ς| ≤ ς * t → 1 ≤ χ t y → ρ * ‖σ t y‖ ≤ r → ‖σ₁ t y‖ ≤ δ →
        ‖σ t y - spinorSMul (direction he u y) (w y) (σ₁ t y)‖ ≤ C * ε / ρ ∧
        ∀ b : ℍ[ℝ], ‖σ t y‖ * ‖pathDeriv e σ t y b -
          spinorSMul (direction he u y) (w y) (pathDeriv e σ₁ t y b)‖ ≤
            C * (‖σ t y‖ + ε) / ρ * ‖b‖ := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨K, hK⟩ := h.isNormalSection.exists_fieldBounds hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le
  obtain ⟨K₁, hK₁⟩ := h₁.isNormalSection.exists_fieldBounds hn hn1 h₁.contMDiff
    h₁.exists_norm_pathDerivs_le
  obtain ⟨D, hD⟩ := h.isNormalSection.exists_norm_smul_pathDeriv_sub_le hK hn1 h.dotProduct_self
  obtain ⟨D₁, hD₁⟩ :=
    h₁.isNormalSection.exists_norm_smul_pathDeriv_sub_le hK₁ hn1 h₁.dotProduct_self
  obtain ⟨C, ρ₀, δ, hC0, hρ₀, hδ, hC⟩ :=
    h.isNormalSection.exists_abs_inner_pathDeriv_sub_le (ς := ς) h₁.isNormalSection hn1 hf hκ hμ hμ₁
      hχ hχΩ r
  have hK0 := zero_le_one.trans hK.one_le
  have hK₁0 := zero_le_one.trans hK₁.one_le
  refine ⟨9 * (|D| + |D₁|) * |r| + (7 * (K + K₁) + 2) * ((1 + 2 * K₁) * C), ρ₀, δ, hδ,
    fun ρ ε T w hρ hε hw hv t y ht hχ1 hσ hσ₁ => ?_⟩
  have hρ0 := hρ₀.trans_le hρ
  have hε0 : 0 < ε := (inv_pos.2 hρ0).trans_le hε.1
  obtain ⟨h1, h2⟩ := hC ρ ε T w hρ hε hw hv t y ht hχ1 hσ hσ₁
  obtain ⟨hΩ, hΩ₁⟩ := hχΩ t y (one_pos.trans_le hχ1)
  have hnorm := norm_spinorSMul (n := direction he u y)
    (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 y) (hw y)
  set n := direction he u y
  set W := spinorSMul n (w y)
  have hAC : C * ε / ρ ≤ (1 + 2 * K₁) * (C * ε / ρ) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h1' := h1.trans hAC
  set A := (1 + 2 * K₁) * (C * ε / ρ) with hA
  refine ⟨h1'.trans ?_, fun b => ?_⟩
  · rw [hA, mul_div_assoc', ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have hWn (x : ℍ[ℝ]) : W (x * imQ n) = W x * imQ n := spinorSMul_mul_imQ n (w y) x
  have hg := (h2 b).trans (mul_le_mul_of_nonneg_right hAC (norm_nonneg b))
  have hb (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) : ‖imQ v * b‖ = ‖b‖ := by
    rw [norm_mul, norm_imQ hv, one_mul]
  have hg' (b : ℍ[ℝ]) : |⟪pathDeriv e σ₁ t y b, σ₁ t y⟫| ≤ K₁ * ‖b‖ * ‖σ₁ t y‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hK₁.norm_deriv_le t y b) (norm_nonneg _))
  have hvv : ‖imQ (v t y) - imQ (v₁ t y)‖ * ‖σ₁ t y‖ ≤ 2 * (C * ε / ρ) := by
    have h3 : (imQ (v t y) - imQ (v₁ t y)) * W (σ₁ t y) =
        (σ t y - W (σ₁ t y)) * imQ n - imQ (v t y) * (σ t y - W (σ₁ t y)) := by
      rw [sub_mul, sub_mul, mul_sub, h.isNormalSection.imQ_mul,
        imQ_mul_spinorSMul (h₁.isNormalSection.imQ_mul t y)]
      abel
    rw [← hnorm (σ₁ t y), ← norm_mul, h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_imQ (hn1 y), norm_imQ (h.dotProduct_self t y)]
    linarith
  have hk : |⟪pathDeriv e σ t y (imQ (v t y) * b), σ t y⟫ -
      ⟪pathDeriv e σ₁ t y (imQ (v₁ t y) * b), σ₁ t y⟫| ≤ A * ‖b‖ := by
    have h3 := h2 (imQ (v t y) * b)
    rw [hb _ (h.dotProduct_self t y)] at h3
    have h4 := hg' ((imQ (v t y) - imQ (v₁ t y)) * b)
    rw [norm_mul, sub_mul, (isLinearMap_pathDeriv σ₁ t y).map_sub, inner_sub_left] at h4
    have h5 := mul_le_mul_of_nonneg_left hvv (mul_nonneg hK₁0 (norm_nonneg b))
    refine (abs_sub_le _ _ _).trans ((add_le_add h3 h4).trans ?_)
    rw [hA]
    linarith
  have hx : ‖pathDeriv e σ t y b‖ ≤ (K + K₁) * ‖b‖ := (hK.norm_deriv_le t y b).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b))
  have hx' : ‖W (pathDeriv e σ₁ t y b)‖ ≤ (K + K₁) * ‖b‖ := by
    rw [hnorm]
    exact (hK₁.norm_deriv_le t y b).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b))
  have hd := (hD t y hΩ b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show D ≤ |D| + |D₁| by linarith [le_abs_self D, abs_nonneg D₁])
      (pow_nonneg (norm_nonneg (σ t y)) 3)) (norm_nonneg b))
  have hd' : ‖‖W (σ₁ t y)‖ ^ 2 • W (pathDeriv e σ₁ t y b) -
      (⟪pathDeriv e σ₁ t y b, σ₁ t y⟫ • W (σ₁ t y) +
        ⟪pathDeriv e σ₁ t y (imQ (v₁ t y) * b), σ₁ t y⟫ • (W (σ₁ t y) * imQ n))‖ ≤
          (|D| + |D₁|) * ‖W (σ₁ t y)‖ ^ 3 * ‖b‖ := by
    have h3 : ‖σ₁ t y‖ ^ 2 • W (pathDeriv e σ₁ t y b) -
        (⟪pathDeriv e σ₁ t y b, σ₁ t y⟫ • W (σ₁ t y) +
          ⟪pathDeriv e σ₁ t y (imQ (v₁ t y) * b), σ₁ t y⟫ • (W (σ₁ t y) * imQ n)) =
        W (‖σ₁ t y‖ ^ 2 • pathDeriv e σ₁ t y b - (⟪pathDeriv e σ₁ t y b, σ₁ t y⟫ • σ₁ t y +
          ⟪pathDeriv e σ₁ t y (imQ (v₁ t y) * b), σ₁ t y⟫ • (σ₁ t y * imQ n))) := by
      rw [← hWn]
      simp only [W, spinorSMul, sub_mul, add_mul, smul_mul_assoc]
    rw [hnorm, h3, hnorm]
    exact (hD₁ t y hΩ₁ b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show D₁ ≤ |D| + |D₁| by linarith [le_abs_self D₁, abs_nonneg D])
        (pow_nonneg (norm_nonneg (σ₁ t y)) 3)) (norm_nonneg b))
  have hg'' (b' : ℍ[ℝ]) (hb' : ‖b'‖ = ‖b‖) :
      |⟪pathDeriv e σ₁ t y b', σ₁ t y⟫| ≤ (K + K₁) * ‖W (σ₁ t y)‖ * ‖b‖ := by
    rw [hnorm]
    refine (hg' b').trans ?_
    rw [hb', mul_right_comm]
    gcongr
    linarith
  have h3 := norm_mul_norm_sub_le (norm_imQ (hn1 y)) hd hd' h1' hg hk (hg'' b rfl)
    (hg'' _ (hb _ (h₁.dotProduct_self t y))) hx hx' (by positivity) (by positivity) (norm_nonneg b)
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))
  have h4 : ‖σ t y‖ ^ 2 ≤ |r| * ‖σ t y‖ / ρ := by
    rw [le_div_iff₀ hρ0]
    have h5 := mul_le_mul_of_nonneg_right (hσ.trans (le_abs_self r)) (norm_nonneg (σ t y))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 9 * (|D| + |D₁|))
  have h6 : 0 ≤ 9 * (|D| + |D₁|) * |r| * ε / ρ := by positivity
  have h7 : 0 ≤ (7 * (K + K₁) + 2) * ((1 + 2 * K₁) * C) * ‖σ t y‖ / ρ := by positivity
  have h8 : (9 * (|D| + |D₁|) * |r| + (7 * (K + K₁) + 2) * ((1 + 2 * K₁) * C)) * (‖σ t y‖ + ε) / ρ =
      9 * (|D| + |D₁|) * (|r| * ‖σ t y‖ / ρ) + (7 * (K + K₁) + 2) * A +
        9 * (|D| + |D₁|) * |r| * ε / ρ +
          (7 * (K + K₁) + 2) * ((1 + 2 * K₁) * C) * ‖σ t y‖ / ρ := by
    rw [hA]
    ring
  linarith

end SeibergWitten.VortexSurface
