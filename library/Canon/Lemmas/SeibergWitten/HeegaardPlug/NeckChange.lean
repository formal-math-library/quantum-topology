/-
The change of the field of a guide along the edge, in the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckField
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The change of the angle along the edge

The edge of a disc moves less and less at both ends. So does the angle by which the lines of the
guide turn.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_jetLE_neckAngle`: the angle;
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_abs_fderiv_change_le`: the field.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The cosine and the sine. -/
theorem JetLE.cos_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E}
    {b : ℝ} (h : JetLE b F x) : JetLE (1 + b + b ^ 2) (fun y => Real.cos (F y)) x ∧
      JetLE (1 + b + b ^ 2) (fun y => Real.sin (F y)) x := by
  have hb := h.nonneg
  have h1 := Real.abs_cos_le_one (F x)
  have h2 := Real.abs_sin_le_one (F x)
  refine ⟨.comp_of_le h.1 h.3 h.4 Real.contDiff_cos.contDiffAt ?_ ?_ ?_,
    .comp_of_le h.1 h.3 h.4 Real.contDiff_sin.contDiffAt ?_ ?_ ?_⟩
  · nlinarith
  · rw [Real.deriv_cos, abs_neg]
    nlinarith
  · rw [Real.deriv_cos', deriv.fun_neg, Real.deriv_sin, abs_neg, abs_neg]
    nlinarith [mul_nonneg hb hb]
  · nlinarith
  · rw [Real.deriv_sin]
    nlinarith
  · rw [Real.deriv_sin, Real.deriv_cos, abs_neg]
    nlinarith [mul_nonneg hb hb]

/-- The change of the cosine of an angle in both directions. -/
theorem abs_fderiv_cos_comp_le {β : ℝ × ℝ → ℝ} {s t μ D b b' : ℝ} (hμ : 0 < μ)
    (hβ : JetLE b β (s, (D - t) / μ))
    (hβ' : JetLE b' (fun y => fderiv ℝ β y (1, 0)) (s, (D - t) / μ)) :
    |fderiv ℝ (fun x => fderiv ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) x (0, 1))
      (s, t) (1, 0)| ≤ 2 * b * b' / μ := by
  set q : ℝ × ℝ := (s, (D - t) / μ)
  have hτ : HasFDerivAt (fun y : ℝ × ℝ => (y.1, (D - y.2) / μ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (μ⁻¹ • -ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) := by
    simpa only [div_eq_mul_inv] using
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_sub D).mul_const μ⁻¹)
  have h1 : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ β y :=
    ((hβ.1.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt one_ne_zero
  have h2 : (fun x => fderiv ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) x (0, 1)) =ᶠ[
      𝓝 (s, t)] (fun y => Real.sin (β y) * fderiv ℝ β y (0, 1) * μ⁻¹) ∘
        fun y => (y.1, (D - y.2) / μ) := by
    filter_upwards [hτ.continuousAt.eventually h1] with x hx using (fderiv_cos_comp hx).2
  have h3 := ((hβ.1.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt
  have h4 (u v : ℝ × ℝ) : fderiv ℝ (fun y => fderiv ℝ β y u) q v = fderiv ℝ (fderiv ℝ β) q v u := by
    rw [(h3.clm_apply (hasFDerivAt_const u q)).fderiv]
    simp
  have h5 := (h1.self_of_nhds.hasFDerivAt.sin.fun_mul
    (h3.clm_apply (hasFDerivAt_const (0, 1) q))).mul_const μ⁻¹
  have h6 := ((contDiffAt_infty.1 hβ.1 2).isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have h7 : fderiv ℝ (fun x => fderiv ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) x
      (0, 1)) (s, t) (1, 0) = (Real.sin (β q) * fderiv ℝ (fderiv ℝ β) q (1, 0) (0, 1) +
        fderiv ℝ β q (0, 1) * (Real.cos (β q) * fderiv ℝ β q (1, 0))) / μ := by
    rw [h2.fderiv_eq, (h5.comp (s, t) hτ).fderiv]
    simp [div_eq_inv_mul, mul_add]
  have h8 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp
  have e1 : |fderiv ℝ β q (1, 0)| ≤ b' := hβ'.abs_le
  have e2 := hβ'.abs_fderiv_le h8
  have e3 := hβ.abs_fderiv_le h8
  rw [h4, ← h6, mul_one] at e2
  rw [mul_one] at e3
  have e4 := Real.abs_cos_le_one (β q)
  have e5 := (Real.abs_sin_le_abs (x := β q)).trans hβ.abs_le
  have hb := hβ.nonneg
  rw [h7, abs_div, abs_of_pos hμ]
  gcongr
  calc _ ≤ b * b' + b * (1 * b') := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
    _ = 2 * b * b' := by ring

variable {μ d c B e p₁ p₂ p₃ : ℝ} {S θ : ℝ → ℝ} {y : ℝ × ℝ}

/-- The change of the angle along the edge. -/
theorem fderiv_neckAngle (hS : ContDiff ℝ ∞ S) (hS0 : S y.2 ≠ 0) (hθ : ContDiff ℝ ∞ θ)
    (hN : neckRun S μ d θ y ≠ 0) :
    fderiv ℝ (neckAngle S μ d θ) y (1, 0) =
      (Real.cos (neckAngle S μ d θ y) * Real.cos (neckAngle S μ d θ y) *
        (S y.2 * deriv (neckFade d) y.2 * deriv θ y.1 +
          μ ^ 2 * deriv (deriv (deriv θ)) y.1 * neckArea S d y.2 * (S y.2)⁻¹) -
      Real.sin (neckAngle S μ d θ y) * Real.cos (neckAngle S μ d θ y) *
        (μ ^ 2 * (2 * (neckFade d y.2 * S y.2 * (neckFade d y.2 * S y.2) *
          (deriv θ y.1 * deriv (deriv θ) y.1)) -
            (deriv θ y.1 * deriv (deriv θ) y.1 + θ y.1 * deriv (deriv (deriv θ)) y.1) *
              (deriv (neckFade d) y.2 * neckArea S d y.2)))) * (neckRun S μ d θ y)⁻¹ := by
  obtain ⟨s, r⟩ := y
  have h1 := contDiff_infty_iff_deriv.1 hθ
  have h2 := contDiff_infty_iff_deriv.1 h1.2
  have h3 := contDiff_infty_iff_deriv.1 h2.2
  have g0 := (h1.1 s).hasDerivAt
  have g1 := (h2.1 s).hasDerivAt
  have g2 := (h3.1 s).hasDerivAt
  have e1 := (((contDiffAt_neckAngle hS hS0 hθ hN).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s r)))
  have e2 : HasDerivAt (fun x => neckRun S μ d θ (x, r)) (μ ^ 2 * (2 * (neckFade d r * S r *
      (neckFade d r * S r) * (deriv θ s * deriv (deriv θ) s)) -
        (deriv θ s * deriv (deriv θ) s + θ s * deriv (deriv (deriv θ)) s) *
          (deriv (neckFade d) r * neckArea S d r))) s := by
    refine (((((g1.const_mul (neckFade d r * S r)).fun_pow 2).fun_sub ((g0.fun_mul g2).mul_const
      (deriv (neckFade d) r * neckArea S d r))).const_mul (μ ^ 2)).const_add 1).congr_deriv ?_
    rw [pow_one]
    push_cast
    ring
  have e3 (a a' n n' : ℝ) : 1 / (1 + (a * n⁻¹) ^ 2) * (a' * n⁻¹ + a * (-n' / n ^ 2)) =
      (Real.cos (Real.arctan (a * n⁻¹)) * Real.cos (Real.arctan (a * n⁻¹)) * a' -
        Real.sin (Real.arctan (a * n⁻¹)) * Real.cos (Real.arctan (a * n⁻¹)) * n') * n⁻¹ := by
    have h4 : Real.sin (Real.arctan (a * n⁻¹)) = a * n⁻¹ * Real.cos (Real.arctan (a * n⁻¹)) := by
      rw [Real.sin_arctan, Real.cos_arctan]
      ring
    rw [h4, ← Real.cos_sq_arctan]
    ring
  exact (e1.unique (((g0.const_mul (S r * deriv (neckFade d) r)).fun_add
    (((g2.const_mul (μ ^ 2)).mul_const (neckArea S d r)).mul_const (S r)⁻¹)).fun_mul
      (e2.fun_inv hN)).arctan).trans (e3 _ _ _ _)

/-- The change of the angle is small where the edge moves slowly. -/
theorem jetLE_fderiv_neckAngle {a b n ε : ℝ} (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, S r ≠ 0)
    (hθ : ContDiff ℝ ∞ θ) (h0 : JetLE a (fun y : ℝ × ℝ => θ y.1) y)
    (h1 : JetLE ε (fun y : ℝ × ℝ => deriv θ y.1) y)
    (h2 : JetLE ε (fun y : ℝ × ℝ => deriv (deriv θ) y.1) y)
    (h3 : JetLE ε (fun y : ℝ × ℝ => deriv (deriv (deriv θ)) y.1) y)
    (hc : JetLE B (fun y : ℝ × ℝ => neckFade d y.2) y)
    (hc1 : JetLE e (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y)
    (hp : JetLE p₁ (fun y : ℝ × ℝ => S y.2) y) (hi : JetLE p₂ (fun y : ℝ × ℝ => (S y.2)⁻¹) y)
    (hΓ : JetLE p₃ (fun y : ℝ × ℝ => neckArea S d y.2) y) (hβ : JetLE b (neckAngle S μ d θ) y)
    (hn : JetLE n (neckRun S μ d θ) y) (hN : 1 / 2 ≤ neckRun S μ d θ y) :
    JetLE (64 * (1 + b + b ^ 2) ^ 2 * (2 + 4 * n + 16 * n ^ 2) * ε * (16 * (p₁ * e) +
      64 * (μ ^ 2 * p₃ * p₂) + 4 * (8192 * (B ^ 2 * (μ * p₁) ^ 2) * ε +
        64 * (ε + a) * (μ ^ 2 * e * p₃)))) (fun y => fderiv ℝ (neckAngle S μ d θ) y (1, 0)) y := by
  obtain ⟨g1, g2⟩ := hβ.cos_sin
  have e1 := (hc.mul hp).mul (hc.mul hp)
  have e2 := (JetLE.const (μ ^ 2)).mul (((JetLE.const (2 : ℝ)).mul (e1.mul (h1.mul h2))).add
    (((h1.mul h2).add (h0.mul h3)).mul (hc1.mul hΓ)).neg)
  have e3 := (((g1.mul g1).mul (((hp.mul hc1).mul h1).add
    ((((JetLE.const (μ ^ 2)).mul h3).mul hΓ).mul hi))).add ((g2.mul g1).mul e2).neg).mul (hn.inv hN)
  have e4 : ∀ᶠ x in 𝓝 y, neckRun S μ d θ x ≠ 0 :=
    hn.1.continuousAt.eventually_ne (by linarith)
  refine (e3.congr (e4.mono fun x hx => ?_)).mono (le_of_eq ?_)
  · rw [fderiv_neckAngle hS (hS0 _) hθ hx]
    simp only [sub_eq_add_neg]
  · rw [abs_of_nonneg (sq_nonneg μ), abs_two]
    ring

/-- The change of the angle, if all factors are bounded. -/
private theorem exists_jetLE_of_le (P : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {μ d B e p₁ p₂ p₃ b ε : ℝ}
    {S θ : ℝ → ℝ} {y : ℝ × ℝ}, ContDiff ℝ ∞ S → (∀ r, S r ≠ 0) → ContDiff ℝ ∞ θ →
    JetLE P (fun y : ℝ × ℝ => θ y.1) y → JetLE P (fun y : ℝ × ℝ => deriv θ y.1) y →
    JetLE P (fun y : ℝ × ℝ => deriv (deriv θ) y.1) y →
    (∀ k ≤ 4, |iteratedDeriv k (deriv θ) y.1| ≤ ε) →
    JetLE B (fun y : ℝ × ℝ => neckFade d y.2) y →
    JetLE e (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y →
    JetLE p₁ (fun y : ℝ × ℝ => S y.2) y → JetLE p₂ (fun y : ℝ × ℝ => (S y.2)⁻¹) y →
    JetLE p₃ (fun y : ℝ × ℝ => neckArea S d y.2) y → JetLE b (neckAngle S μ d θ) y →
    1 / 2 ≤ neckRun S μ d θ y → 0 < μ → ε ≤ P → B ≤ P → b ≤ P → μ * p₁ ≤ P → p₁ * e ≤ P →
    μ ^ 2 * p₃ * p₂ ≤ P → μ ^ 2 * e * p₃ ≤ P →
      JetLE (K * ε) (fun y => fderiv ℝ (neckAngle S μ d θ) y (1, 0)) y := by
  by_cases hP : P < 0
  · exact ⟨0, le_rfl, fun _ _ _ h => absurd h.nonneg hP.not_ge⟩
  replace hP := not_lt.1 hP
  obtain ⟨n, hn⟩ : ∃ n, n = 1 + 4 * (4 * (16 * (P * P * P)) ^ 2 + 64 * (P ^ 2 * P)) := ⟨_, rfl⟩
  refine ⟨64 * (1 + P + P ^ 2) ^ 2 * (2 + 4 * n + 16 * n ^ 2) * (16 * P + 64 * P +
    4 * (8192 * (P ^ 2 * P ^ 2) * P + 64 * (P + P) * P)), by
      have : 0 ≤ n := by rw [hn]; positivity
      positivity, ?_⟩
  intro μ d B e p₁ p₂ p₃ b ε S θ y hS hS0 hθ g0 g1 g2 hε hc hc1 hp hi hΓ hβ hN hμ r1 r2 r3 r4 r5 r6
    r7
  have d1 := (contDiff_infty_iff_deriv.1 hθ).2
  have d2 := (contDiff_infty_iff_deriv.1 d1).2
  have d3 := (contDiff_infty_iff_deriv.1 d2).2
  have k0 := hε 0 (by norm_num)
  have k1 := hε 1 (by norm_num)
  have k2 := hε 2 (by norm_num)
  have k3 := hε 3 (by norm_num)
  have k4 := hε 4 (by norm_num)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at k0 k1 k2 k3 k4
  have hb0 := hβ.nonneg
  have hp0 := hp.nonneg
  have hB0 := hc.nonneg
  have he0 := hc1.nonneg
  have hi0 := hi.nonneg
  have hΓ0 := hΓ.nonneg
  have hε0 := (abs_nonneg _).trans k0
  have h1 : JetLE n (neckRun S μ d θ) y := by
    refine (((JetLE.const 1).add (jetLE_neckRun (μ := μ) g0 g1 g2 hc hc1 hp hΓ)).congr
      (.of_forall fun x => ?_)).mono ?_
    · ring
    · rw [abs_one, hn]
      calc _ = 1 + 4 * (4 * (16 * (B * (μ * p₁) * P)) ^ 2 + 64 * (P ^ 2 * (μ ^ 2 * e * p₃))) := by
            ring
        _ ≤ _ := by gcongr
  have hn0 := h1.nonneg
  refine (jetLE_fderiv_neckAngle hS hS0 hθ g0 (.comp_fst d1.contDiffAt k0 k1 k2)
    (.comp_fst d2.contDiffAt k1 k2 k3) (.comp_fst d3.contDiffAt k2 k3 k4) hc hc1 hp hi hΓ hβ h1
      hN).mono ?_
  calc _ ≤ 64 * (1 + P + P ^ 2) ^ 2 * (2 + 4 * n + 16 * n ^ 2) * ε * (16 * P + 64 * P +
        4 * (8192 * (P ^ 2 * P ^ 2) * P + 64 * (P + P) * P)) := by gcongr
    _ = _ := by ring

variable {w : ℝ}

/-- The change of the angle before the neck, multiplied by the stretching. -/
private theorem stretch_mul_abs_fderiv_neckAngle_le {a ε : ℝ} (hS : ContDiff ℝ ∞ S)
    (hS0 : 0 < S y.2) (hθ : ContDiff ℝ ∞ θ) (hc : |neckFade d y.2| ≤ B)
    (hc1 : deriv (neckFade d) y.2 = 0) (hΓ : |neckArea S d y.2| ≤ B * S y.2 ^ 2)
    (hβ : |neckAngle S μ d θ y| ≤ a) (hN : 1 / 2 ≤ neckRun S μ d θ y)
    (hθε : ∀ k ≤ 4, |iteratedDeriv k (deriv θ) y.1| ≤ ε) :
    S y.2 * |fderiv ℝ (neckAngle S μ d θ) y (1, 0)| ≤
      2 * (B * (μ * S y.2) ^ 2 + 2 * a * B ^ 2 * ε * (μ ^ 2 * S y.2 ^ 3)) * ε := by
  have k0 := hθε 0 (by norm_num)
  have k1 := hθε 1 (by norm_num)
  have k2 := hθε 2 (by norm_num)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at k0 k1 k2
  have hε := (abs_nonneg _).trans k0
  have hB := (abs_nonneg _).trans hc
  have ha := (abs_nonneg _).trans hβ
  have h1 := Real.abs_cos_le_one (neckAngle S μ d θ y)
  have h2 := Real.abs_sin_le_abs.trans hβ
  have hN0 : 0 < neckRun S μ d θ y := one_half_pos.trans_le hN
  have h3 : (neckRun S μ d θ y)⁻¹ ≤ 2 := by
    simpa using inv_anti₀ one_half_pos hN
  rw [fderiv_neckAngle hS hS0.ne' hθ hN0.ne', hc1]
  simp only [mul_zero, zero_mul, sub_zero, zero_add]
  generalize neckAngle S μ d θ y = x at *
  rw [abs_mul, abs_of_pos (inv_pos.2 hN0)]
  have e1 : |Real.cos x * Real.cos x * (μ ^ 2 * deriv (deriv (deriv θ)) y.1 * neckArea S d y.2 *
      (S y.2)⁻¹)| ≤ 1 * 1 * (μ ^ 2 * ε * (B * S y.2 ^ 2) * (S y.2)⁻¹) := by
    simp only [abs_mul, abs_pow, sq_abs, abs_of_pos (inv_pos.2 hS0)]
    gcongr
  have e2 : |Real.sin x * Real.cos x * (μ ^ 2 * (2 * (neckFade d y.2 * S y.2 *
      (neckFade d y.2 * S y.2) * (deriv θ y.1 * deriv (deriv θ) y.1))))| ≤
        a * 1 * (μ ^ 2 * (2 * (B * S y.2 * (B * S y.2) * (ε * ε)))) := by
    simp only [abs_mul, abs_pow, sq_abs, abs_of_pos hS0, abs_two]
    gcongr
  calc _ ≤ S y.2 * ((1 * 1 * (μ ^ 2 * ε * (B * S y.2 ^ 2) * (S y.2)⁻¹) +
        a * 1 * (μ ^ 2 * (2 * (B * S y.2 * (B * S y.2) * (ε * ε))))) * 2) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add e1 e2)
    _ = _ := by
        field_simp

/-- The angle and its change along the edge, in the neck and before it. -/
theorem exists_jetLE_fderiv_neckAngle (hc0 : 0 ≤ c) (hd : 3 ≤ d) (H : Handle w d) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ θ, ContDiff ℝ ∞ θ →
      (∀ k ≤ 4, ∀ s, |iteratedDeriv k θ s| ≤ c) → ∀ y : ℝ × ℝ, 0 ≤ y.2 →
      μ * H.stretch y.2 ≤ M → ∀ ε ≤ c, (∀ k ≤ 4, |iteratedDeriv k (deriv θ) y.1| ≤ ε) →
      0 < neckRun H.stretch μ d θ y ∧ JetLE (K * ε)
        (fun y => fderiv ℝ (neckAngle H.stretch μ d θ) y (1, 0)) y ∧
      JetLE (if d ≤ y.2 then K * μ else K) (neckAngle H.stretch μ d θ) y ∧
      H.stretch y.2 * |fderiv ℝ (neckAngle H.stretch μ d θ) y (1, 0)| ≤ K * ε := by
  obtain ⟨A, hA, hA1⟩ := exists_jetLE_neckAngle (w := w) hc0
  obtain ⟨B, hB1, -, hB⟩ := exists_jetLE_neckFade
  obtain ⟨K, hK1, hK⟩ := H.exists_jetLE_stretch hd
  obtain ⟨K₁, hK₁⟩ := hA1 d hd H M
  have hB0 : 0 ≤ B := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hd2 : 1 ≤ d - 2 := by linarith
  obtain ⟨Q, hQ, hQ1⟩ := exists_jetLE_of_le
    (c + B + A + |K₁| * |M| + 1 + K * |M| + K + K ^ 2 * |M| + B * K)
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' =
    2 * ((B + K) * M ^ 2 + 2 * (|K₁| * |M|) * (B + K) ^ 2 * c * |M| ^ 3) := ⟨_, rfl⟩
  have hQ'0 : 0 ≤ Q' := by
    rw [hQ']
    positivity
  refine ⟨A + |K₁| * |M| + Q + Q', by positivity, ?_⟩
  filter_upwards [hK₁, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos]
    with μ hA1 hμ hμ1 θ hθ hθc y hy hyM ε hε hθε
  replace hμ : 0 < μ := hμ
  obtain ⟨h1, h2, h3⟩ := hA1 θ hθ hθc y hy hyM
  obtain ⟨g0, g1, g2⟩ := jetLE_edge hθ hθc y
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hθε 0 (by norm_num))
  have hS := H.stretch_pos y.2
  have r1 : 0 ≤ K * |M| := by positivity
  have r2 : 0 ≤ |K₁| * |M| := by positivity
  have r3 : 0 ≤ K ^ 2 * |M| := by positivity
  have r4 : 0 ≤ B * K := by positivity
  obtain ⟨-, e1, e2, e3⟩ := hK y hy
  have key {p₁ p₂ p₃ e b : ℝ} := hQ1 (μ := μ) (d := d) (B := B) (e := e) (p₁ := p₁) (p₂ := p₂)
    (p₃ := p₃) (b := b) H.contDiff_stretch (fun r => (H.stretch_pos r).ne') hθ
    (g0.mono (by linarith)) (g1.mono (by linarith)) (g2.mono (by linarith)) hθε (hB d hd y).1
  have hQε : Q * ε ≤ (A + |K₁| * |M| + Q + Q') * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε0
  have hμ2 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ.le hμ1.2
  refine ⟨by linarith, ?_⟩
  rcases lt_or_ge y.2 d with h | h
  · have h4 : (fun y : ℝ × ℝ => H.stretch y.2) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds h)] with x hx
      exact H.stretch_eq_one x.2 hx.le
    have h5 : JetLE 1 (fun y : ℝ × ℝ => H.stretch y.2) y :=
      ((JetLE.const (1 : ℝ)).congr h4).mono abs_one.le
    have h6 : JetLE 1 (fun y : ℝ × ℝ => (H.stretch y.2)⁻¹) y :=
      ((JetLE.const (1 : ℝ)).congr (h4.mono fun x hx => inv_eq_one.2 hx)).mono abs_one.le
    have h7 : JetLE K (fun y : ℝ × ℝ => neckArea H.stretch d y.2) y :=
      e3.mono (by rw [h4.eq_of_nhds, one_pow, mul_one])
    have h8 : JetLE B (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y :=
      (hB d hd y).2.mono (div_le_self hB0 hd2)
    have h9 : JetLE A (neckAngle H.stretch μ d θ) y := (h2 h).mono (div_le_self hA hd2)
    have h10 := (key h8 h5 h6 h7 h9 h1 hμ (by linarith) (by linarith) (by linarith)
      (by linarith [hμ1.2]) (by linarith)
        (by linarith [mul_le_of_le_one_left hK0 hμ2])
          (by linarith [mul_le_of_le_one_left r4 hμ2])).mono hQε
    rw [if_neg h.not_ge, h4.eq_of_nhds, one_mul]
    exact ⟨h10, h9.mono (by linarith), h10.abs_le⟩
  · have h4 : (fun y : ℝ × ℝ => deriv (neckFade d) y.2) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually
        (Ioi_mem_nhds (show d - 1 < y.2 by linarith))] with x hx
      have h5 : neckFade d =ᶠ[𝓝 x.2] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with r hr
        exact neckFade_eq_one (by linarith) hr.le
      rw [h5.deriv_eq, deriv_const]
    have h5 : JetLE 0 (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y :=
      ((JetLE.const (0 : ℝ)).congr h4).mono abs_zero.le
    have h6 : μ * H.stretch y.2 ≤ |M| := hyM.trans (le_abs_self M)
    have h7 : K₁ * (μ ^ 2 * H.stretch y.2) ≤ |K₁| * |M| * μ := by
      calc _ ≤ |K₁| * (μ * H.stretch y.2) * μ := by
            rw [mul_assoc, mul_right_comm μ, ← sq]
            exact mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
        _ ≤ _ := by gcongr
    have h8 := (h3 h).mono h7
    have h9 := mul_le_of_le_one_right r2 hμ1.2
    rw [if_pos h]
    refine ⟨(key h5 e1 e2 e3 h8 h1 hμ (by linarith) (by linarith) (by linarith) ?_ (by linarith)
      ?_ (by linarith)).mono hQε, h8.mono (mul_le_mul_of_nonneg_right (by linarith) hμ.le), ?_⟩
    · have h10 : μ * (K * H.stretch y.2) ≤ K * |M| := by
        rw [mul_left_comm]
        gcongr
      linarith
    · have h10 : μ ^ 2 * (K * H.stretch y.2 ^ 2) * (K / H.stretch y.2) ≤ K ^ 2 * |M| := by
        calc _ = K ^ 2 * (μ * H.stretch y.2) * μ := by field_simp
          _ ≤ K ^ 2 * |M| * 1 := by
            gcongr
            exact hμ1.2
          _ = _ := mul_one _
      linarith
    · refine (stretch_mul_abs_fderiv_neckAngle_le (B := B + K) H.contDiff_stretch hS hθ
        ((hB d hd y).1.abs_le.trans (by linarith)) h4.eq_of_nhds
        (e3.abs_le.trans (by gcongr; linarith)) h8.abs_le h1 hθε).trans
          (mul_le_mul_of_nonneg_right ?_ hε0)
      refine (?_ : _ ≤ Q').trans (by linarith [r2])
      rw [hQ']
      have h10 : (μ * H.stretch y.2) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hyM 2
      have h11 : |K₁| * |M| * μ * (μ ^ 2 * H.stretch y.2 ^ 3) ≤ |K₁| * |M| * |M| ^ 3 := by
        calc _ = |K₁| * |M| * (μ * H.stretch y.2) ^ 3 := by ring
          _ ≤ _ := by gcongr
      have h12 : 0 ≤ (B + K) ^ 2 := by positivity
      calc _ = 2 * ((B + K) * (μ * H.stretch y.2) ^ 2 +
            2 * (|K₁| * |M| * μ * (μ ^ 2 * H.stretch y.2 ^ 3)) * (B + K) ^ 2 * ε) := by ring
        _ ≤ 2 * ((B + K) * M ^ 2 + 2 * (|K₁| * |M| * |M| ^ 3) * (B + K) ^ 2 * c) := by gcongr
        _ = _ := by ring

variable {δ σ κ ℓ : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {P : ℂ → X}
  {ν : ℂ × ℝ → ℂ}

/-- **The angle of a guide** and its change along the edge, behind the front. -/
theorem IsSqueeze.exists_jetLE_neckAngle (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (hκ : 0 < κ)
    (hℓ : 0 < ℓ) (C : ℕ → ℝ) (hd : 3 ≤ d) (H : Handle w d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν → ∀ s,
      let θ (s : ℝ) : ℝ := (f (s, 0)).re
      let β := neckAngle H.stretch μ d θ
      let ε := K * Real.exp (-κ * |s|)
      (∀ k ≤ 4, |iteratedDeriv k (deriv θ) s| ≤ ε) ∧ ∀ t ∈ Ioo μ D, let y := (s, (D - t) / μ)
        μ * H.stretch y.2 ≤ K ∧ 0 < neckRun H.stretch μ d θ y ∧
        JetLE ε (fun y => fderiv ℝ β y (1, 0)) y ∧ JetLE (if t ≤ D - μ * d then K * μ else K) β y ∧
        H.stretch y.2 * |fderiv ℝ β y (1, 0)| ≤ ε := by
  obtain ⟨k, hk, -, hk'⟩ := hν.exists_neckHeight_eq hδ H
  set c := ∑ k ∈ Finset.range 6, |C k|
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨K, hK0, hK⟩ := exists_jetLE_fderiv_neckAngle hc hd H (k + 2)
  have hKc : 0 ≤ K * c := mul_nonneg hK0 hc
  refine ⟨K * c + K + c + (k + 2), by linarith, ?_⟩
  filter_upwards [hK, self_mem_nhdsWithin, hk' 0 1 one_pos] with μ hK hμ hμk D f hf hD s
  replace hμ : 0 < μ := hμ
  have hθ := hf.contDiff_re hℓ
  intro θ β ε
  have hCc (k : ℕ) (hk : k < 6) : C k ≤ c := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 hk))
  have hexp (s : ℝ) : Real.exp (-κ * |s|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
  have hexp0 := Real.exp_pos (-κ * |s|)
  have h1 (k : ℕ) (hk : k ≤ 4) (s : ℝ) :
      |iteratedDeriv k (deriv θ) s| ≤ c * Real.exp (-κ * |s|) := by
    rw [← iteratedDeriv_succ', iteratedDeriv_eq_iterate]
    exact (hf.abs_deriv_le hℓ s k).trans
      (mul_le_mul_of_nonneg_right (hCc _ (by omega)) (Real.exp_pos _).le)
  have h2 (k : ℕ) (hk : k ≤ 4) (s : ℝ) : |iteratedDeriv k θ s| ≤ c := by
    rcases k with _ | k
    · rw [iteratedDeriv_zero]
      exact (abs_re_le_norm _).trans ((hf.norm_le s 0 (by simp [hℓ])).trans (hCc 0 (by norm_num)))
    · rw [iteratedDeriv_succ']
      exact (h1 k (by omega) s).trans (mul_le_of_le_one_right hc (hexp s))
  refine ⟨fun k hk => (h1 k hk s).trans (mul_le_mul_of_nonneg_right (by linarith) hexp0.le),
    fun t ht => ?_⟩
  have h4 : μ * H.stretch ((D - t) / μ) ≤ k + 2 := by
    obtain ⟨-, g1, g2⟩ := hμk D hD
    have g3 : neckHeight H.stretch μ D t ≤ k + 1 := by
      rcases le_total t (D - μ * (d + 1)) with g4 | g4
      · rw [g1 t g4]
        have g5 : Real.exp (-2 * t / μ) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hμ.le)
        nlinarith
      · exact (g2 t g4).trans (by linarith)
    rw [neckHeight, ← mul_pow] at g3
    nlinarith [sq_nonneg (μ * H.stretch ((D - t) / μ) - 1 / 2)]
  obtain ⟨h5, h6, h7, h8⟩ := hK θ hθ h2 (s, (D - t) / μ) (div_nonneg (by linarith [ht.2]) hμ.le) h4
    (c * Real.exp (-κ * |s|)) (mul_le_of_le_one_right hc (hexp s)) fun k hk => h1 k hk s
  have h9 : K * (c * Real.exp (-κ * |s|)) ≤ ε := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hexp0.le
  have h10 : d ≤ (D - t) / μ ↔ t ≤ D - μ * d := by
    rw [le_div_iff₀ hμ]
    constructor <;> intro h <;> linarith
  refine ⟨h4.trans (by linarith), h5, h6.mono h9, h7.mono ?_, h8.trans h9⟩
  simp only [h10]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (by linarith) hμ.le
  · linarith

/-- **The change of the field of a guide** along the edge, behind the front. -/
theorem IsSqueeze.exists_abs_fderiv_change_le (hν : IsSqueeze w δ P ν) (hδ : 0 < δ)
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (hd : 3 ≤ d) (H : Handle w d) :
    ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν → ∀ s, ∀ t ∈ Ioo μ D,
      |fderiv ℝ (edgeGuide w σ μ d D ν (neckHeight H.stretch μ D) f).change (s, t) (1, 0)| ≤
        (if t ≤ D - μ * d then K else K / μ) * Real.exp (-κ * |s|) := by
  obtain ⟨K, hK1, hK⟩ := hν.exists_jetLE_neckAngle hδ hκ hℓ C hd H
  refine ⟨2 * K * K, ?_⟩
  filter_upwards [hK, self_mem_nhdsWithin] with μ hK hμ D f hf hD s t ht
  replace hμ : 0 < μ := hμ
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  set β := neckAngle H.stretch μ d θ
  set E := edgeGuide w σ μ d D ν (neckHeight H.stretch μ D) f
  have h4 : (fun x => (E.vector x).2) =ᶠ[𝓝 (s, t)]
      fun y => Real.cos (β (y.1, (D - y.2) / μ)) := by
    filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with x hx
    exact congrArg Prod.snd (vector_edgeGuide w hf hℓ (by rcases hσ with rfl | rfl <;> norm_num) hμ
      hx H.contDiff_stretch (H.stretch_pos _) ((hK D f hf hD x.1).2 x.2 hx).2.1)
  have h5 : E.change =ᶠ[𝓝 (s, t)]
      fun x => fderiv ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) x (0, 1) :=
    (h4.fderiv (𝕜 := ℝ)).mono fun x hx => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hx
  obtain ⟨-, -, h6, h7, -⟩ := (hK D f hf hD s).2 t ht
  rw [h5.fderiv_eq]
  refine (abs_fderiv_cos_comp_le hμ h7 h6).trans (le_of_eq ?_)
  split_ifs
  · field_simp
  · field_simp

end SeibergWitten.HeegaardPlug
