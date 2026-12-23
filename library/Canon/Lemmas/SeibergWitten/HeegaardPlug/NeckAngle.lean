/-
The angle by which the lines of a guide turn in the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets

/-!
# The angle in the neck

The lines that follow a curve from an edge to a handle turn by an angle which is small in the neck,
and at most a multiple of the size of the handle before it.

## Main results

* `SeibergWitten.HeegaardPlug.exists_jetLE_neckAngle`: the angle.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_neck_bounds`: the angle and the curve, if the strips
  are squeezed.
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {μ d c B e p₁ p₂ p₃ : ℝ} {S θ : ℝ → ℝ} {y : ℝ × ℝ}

/-- The part of the vector along the lines. -/
theorem jetLE_neckRun (hθ : JetLE c (fun y : ℝ × ℝ => θ y.1) y)
    (hθ1 : JetLE c (fun y : ℝ × ℝ => deriv θ y.1) y)
    (hθ2 : JetLE c (fun y : ℝ × ℝ => deriv (deriv θ) y.1) y)
    (hc : JetLE B (fun y : ℝ × ℝ => neckFade d y.2) y)
    (hc1 : JetLE e (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y)
    (hS : JetLE p₁ (fun y : ℝ × ℝ => S y.2) y)
    (hΓ : JetLE p₃ (fun y : ℝ × ℝ => neckArea S d y.2) y) :
    JetLE (4 * (μ ^ 2 * (4 * ((16 * (B * p₁ * c)) ^ 2) + 64 * (c ^ 2 * (e * p₃)))))
      (fun y => neckRun S μ d θ y - 1) y := by
  have h1 := (hc.mul hS).mul hθ1
  have h2 := ((JetLE.const (μ ^ 2)).mul ((h1.mul h1).add ((hθ.mul hθ2).mul (hc1.mul hΓ)).neg))
  refine (h2.congr (Eventually.of_forall fun y => ?_)).mono (le_of_eq ?_)
  · rw [neckRun]
    ring
  · rw [abs_of_nonneg (sq_nonneg μ)]
    ring

/-- The tangent of the angle. -/
theorem jetLE_neckTangent {n : ℝ} (hθ : JetLE c (fun y : ℝ × ℝ => θ y.1) y)
    (hθ2 : JetLE c (fun y : ℝ × ℝ => deriv (deriv θ) y.1) y)
    (hc1 : JetLE e (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y)
    (hS : JetLE p₁ (fun y : ℝ × ℝ => S y.2) y) (hi : JetLE p₂ (fun y : ℝ × ℝ => (S y.2)⁻¹) y)
    (hΓ : JetLE p₃ (fun y : ℝ × ℝ => neckArea S d y.2) y)
    (hn : JetLE n (fun y => neckRun S μ d θ y - 1) y) (hN : 1 / 2 ≤ neckRun S μ d θ y) :
    JetLE (4 * ((16 * (p₁ * e * c) + 64 * (μ ^ 2 * (c * p₃ * p₂))) *
      (2 + 4 * (1 + n) + 16 * (1 + n) ^ 2))) (neckTangent S μ d θ) y := by
  have h1 : JetLE (1 + n) (neckRun S μ d θ) y := by
    refine (((JetLE.const (1 : ℝ)).add hn).congr (Eventually.of_forall fun y => ?_)).mono
      (le_of_eq (by rw [abs_one]))
    ring
  have h2 := (((hS.mul hc1).mul hθ).add ((((JetLE.const (μ ^ 2)).mul hθ2).mul hΓ).mul hi)).mul
    (h1.inv hN)
  refine (h2.congr (Eventually.of_forall fun y => rfl)).mono (le_of_eq ?_)
  rw [abs_of_nonneg (sq_nonneg μ)]
  ring

/-- The edge and its derivatives. -/
theorem jetLE_edge (h0 : ContDiff ℝ ∞ θ) (h : ∀ k ≤ 4, ∀ s, |iteratedDeriv k θ s| ≤ c)
    (y : ℝ × ℝ) :
    JetLE c (fun y : ℝ × ℝ => θ y.1) y ∧ JetLE c (fun y : ℝ × ℝ => deriv θ y.1) y ∧
      JetLE c (fun y : ℝ × ℝ => deriv (deriv θ) y.1) y := by
  have h1 : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 h0).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv θ)) := (contDiff_infty_iff_deriv.1 h1).2
  have e0 := h 0 (by norm_num) y.1
  have e1 := h 1 (by norm_num) y.1
  have e2 := h 2 (by norm_num) y.1
  have e3 := h 3 (by norm_num) y.1
  have e4 := h 4 (by norm_num) y.1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at e0 e1 e2 e3 e4
  exact ⟨JetLE.comp_fst h0.contDiffAt e0 e1 e2, JetLE.comp_fst h1.contDiffAt e1 e2 e3,
    JetLE.comp_fst h2.contDiffAt e2 e3 e4⟩

/-- A continuous function with a small value at zero is small for small positive numbers. -/
theorem eventually_le_of_continuous {g : ℝ → ℝ} {ε : ℝ} (hg : Continuous g) (hε : g 0 < ε) :
    ∀ᶠ μ in 𝓝[>] 0, g μ ≤ ε :=
  nhdsWithin_le_nhds ((hg.tendsto 0).eventually_le_const hε)

variable {w : ℝ}

/-- The angle by which the lines turn in the neck is small, and very small before the neck. -/
theorem exists_jetLE_neckAngle (hc0 : 0 ≤ c) : ∃ A : ℝ, 0 ≤ A ∧ ∀ d ≥ 3, ∀ H : Handle w d,
    ∀ M : ℝ, ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ θ, ContDiff ℝ ∞ θ →
      (∀ k ≤ 4, ∀ s, |iteratedDeriv k θ s| ≤ c) → ∀ y : ℝ × ℝ, 0 ≤ y.2 →
      μ * H.stretch y.2 ≤ M → 1 / 2 ≤ neckRun H.stretch μ d θ y ∧
        (y.2 < d → JetLE (A / (d - 2)) (neckAngle H.stretch μ d θ) y) ∧
        (d ≤ y.2 → JetLE (K * (μ ^ 2 * H.stretch y.2)) (neckAngle H.stretch μ d θ) y) := by
  obtain ⟨B, hB1, -, hB⟩ := exists_jetLE_neckFade
  have hB0 : 0 ≤ B := by linarith
  set A := 176 * (16 * (B * c) + 1)
  have hA : 0 ≤ A := by positivity
  refine ⟨A + A ^ 2, by positivity, fun d hd H M => ?_⟩
  obtain ⟨K, hK1, hK⟩ := H.exists_jetLE_stretch hd
  have hK0 : 0 ≤ K := by linarith
  have hd0 : 0 < d - 2 := by linarith
  set N₁ := 4 * (4 * (16 * (B * 1 * c)) ^ 2 + 64 * (c ^ 2 * (B / (d - 2) * K)))
  set N₂ := 4 * (4 * (16 * (B * (K * M) * c)) ^ 2)
  set K₂ := 256 * (c * K ^ 2) * (2 + 4 * (1 + N₂) + 16 * (1 + N₂) ^ 2)
  refine ⟨K₂ * (1 + K₂ * |M|), ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos,
    eventually_le_of_continuous (g := fun μ => μ ^ 2 * N₁) (ε := 1 / 2) (by fun_prop) (by simp),
    eventually_le_of_continuous (g := fun μ => μ ^ 2 * (64 * (c * K))) (ε := (d - 2)⁻¹)
      (by fun_prop) (by simpa using hd0)] with μ hμ hμ1 hμN hμK θ hθ hθc y hy hyM
  obtain ⟨g0, g1, g2⟩ := jetLE_edge hθ hθc y
  obtain ⟨-, e1, e2, e3⟩ := hK y hy
  obtain ⟨f1, f2⟩ := hB d hd y
  rcases lt_or_ge y.2 d with h | h
  · have h1 : (fun y : ℝ × ℝ => H.stretch y.2) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds h)] with x hx
      exact H.stretch_eq_one x.2 hx.le
    have h2 : (fun y : ℝ × ℝ => (H.stretch y.2)⁻¹) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [h1] with x hx
      rw [hx, inv_one]
    have h3 : JetLE 1 (fun y : ℝ × ℝ => H.stretch y.2) y :=
      ((JetLE.const (1 : ℝ)).congr h1).mono abs_one.le
    have h4 : JetLE 1 (fun y : ℝ × ℝ => (H.stretch y.2)⁻¹) y :=
      ((JetLE.const (1 : ℝ)).congr h2).mono abs_one.le
    have h5 : JetLE K (fun y : ℝ × ℝ => neckArea H.stretch d y.2) y :=
      e3.mono (by rw [h1.eq_of_nhds, one_pow, mul_one])
    have h6 : JetLE (1 / 2) (fun y => neckRun H.stretch μ d θ y - 1) y :=
      (jetLE_neckRun g0 g1 g2 f1 f2 h3 h5).mono (le_trans (le_of_eq (by ring)) hμN)
    have h7 : 1 / 2 ≤ neckRun H.stretch μ d θ y := by linarith [(abs_le.1 h6.abs_le).1]
    refine ⟨h7, fun _ => ?_, fun h8 => absurd h h8.not_gt⟩
    have h8 : JetLE (A / (d - 2)) (neckTangent H.stretch μ d θ) y := by
      refine (jetLE_neckTangent g0 g2 f2 h3 h4 h5 h6 h7).mono ?_
      have h9 : A / (d - 2) = 176 * (16 * (B / (d - 2) * c) + (d - 2)⁻¹) := by
        simp only [A]
        field_simp
      rw [h9]
      linarith
    refine h8.arctan.mono ?_
    rw [add_div]
    have h9 : (A / (d - 2)) ^ 2 = A ^ 2 / (d - 2) / (d - 2) := by field_simp
    rw [h9]
    gcongr
    exact div_le_self (by positivity) (by linarith)
  · have hS := H.stretch_pos y.2
    have hμS : 0 < μ * H.stretch y.2 := mul_pos hμ hS
    have h1 : (fun y : ℝ × ℝ => deriv (neckFade d) y.2) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually
        (Ioi_mem_nhds (show d - 1 < y.2 by linarith))] with x hx
      have h2 : neckFade d =ᶠ[𝓝 x.2] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with r hr
        exact neckFade_eq_one (by linarith) hr.le
      rw [h2.deriv_eq, deriv_const]
    have h2 : JetLE 0 (fun y : ℝ × ℝ => deriv (neckFade d) y.2) y :=
      ((JetLE.const (0 : ℝ)).congr h1).mono abs_zero.le
    have h6 : JetLE N₂ (fun y => neckRun H.stretch μ d θ y - 1) y := by
      refine (jetLE_neckRun g0 g1 g2 f1 h2 e1 e3).mono ?_
      calc _ = 4 * (4 * (16 * (B * (K * (μ * H.stretch y.2)) * c)) ^ 2) := by ring
        _ ≤ _ := by
          simp only [N₂]
          gcongr
    have h7 : 1 / 2 ≤ neckRun H.stretch μ d θ y := by
      rw [neckRun, h1.eq_of_nhds, zero_mul, mul_zero, sub_zero]
      have : 0 ≤ μ ^ 2 * (neckFade d y.2 * H.stretch y.2 * deriv θ y.1) ^ 2 := by positivity
      linarith
    refine ⟨h7, fun h8 => absurd h h8.not_ge, fun _ => ?_⟩
    have hN₂ := h6.nonneg
    have hK₂ : 0 ≤ K₂ := by positivity
    have h8 : JetLE (K₂ * (μ ^ 2 * H.stretch y.2)) (neckTangent H.stretch μ d θ) y := by
      refine (jetLE_neckTangent g0 g2 h2 e1 e2 e3 h6 h7).mono (le_of_eq ?_)
      simp only [K₂]
      field_simp
      ring
    refine h8.arctan.mono ?_
    have h9 : μ ^ 2 * H.stretch y.2 ≤ |M| := by
      rw [pow_two, mul_assoc]
      exact (mul_le_of_le_one_left hμS.le hμ1.2).trans (hyM.trans (le_abs_self M))
    calc _ = K₂ * (1 + K₂ * (μ ^ 2 * H.stretch y.2)) * (μ ^ 2 * H.stretch y.2) := by ring
      _ ≤ _ := by gcongr

variable {w δ σ c B : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ}

/-- The numbers that belong to a guide behind the front. -/
theorem IsSqueeze.exists_neck_bounds (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hc : 0 ≤ c) (hB : 0 ≤ B) :
    ∃ d₀ : ℝ, 3 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D,
      IsNeck H μ D ν → ∀ θ, ContDiff ℝ ∞ θ → (∀ k ≤ 4, ∀ s, |iteratedDeriv k θ s| ≤ c) →
      ∀ s, ∀ t ∈ Ioo μ D, let S := H.stretch
        let y : ℝ × ℝ := (s, (D - t) / μ)
        0 < neckRun S μ d θ y ∧ |deriv S y.2| ≤ K * S y.2 ∧
        JetLE K (fun y : ℝ × ℝ => neckFade d y.2 * θ y.1) y ∧
        JetLE (K * μ * (μ * S y.2) ^ 2)
          (fun y : ℝ × ℝ => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2)) y ∧
        ∃ b ≤ 1, JetLE b (neckAngle S μ d θ) y ∧ B * (b + b ^ 2 * (S y.2 + |deriv S y.2|)) ≤ 1 ∧
          b + b ^ 2 * (S y.2 + |deriv S y.2|) ≤ if t ≤ D - μ * d then K * μ else 2 := by
  obtain ⟨A, hA, hA1⟩ := exists_jetLE_neckAngle (w := w) hc
  obtain ⟨B₁, hB1, -, hB2⟩ := exists_jetLE_neckFade
  refine ⟨3 + (2 * B + 1) * A, by nlinarith, fun d hd H => ?_⟩
  have hd3 : 3 ≤ d := by nlinarith
  obtain ⟨k, hk, -, hk'⟩ := hν.exists_neckHeight_eq hδ H
  set M := k + 2
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨K₁, hK₁⟩ := hA1 d hd3 H M
  obtain ⟨K₂, hK₂1, hK₂⟩ := H.exists_jetLE_stretch hd3
  set Q := |K₁| * M + K₁ ^ 2 * (1 + K₂) * M ^ 3
  have hQ : 0 ≤ Q := by positivity
  refine ⟨K₂ + 4 * (B₁ * c) + 64 * (c * K₂) + Q, by
    have : 0 ≤ 4 * (B₁ * c) + 64 * (c * K₂) := by positivity
    linarith, ?_⟩
  filter_upwards [hK₁, self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos,
    eventually_le_of_continuous (g := fun μ => |K₁| * M * μ) (ε := 1) (by fun_prop) (by simp),
    eventually_le_of_continuous (g := fun μ => B * Q * μ) (ε := 1) (by fun_prop) (by simp),
    hk' 0 1 one_pos] with μ h1 hμ hμ1 hμ2 hμ3 hμk D hD θ hθ hθc s t ht
  intro S y
  have hy : 0 ≤ y.2 := div_nonneg (sub_nonneg.2 ht.2.le) (le_of_lt hμ)
  have hm : μ * H.stretch y.2 ≤ M := by
    obtain ⟨-, g1, g2⟩ := hμk D hD
    have g3 : neckHeight H.stretch μ D t ≤ k + 1 := by
      rcases le_total t (D - μ * (d + 1)) with g4 | g4
      · rw [g1 t g4]
        have g5 : Real.exp (-2 * t / μ) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hμ1.1, ht.1]) hμ1.1.le)
        nlinarith
      · exact (g2 t g4).trans (by linarith)
    rw [neckHeight, ← mul_pow] at g3
    nlinarith [sq_nonneg (μ * H.stretch y.2 - 1 / 2)]
  obtain ⟨n1, n2, n3⟩ := h1 θ hθ hθc y hy hm
  obtain ⟨k1, -, -, k4⟩ := hK₂ y hy
  obtain ⟨g0, g1, g2⟩ := jetLE_edge hθ hθc y
  have hS : 0 < S y.2 := H.stretch_pos y.2
  have hμ0 : 0 < μ := hμ
  have hcK : 0 ≤ 64 * (c * K₂) := by positivity
  have hcB : 0 ≤ 4 * (B₁ * c) := by positivity
  refine ⟨by linarith, k1.trans (by gcongr; linarith),
    ((hB2 d hd3 y).1.mul g0).mono (by linarith), ?_, ?_⟩
  · refine (((JetLE.const σ).mul g1).mul ((JetLE.const (μ ^ 3)).mul k4)).mono ?_
    have h2 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [h2, abs_of_pos (pow_pos hμ0 3)]
    calc _ = 64 * (c * K₂) * μ * (μ * S y.2) ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · rcases lt_or_ge y.2 d with h2 | h2
    · have h3 : ¬ t ≤ D - μ * d := by
        intro h3
        refine h2.not_ge ((le_div_iff₀ hμ0).2 ?_)
        linarith
      have h4 : S =ᶠ[𝓝 y.2] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds h2] with x hx
        exact H.stretch_eq_one x hx.le
      have h5 : 0 < d - 2 := by linarith
      have h6 : A / (d - 2) ≤ 1 := by
        rw [div_le_one h5]
        nlinarith
      have h7 : (2 * B) * (A / (d - 2)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one h5]
        nlinarith
      have h8 : 0 ≤ A / (d - 2) := by positivity
      refine ⟨A / (d - 2), h6, n2 h2, ?_, ?_⟩
      · rw [h4.eq_of_nhds, h4.deriv_eq, deriv_const, abs_zero, add_zero, mul_one]
        nlinarith [mul_nonneg hB h8]
      · rw [h4.eq_of_nhds, h4.deriv_eq, deriv_const, abs_zero, add_zero, if_neg h3]
        nlinarith
    · have h3 : t ≤ D - μ * d := by
        have := (le_div_iff₀ hμ0).1 h2
        linarith
      have h4 : |K₁| * (μ ^ 2 * S y.2) ≤ |K₁| * M * μ := by
        calc _ = |K₁| * (μ * S y.2) * μ := by ring
          _ ≤ _ := by gcongr
      have h5 : (|K₁| * (μ ^ 2 * S y.2)) ^ 2 * (S y.2 + |deriv S y.2|) ≤
          K₁ ^ 2 * (1 + K₂) * M ^ 3 * μ := by
        calc _ ≤ (|K₁| * (μ ^ 2 * S y.2)) ^ 2 * (S y.2 + K₂ * S y.2) := by gcongr
          _ = K₁ ^ 2 * (1 + K₂) * (μ * S y.2) ^ 3 * μ := by
            rw [mul_pow, sq_abs]
            ring
          _ ≤ _ := by gcongr
      have h6 : |K₁| * (μ ^ 2 * S y.2) + (|K₁| * (μ ^ 2 * S y.2)) ^ 2 *
          (S y.2 + |deriv S y.2|) ≤ Q * μ := by
        simp only [Q, add_mul]
        linarith
      refine ⟨|K₁| * (μ ^ 2 * S y.2), h4.trans hμ2, (n3 h2).mono (by gcongr; exact le_abs_self _),
        ?_, ?_⟩
      · refine (mul_le_mul_of_nonneg_left h6 hB).trans ?_
        rwa [← mul_assoc]
      · rw [if_pos h3]
        refine h6.trans ?_
        gcongr
        linarith

end SeibergWitten.HeegaardPlug
