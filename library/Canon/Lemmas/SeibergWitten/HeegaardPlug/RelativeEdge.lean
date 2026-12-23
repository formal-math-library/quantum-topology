/-
The one-form relative to the curve from an edge to a handle, near the curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeEstimate

/-!
# The one-form near the curve, before the neck

The one-form that vanishes on the surface of the curve from an edge to a handle has a positive
derivative near the curve, in the pages and behind them up to the neck.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isPositiveForm_near`
-/

open Manifold Set Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The growth is not too large for the slope of the field. -/
private theorem add_mul_sq_le {P B C ε η μ g R y N : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B) (hg : 0 < g)
    (hgR : g ≤ R) (hy : |y| ≤ η * g) (hN : 0 ≤ N) (hNR : N ≤ R * μ) (hC : μ ^ 2 * g * P ≤ C)
    (h1 : R ^ 3 * |C| * η ^ 2 ≤ ε / 2) (h2 : R ^ 3 * B * μ ^ 2 ≤ ε / 2) :
    (P * y ^ 2 + B * g) * N ^ 2 ≤ ε := by
  have hy2 : y ^ 2 ≤ (η * g) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  have hN2 : N ^ 2 ≤ (R * μ) ^ 2 := pow_le_pow_left₀ hN hNR 2
  have hR : 0 ≤ R := hg.le.trans hgR
  calc (P * y ^ 2 + B * g) * N ^ 2 ≤ (P * (η * g) ^ 2 + B * R) * (R * μ) ^ 2 := by gcongr
    _ = η ^ 2 * R ^ 2 * g * (μ ^ 2 * g * P) + R ^ 3 * B * μ ^ 2 := by ring
    _ ≤ η ^ 2 * R ^ 2 * R * |C| + R ^ 3 * B * μ ^ 2 := by
        gcongr
        exact hC.trans (le_abs_self C)
    _ ≤ ε := by linarith

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
  (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
  (hw : 0 < w) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (C₀ : ℝ)

include hν hP hw hδ hσ hκ hℓ

/-- **The one-form is positive near the curve**, before the neck. -/
theorem IsSqueeze.exists_isPositiveForm_near : ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ B₀, ∀ B ≥ B₀,
    ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₁ ℓ₁ : ℝ, 0 < ℓ₁ ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f →
      IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        ∀ p s t z, t ∈ Ioc (-ℓ₁) (D - μ * d) → |z.im| < η * collarHeight μ h t / 2 →
          IsSteepAt C₀ C₁ η μ E.turn h p t →
            let A := E.edgeRelativeForm B η μ d D h p
            ∃ m, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
              ((∀ k : ℤ, z ≠ E.curve (s, t) + k * w) → 0 < m) ∧
              IsPositiveForm σ m (E.turn (z, t)) (E.field η μ h (s, z, t)) A (s, z, t) := by
  obtain ⟨d₀, hdata⟩ := hν.exists_edgeGuide_le hP hw hδ hσ hκ hℓ C
  refine ⟨max d₀ 3, fun d hd H => ?_⟩
  have hd2 : 2 < d := by linarith [(le_max_right d₀ 3).trans hd]
  obtain ⟨R₁, η₂, ℓ₂, hR₁, hη₂, hℓ₂, hdata⟩ := hdata d ((le_max_left _ _).trans hd) H
  obtain ⟨R₂, hR₂, hheight⟩ := hν.exists_collarHeight_le hδ hd2 H
  obtain ⟨R₃, hR₃, hturn⟩ := hν.exists_stripTurn_le hP hw hδ hd2 H
  obtain ⟨R, hR1, hR2, hR3, hR4⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R ∧ 2 * R₂ * R₁ ≤ R :=
    ⟨max (max R₁ R₂) (max R₃ (2 * R₂ * R₁)), by simp, by simp, by simp, by simp⟩
  have hR : 1 ≤ R := hR₁.trans hR1
  obtain ⟨B₀, ε, hε, hnear⟩ := Guide.exists_isPositiveForm_near hw hσ hR
  refine ⟨max B₀ 1, fun B hB => ?_⟩
  have hB0 : 0 < B := one_pos.trans_le ((le_max_right _ _).trans hB)
  obtain ⟨η₁, hη₁, hη₁'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((eventually_le_of_continuous
    (g := fun η => η) continuous_id hη₂).and ((eventually_le_of_continuous (g := fun η => η * R)
      (by fun_prop) (by simpa using hδ)).and ((eventually_le_of_continuous (g := fun η => η ^ 2 * R)
        (by fun_prop) (by simp : _ < (1 : ℝ))).and (eventually_le_of_continuous
          (g := fun η => R ^ 3 * |C₀| * η ^ 2) (ε := ε / 2) (by fun_prop) (by simpa using hε)))))
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  obtain ⟨he1, he2, he3, he4⟩ := hη₁' hη
  have hη4 : 0 < η / 4 := by linarith [hη.1]
  obtain ⟨ℓ₁, hl1, hl2, hl3, hℓ₁⟩ := ((eventually_le_of_continuous (g := fun ℓ => ℓ) continuous_id
    hℓ₂).and ((eventually_le_of_continuous (g := fun ℓ => R * ℓ) (ε := η / 4) (by fun_prop)
      (by simpa using hη4)).and ((eventually_le_of_continuous (g := fun ℓ => B * (2 * ℓ) ^ 2)
        (by fun_prop) (by simpa using hε)).and self_mem_nhdsWithin))).exists
  replace hℓ₁ : 0 < ℓ₁ := hℓ₁
  refine ⟨R * ε⁻¹, ℓ₁, hℓ₁, ?_⟩
  filter_upwards [hdata η ⟨hη.1, he1⟩, hheight, hturn, self_mem_nhdsWithin,
    eventually_le_of_continuous (g := fun μ => R * μ) (by fun_prop) (by simpa using hε),
    eventually_le_of_continuous (g := fun μ => R * μ) (ε := η / 4) (by fun_prop)
      (by simpa using hη4),
    eventually_le_of_continuous (g := fun μ => R * μ) (by fun_prop) (by simpa using hℓ₁),
    eventually_le_of_continuous (g := fun μ => μ) continuous_id one_pos,
    eventually_le_of_continuous (g := fun μ => R ^ 3 * B * μ ^ 2) (ε := ε / 2) (by fun_prop)
      (by simpa using hε)] with μ hdata hheight hturn hμ hm1 hm2 hm3 hm4 hm5 D f hf hN
  beta_reduce at he1 he2 he3 he4 hl1 hl2 hl3 hm1 hm2 hm3 hm4 hm5
  replace hμ : 0 < μ := hμ
  intro h E p s t z ht hz hp A
  have htD : t ≤ D := ht.2.trans (sub_le_self D (mul_nonneg hμ.le (by linarith)))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdata D f hf hN s t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨hg, hg1, hg2, hg3, hg4⟩ := hheight D hN t htD
  obtain ⟨h7, h8⟩ := h6 z hz
  replace hturn := hturn D hN t htD
  clear hdata hheight h6 hη₁' hη₁
  set g := collarHeight μ h t
  set ξ := E.curve (s, t)
  have hR0 : 0 ≤ R := by linarith
  have hmax : max (-t) 0 ≤ ℓ₁ := max_le (by linarith [ht.1]) hℓ₁.le
  have hξ : |ξ.im| ≤ η / 2 * g := by
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hg.le)
    have h9 : 0 ≤ μ + max (-t) 0 := add_nonneg hμ.le (le_max_right _ _)
    calc R₁ * (μ + max (-t) 0) ≤ R * (μ + ℓ₁) := by gcongr
      _ ≤ η / 2 := by linarith
  have hηg : η * g ≤ δ := (mul_le_mul_of_nonneg_left (hg1.trans hR2) hη.1.le).trans he2
  have hturn' {ν : ℂ} (h : |ν.re| ≤ R₃ ∧ ν.im ≤ R₃ * g ∧ g ≤ R₃ * ν.im) :
      |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im := by
    have h9 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le h.2.2) (by linarith)
    exact ⟨h.1.trans hR3, h.2.1.trans (by gcongr), h.2.2.trans (by gcongr)⟩
  -- the distance from the curve
  obtain ⟨n, u, hu, hu1⟩ : ∃ (n : ℤ) (u : ℂ), z = ξ + u + n * w ∧ |u.re| ≤ w / 2 := by
    refine ⟨round ((z - ξ).re / w), z - ξ - round ((z - ξ).re / w) * w, by ring, ?_⟩
    have h9 : (z - ξ - round ((z - ξ).re / w) * w).re =
        ((z - ξ).re / w - round ((z - ξ).re / w)) * w := by
      rw [sub_mul, div_mul_cancel₀ _ hw.ne']
      simp
    rw [h9, abs_mul, abs_of_pos hw]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round ((z - ξ).re / w)) hw.le]
  have hu2 : |u.im| ≤ η * g := by
    have h9 : u.im = z.im - ξ.im := by simp [hu]
    rw [h9]
    exact (abs_sub _ _).trans (by linarith)
  have hzδ : |z.im| ≤ δ / 2 := by linarith
  have hzη : |z.im| ≤ η * g := hz.le.trans (half_le_self (mul_nonneg hη.1.le hg.le))
  obtain ⟨ht1, ht2⟩ := hturn ξ (by linarith)
  obtain ⟨ht3, ht4⟩ := ht2 u n hu1 (by
    have h9 : (ξ + u).im = z.im := by simp [hu]
    rwa [h9])
  rw [← hu] at ht3 ht4
  have hcont : Continuous h := (contDiff_neckHeight H.contDiff_stretch).continuous
  have hq := hasDerivAt_collarWeight (B := B) (μ := μ) (d := d) (D := D) (t := t) hcont
  have hN0 : 0 ≤ stripNorm g (u, 0) := by
    unfold stripNorm
    positivity
  have hN1 : R₃ * stripNorm g (u, 0) ≤ R * stripNorm g (u, 0) := mul_le_mul_of_nonneg_right hR3 hN0
  have hRμ : R₁ * μ ≤ ε := (mul_le_mul_of_nonneg_right hR1 hμ.le).trans hm1
  refine hnear E (r := fun t => η * collarHeight μ h t / 2) (q := collarWeight B μ d D h) (g := g)
    (B := B) n rfl rfl ((le_max_left _ _).trans hB) hg h1 h2 hp.differentiableAt hq.differentiableAt
    ?_ hz (hturn' (hturn z hzδ).1) (hturn' ht1) (h7.trans hRμ) (h4.trans hRμ)
    (fun a ha => ⟨(stripNorm_le_of_abs_im_le hR₂ hg hg1 (h5 a ha).1 (h5 a ha).2.1).trans hR4,
      (h5 a ha).2.2.trans hR1⟩) hu hu1 ?_ (ht3.trans hN1)
    (ht4.trans (mul_le_mul_of_nonneg_right hN1 hg.le))
    ((h8 u n hu).trans (mul_le_mul_of_nonneg_right hR1 hN0)) (hp.mul_sq_le z hzη) ?_ ?_ ?_ ?_
  · have := continuous_collarHeight (μ := μ) hcont
    fun_prop
  · calc u.im ^ 2 ≤ (η * g) ^ 2 := sq_le_sq' (abs_le.1 hu2).1 (abs_le.1 hu2).2
      _ = η ^ 2 * g * g := by ring
      _ ≤ η ^ 2 * R * g := by gcongr; exact hg1.trans hR2
      _ ≤ g := mul_le_of_le_one_left hg.le he3
  · have h9 : 0 < ε⁻¹ := inv_pos.2 hε
    have h10 := hp.le_deriv
    have h11 : 0 < deriv p t := (by positivity : 0 < R * ε⁻¹).trans_le h10
    rcases le_or_gt t 0 with h12 | h12
    · calc ε⁻¹ ≤ R₂ * g * ε⁻¹ := le_mul_of_one_le_left h9.le (hg2 (h12.trans hμ.le))
        _ ≤ R * g * ε⁻¹ := by gcongr
        _ = g * (R * ε⁻¹) := by ring
        _ ≤ g * deriv p t := by gcongr
    · calc ε⁻¹ ≤ R * ε⁻¹ := le_mul_of_one_le_left h9.le hR
        _ ≤ μ * h t * deriv p t := hp.le_mul h12
        _ ≤ 1 * g * deriv p t := by
          have := neckHeight_pos H.stretch_pos hμ.ne' (D := D) t
          gcongr
          exact hg3 h12.le
        _ = _ := by rw [one_mul]
  · rw [hq.deriv, neckCut_eq_one hd2 hμ ht.2, one_mul, neg_mul]
  · have h9 : |collarWeight B μ d D h t| ≤ B * (2 * ℓ₁) * g := by
      refine (hg4 B hB0.le).trans ?_
      gcongr
      have : R₂ * μ ≤ ℓ₁ := (mul_le_mul_of_nonneg_right hR2 hμ.le).trans hm3
      linarith
    calc collarWeight B μ d D h t ^ 2 ≤ (B * (2 * ℓ₁) * g) ^ 2 :=
          sq_le_sq' (abs_le.1 h9).1 (abs_le.1 h9).2
      _ = B * (2 * ℓ₁) ^ 2 * B * g ^ 2 := by ring
      _ ≤ ε * B * g ^ 2 := by gcongr
  · rcases le_or_gt t (μ / 16) with h9 | h9
    · have h10 : E.field η μ h (s, z, t) = (0, 1) := if_pos h9
      rw [h10]
      simpa [stripNorm] using hε.le
    · have h10 : 0 < t := by linarith
      have h11 := hp.mul_le h10
      have h12 : 0 ≤ deriv p t := by
        refine le_trans ?_ hp.le_deriv
        positivity
      rw [← collarHeight_eq (h := h) hμ h9.le] at h11
      refine add_mul_sq_le h12 hB0.le hg (hg1.trans hR2) hu2 ?_ ?_ h11 he4 hm5
      · unfold stripNorm
        positivity
      · refine le_trans ?_ (h7.trans (mul_le_mul_of_nonneg_right hR1 hμ.le))
        simp only [stripNorm, Prod.fst_sub, Prod.snd_sub, sub_zero, abs_zero, add_zero]
        exact le_add_of_nonneg_right (abs_nonneg _)

end SeibergWitten.HeegaardPlug
