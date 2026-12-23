/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.Kauffman.SlideStandard

/-!
# The crossing change from the strips of the changed crossing

Let a family of bands `b` meet an oriented coordinate ball in the standard crossing, the two
bands of the crossing being named pieces of two bands of `b`.  Let `b'` be a family of bands
which agrees with `b` outside the box of the crossing and of which the two bands of the crossing
with the other strand on top are lengthwise pieces, of some bands and in some parametrisation.
Then these pieces are the pieces of the same two bands in the same parametrisations as for `b`:
near the ends of the strips the two crossings coincide and lie outside the box, where `b'` is
`b`, and a family of bands is injective up to the period.  So `b'` is the family `b` with its
crossing changed.

## Main results

* `Skein.KCF.IsCrossing.isCrossingChange_of_isCrossStrip`: the crossing change.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A piece of a band is determined near its ends.**  Let `b'` agree with `b` outside the box
of a chart `φ`, let the strip `σ` be a named piece of the band `i₁` of `b`, and let the strip
`σ'`, which coincides with `σ` and lies outside the box for the lengthwise parameters in
`(5/2, 3]`, be a lengthwise piece of some band of `b'`.  Then `σ'` is the piece of the band `i₁`
of `b'` with the parametrisation of `σ`. -/
theorem apply_eq_of_isCrossStrip {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : InjOn φ standardBall)
    {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    (hoff : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' crossBox → b' i (s, t) = b i (s, t))
    {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ x ∈ Ioc (5 / 2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      σ' (x, s) = σ (x, s) ∧ σ (x, s) ∈ standardBall ∧ σ (x, s) ∉ crossBox)
    {i₁ : Fin n} {t₁ c₁ e₁ : ℝ} (he₁ : |e₁| = 1)
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i₁ (t₁ + c₁ * x, e₁ * s) = φ (σ (x, s)))
    (h' : IsCrossStrip b' φ σ') :
    ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b' i₁ (t₁ + c₁ * x, e₁ * s) = φ (σ' (x, s)) := by
  obtain ⟨i, t₀, c, e, -, he, hstrip⟩ := h'
  have habs : ∀ {e' s : ℝ}, |e'| = 1 → s ∈ Icc (-1 : ℝ) 1 → |e' * s| ≤ 1 := fun he' hs => by
    rw [abs_mul, he', one_mul]
    exact abs_le.2 hs
  -- the two pieces coincide near the end
  have key : ∀ x ∈ Ioc (5 / 2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' i₁ (t₁ + c₁ * x, e₁ * s) = b' i (t₀ + c * x, e * s) := by
    intro x hx s hs
    have hx' : x ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨e1, e2, e3⟩ := hσ x hx s hs
    have hout : b i₁ (t₁ + c₁ * x, e₁ * s) ∉ φ '' crossBox := by
      rw [h x hx' s hs]
      rintro ⟨q, hq, hqe⟩
      exact e3 (hφ (crossBox_subset_standardBall hq) e2 hqe ▸ hq)
    rw [hoff i₁ _ _ (habs he₁ hs) hout, h x hx' s hs, hstrip x hx' s hs, e1]
  have hemb := hb'.2.2.2.1
  have h3 : (3 : ℝ) ∈ Ioc (5 / 2 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the band and the sign
  obtain ⟨hi, hee, -⟩ := hemb i₁ i _ _ _ _ (habs he₁ hs1) (habs he hs1) (key 3 h3 1 hs1)
  rw [mul_one, mul_one] at hee
  subst hi hee
  -- the parameters differ by an integer at the end
  obtain ⟨-, -, k, hk⟩ := hemb i₁ i₁ _ _ _ _ (habs he₁ hs0) (habs he₁ hs0) (key 3 h3 0 hs0)
  -- the speeds are equal
  have hc : c = c₁ := by
    by_contra hne
    have hd : c - c₁ ≠ 0 := sub_ne_zero.2 hne
    set δ : ℝ := min (1 / 4) (1 / (4 * |c - c₁|)) with hδ
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
    have hx : 3 - δ ∈ Ioc (5 / 2 : ℝ) 3 := ⟨by linarith, by linarith⟩
    obtain ⟨-, -, k', hk'⟩ := hemb i₁ i₁ _ _ _ _ (habs he₁ hs0) (habs he₁ hs0)
      (key (3 - δ) hx 0 hs0)
    have hint : (c - c₁) * δ = ((k - k' : ℤ) : ℝ) := by
      push_cast
      linarith
    have hsmall : |(c - c₁) * δ| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hδpos]
      calc |c - c₁| * δ ≤ |c - c₁| * (1 / (4 * |c - c₁|)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ = 1 / 4 := by
            field_simp
    have hzero : k - k' = 0 := by
      by_contra hkk
      have h1 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hkk
      rw [hint] at hsmall
      linarith
    rw [hzero, Int.cast_zero] at hint
    exact (mul_ne_zero hd hδpos.ne') hint
  subst hc
  have ht : t₀ = t₁ + k := by linarith
  intro x hx s hs
  rw [← hstrip x hx s hs, ht, show t₁ + (k : ℝ) + c * x = t₁ + c * x + k by ring,
    hb'.apply_add_int]

/-- **The crossing change from its strips.**  Let the family of bands `b` meet the oriented
coordinate ball `φ` in the standard crossing, and let `b'` be a family of bands which agrees
with `b` outside the box of the crossing and of which the two bands of the crossing with the
other strand on top are lengthwise pieces.  Then `b'` is the family `b` with its crossing
changed. -/
theorem IsCrossing.isCrossingChange_of_isCrossStrip [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hb' : IsBandFamily I b')
    (hmo : IsCrossStrip b' φ oppositeOverStrip) (hmu : IsCrossStrip b' φ oppositeUnderStrip)
    (hoff : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' crossBox → b' i (s, t) = b i (s, t)) :
    IsCrossingChange (I := I) φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ := by
  have hφ : InjOn φ standardBall := h.ball.2.2
  have hhill : ∀ x ∈ Ioc (5 / 2 : ℝ) 3, hill x = 0 := fun x hx => by
    unfold hill
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [hx.1])
  refine ⟨hb', ?_, ?_, fun i s u hu hout => hoff i s u hu fun hin =>
    hout (image_mono crossBox_subset_standardBall hin)⟩
  · refine apply_eq_of_isCrossStrip hφ hb' hoff (σ := overStrip) (σ' := oppositeUnderStrip)
      (fun x hx s hs => ⟨?_, ?_, ?_⟩) h.sign₁ h.upper hmu
    · simp [oppositeUnderStrip, overStrip, hhill x hx]
    · intro k
      have hs' := abs_le.2 hs
      fin_cases k
      · simpa [overStrip] using abs_le.2 ⟨by linarith [hx.1], hx.2⟩
      · simp only [overStrip]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ge_iff_le]
        rw [abs_div]
        norm_num
        linarith
      · simp [overStrip, hhill x hx]
    · intro hbox
      have := hbox 0
      simp only [Fin.isValue, overStrip, Matrix.cons_val_zero] at this
      rw [abs_of_pos (by linarith [hx.1])] at this
      linarith [hx.1]
  · refine apply_eq_of_isCrossStrip hφ hb' hoff (σ := underStrip) (σ' := oppositeOverStrip)
      (fun x hx s hs => ⟨?_, ?_, ?_⟩) h.sign₂ h.lower hmo
    · simp [oppositeOverStrip, underStrip, hhill x hx]
    · intro k
      have hs' := abs_le.2 hs
      fin_cases k
      · simp only [underStrip]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ge_iff_le]
        rw [abs_div]
        norm_num
        linarith
      · simpa [underStrip] using abs_le.2 ⟨by linarith [hx.1], hx.2⟩
      · simp [underStrip, hhill x hx]
    · intro hbox
      have := hbox 1
      simp only [Fin.isValue, underStrip, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rw [abs_of_pos (by linarith [hx.1])] at this
      linarith [hx.1]

end Skein.KCF
