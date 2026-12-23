/-
The selection argument which turns a mean value inequality and small energy into a pointwise
bound on a cylinder.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Real.Sqrt

/-!
# Small energy bounds the density on a cylinder

Let `u ≥ 0` be continuous on `ℝ × M`, `M` compact, and suppose that a bound `B` of `u` on the
slab of radius `ρ` around a time gives `u ≤ C ((ρ⁴)⁻¹ E + ρ B + ρ² (1 + √B) B)` at that time.
Here the last two terms come from the non-local part of the equation, which is bounded by the
suprema over the slices only.  A maximum of `(r - |t - t₀|)⁴ u` is then bounded in terms of `E`,
provided `E` is small: the supremum over each nearby slice is at most sixteen times the value at
the maximum, so both error terms are absorbed.

* `FarTopology.InstantonClosed.exists_forall_le_of_mean_value`: the selection argument.
* `FarTopology.InstantonClosed.exists_forall_le_of_integral_le`: the same with the energy as an
  integral over the strip; only slabs inside the strip are used.
-/

open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- One step of the selection: if the slices near a point are at most sixteen times its value,
small energy bounds the value at the scale `δ`. -/
theorem exists_pow_four_mul_le {C₁ ρ₀ : ℝ} (hC : 0 < C₁) (hρ₀ : 0 < ρ₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ S E δ : ℝ, 0 < S → 0 < δ → 0 ≤ E → E ≤ ε →
      (∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ρ ≤ δ →
        S ≤ C₁ * ((ρ ^ 4)⁻¹ * E + ρ * (16 * S) + ρ ^ 2 * (1 + √(16 * S)) * (16 * S))) →
      δ ^ 4 * S ≤ C * E * (1 + δ ^ 4) := by
  obtain ⟨η, hη, hη0, hη1, hηC⟩ : ∃ η, 0 < η ∧ η ≤ ρ₀ ∧ η ≤ 1 ∧ 192 * C₁ * η ≤ 1 :=
    ⟨min (min ρ₀ 1) (192 * C₁)⁻¹, by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))⟩
  refine ⟨η ^ 4 / (4 * C₁), 2 * C₁ * (1 + (η ^ 4)⁻¹), by positivity, by positivity,
    fun S E δ hS hδ hE hEε hstep => ?_⟩
  have absorb : ∀ ρ, 0 < ρ → ρ ≤ η → ρ ≤ δ → ρ ^ 2 * √S ≤ η →
      S * ρ ^ 4 ≤ 2 * C₁ * E := fun ρ hρ hρη hρδ hρS => by
    have h := hstep ρ hρ (hρη.trans hη0) hρδ
    have hsqrt : √(16 * S) = 4 * √S := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at h
    have hρ2 : ρ ^ 2 ≤ η := by nlinarith
    have hsum : ρ + ρ ^ 2 * (1 + 4 * √S) ≤ 6 * η := by nlinarith
    have hsmall : C₁ * (ρ * (16 * S) + ρ ^ 2 * (1 + 4 * √S) * (16 * S)) ≤ S / 2 := by
      calc C₁ * (ρ * (16 * S) + ρ ^ 2 * (1 + 4 * √S) * (16 * S))
          = 16 * C₁ * S * (ρ + ρ ^ 2 * (1 + 4 * √S)) := by ring
        _ ≤ 16 * C₁ * S * (6 * η) := by gcongr
        _ = 192 * C₁ * η * (S / 2) := by ring
        _ ≤ 1 * (S / 2) := by gcongr
        _ = S / 2 := one_mul _
    have hhalf : S ≤ 2 * C₁ * E * (ρ ^ 4)⁻¹ := by linarith
    calc S * ρ ^ 4 ≤ 2 * C₁ * E * (ρ ^ 4)⁻¹ * ρ ^ 4 := by gcongr
      _ = 2 * C₁ * E := inv_mul_cancel_right₀ (by positivity) _
  have hmin : 0 < min δ η := lt_min hδ hη
  rcases le_or_gt (min δ η ^ 2 * √S) η with hsmall | hbig
  · have h := absorb _ hmin (min_le_right _ _) (min_le_left _ _) hsmall
    rcases le_total δ η with hle | hle
    · rw [min_eq_left hle] at h
      calc δ ^ 4 * S = S * δ ^ 4 := mul_comm _ _
        _ ≤ 2 * C₁ * E := h
        _ = 2 * C₁ * 1 * E * 1 := by ring
        _ ≤ 2 * C₁ * (1 + (η ^ 4)⁻¹) * E * (1 + δ ^ 4) := by
          have h1 : (0 : ℝ) ≤ (η ^ 4)⁻¹ := by positivity
          have h2 : (0 : ℝ) ≤ δ ^ 4 := by positivity
          gcongr <;> linarith
    · rw [min_eq_right hle] at h
      calc δ ^ 4 * S = δ ^ 4 * (η ^ 4)⁻¹ * (S * η ^ 4) := by field_simp
        _ ≤ δ ^ 4 * (η ^ 4)⁻¹ * (2 * C₁ * E) := by gcongr
        _ = 2 * C₁ * (η ^ 4)⁻¹ * E * δ ^ 4 := by ring
        _ ≤ 2 * C₁ * (1 + (η ^ 4)⁻¹) * E * (1 + δ ^ 4) := by gcongr <;> linarith
  · exfalso
    set σ := √√S with hσ
    have hσ0 : 0 < σ := by positivity
    have hσ2 : σ ^ 2 = √S := Real.sq_sqrt (Real.sqrt_nonneg S)
    have hσ4 : σ ^ 4 = S := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ2, Real.sq_sqrt hS.le]
    have hρ : η / σ ≤ min δ η := by
      rw [div_le_iff₀ hσ0]
      refine (sq_le_sq₀ hη.le (by positivity)).1 ?_
      rw [mul_pow, hσ2]
      exact (le_trans (by nlinarith) hbig.le)
    have h := absorb (η / σ) (by positivity) (hρ.trans (min_le_right _ _))
      (hρ.trans (min_le_left _ _)) (by
        rw [← hσ2, ← mul_pow, div_mul_cancel₀ _ hσ0.ne']
        nlinarith)
    rw [← hσ4, ← mul_pow, mul_div_cancel₀ _ hσ0.ne'] at h
    have h' : E * (4 * C₁) ≤ η ^ 4 := (le_div_iff₀ (by positivity)).1 hEε
    have : 0 < η ^ 4 := by positivity
    linarith

/-- **The selection argument.**  A mean value inequality whose errors are suprema over nearby
slices and a small energy bound `u` on the half of the strip, linearly in the energy. -/
theorem exists_forall_le_of_mean_value {C₁ ρ₀ : ℝ} (hC : 0 < C₁) (hρ₀ : 0 < ρ₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u : ℝ → M → ℝ, Continuous (fun p : ℝ × M => u p.1 p.2) →
      (∀ t x, 0 ≤ u t x) → ∀ t₀ r E : ℝ, 0 < r → 0 ≤ E → E ≤ ε →
      (∀ t ρ B, 0 < ρ → ρ ≤ ρ₀ → |t - t₀| + ρ ≤ r → (∀ s y, |s - t| ≤ ρ → u s y ≤ B) →
        ∀ x, u t x ≤ C₁ * ((ρ ^ 4)⁻¹ * E + ρ * B + ρ ^ 2 * (1 + √B) * B)) →
      ∀ t x, |t - t₀| ≤ r / 2 → u t x ≤ C * E * ((r ^ 4)⁻¹ + 1) := by
  obtain ⟨ε, C, hε, hC0, hone⟩ := exists_pow_four_mul_le hC hρ₀
  refine ⟨ε, 256 * C, hε, by positivity, fun u hu hpos t₀ r E hr hE hEε hmv t x ht => ?_⟩
  have hx : (t₀, x) ∈ Icc (t₀ - r) (t₀ + r) ×ˢ (univ : Set M) :=
    mk_mem_prod ⟨by linarith, by linarith⟩ (mem_univ x)
  have hK : IsCompact (Icc (t₀ - r) (t₀ + r) ×ˢ (univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  have hf : Continuous fun p : ℝ × M => (r - |p.1 - t₀|) ^ 4 * u p.1 p.2 :=
    ((continuous_const.sub (continuous_fst.sub continuous_const).abs).pow 4).mul hu
  obtain ⟨⟨t', x'⟩, hmem, hmax⟩ := hK.exists_isMaxOn ⟨_, hx⟩ hf.continuousOn
  have hF : ∀ s y, |s - t₀| ≤ r → (r - |s - t₀|) ^ 4 * u s y ≤ (r - |t' - t₀|) ^ 4 * u t' x' := by
    intro s y hs
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    have hsy : (s, y) ∈ Icc (t₀ - r) (t₀ + r) ×ˢ (univ : Set M) :=
      mk_mem_prod ⟨by linarith, by linarith⟩ (mem_univ y)
    exact isMaxOn_iff.1 hmax (s, y) hsy
  have hfst : |t' - t₀| ≤ r := by
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_prod.1 hmem
    exact abs_le.2 ⟨by linarith, by linarith⟩
  suffices hbound : (r - |t' - t₀|) ^ 4 * u t' x' ≤ 16 * C * E * (1 + r ^ 4) by
    have h1 : (r / 2) ^ 4 * u t x ≤ (r - |t - t₀|) ^ 4 * u t x := by
      gcongr
      · exact hpos t x
      · linarith
    have h2 := h1.trans ((hF t x (by linarith)).trans hbound)
    calc u t x = 16 * (r ^ 4)⁻¹ * ((r / 2) ^ 4 * u t x) := by field_simp; ring
      _ ≤ 16 * (r ^ 4)⁻¹ * (16 * C * E * (1 + r ^ 4)) := by gcongr
      _ = 256 * C * E * ((r ^ 4)⁻¹ + 1) := by field_simp; ring
  rcases (sub_nonneg.2 hfst).eq_or_lt with h0 | hgap
  · rw [← h0]
    have : (0 : ℝ) ≤ 16 * C * E * (1 + r ^ 4) := by positivity
    simpa using this
  rcases (hpos t' x').eq_or_lt with hS | hS
  · rw [← hS, mul_zero]
    positivity
  set δ := (r - |t' - t₀|) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have h := hone (u t' x') E δ hS hδ0 hE hEε fun ρ hρ hρ₀' hρδ =>
    hmv t' ρ (16 * u t' x') hρ hρ₀' (by linarith) (fun s y hs => by
      have htri : |s - t₀| ≤ |s - t'| + |t' - t₀| := abs_sub_le _ _ _
      have hle : δ ≤ r - |s - t₀| := by linarith
      have h3 : δ ^ 4 * u s y ≤ δ ^ 4 * (16 * u t' x') := by
        calc δ ^ 4 * u s y ≤ (r - |s - t₀|) ^ 4 * u s y := by
              gcongr
              exact hpos s y
          _ ≤ (r - |t' - t₀|) ^ 4 * u t' x' := hF s y (by linarith)
          _ = δ ^ 4 * (16 * u t' x') := by rw [hδ]; ring
      exact le_of_mul_le_mul_left h3 (by positivity)) x'
  have hδr : δ ≤ r := by linarith [abs_nonneg (t' - t₀)]
  calc (r - |t' - t₀|) ^ 4 * u t' x' = 16 * (δ ^ 4 * u t' x') := by rw [hδ]; ring
    _ ≤ 16 * (C * E * (1 + δ ^ 4)) := by gcongr
    _ ≤ 16 * (C * E * (1 + r ^ 4)) := by gcongr
    _ = 16 * C * E * (1 + r ^ 4) := by ring

/-- **Small energy on a strip bounds the density on the half strip.**  The mean value inequality
is taken with the integral over the slab itself as energy. -/
theorem exists_forall_le_of_integral_le [MeasurableSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] {C₁ ρ₀ : ℝ} (hC : 0 < C₁) (hρ₀ : 0 < ρ₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ u : ℝ → M → ℝ, Continuous (fun p : ℝ × M => u p.1 p.2) →
      (∀ t x, 0 ≤ u t x) → ∀ t₀ r : ℝ, 0 < r →
      (∀ t ρ B, 0 < ρ → ρ ≤ ρ₀ → |t - t₀| + ρ ≤ r → (∀ s y, |s - t| ≤ ρ → u s y ≤ B) → ∀ x,
        u t x ≤ C₁ * ((ρ ^ 4)⁻¹ * (∫ s in (t - ρ)..(t + ρ), ∫ y, u s y ∂μ) + ρ * B +
          ρ ^ 2 * (1 + √B) * B)) →
      (∫ s in (t₀ - r)..(t₀ + r), ∫ y, u s y ∂μ) ≤ ε →
        ∀ t x, |t - t₀| ≤ r / 2 →
          u t x ≤ C * (∫ s in (t₀ - r)..(t₀ + r), ∫ y, u s y ∂μ) * ((r ^ 4)⁻¹ + 1) := by
  obtain ⟨ε, C, hε, hC0, hsel⟩ := exists_forall_le_of_mean_value (M := M) hC hρ₀
  refine ⟨ε, C, hε, hC0, fun u hu hpos t₀ r hr hmv hle => ?_⟩
  have hslice : Continuous fun s => ∫ y, u s y ∂μ := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (f := u) hu isCompact_univ
    simpa using this
  have hnn : ∀ s, 0 ≤ ∫ y, u s y ∂μ := fun s => integral_nonneg (hpos s)
  refine hsel u hu hpos t₀ r _ hr (intervalIntegral.integral_nonneg (by linarith) fun s _ => hnn s)
    hle fun t ρ B hρ hρ₀' hin hB x => (hmv t ρ B hρ hρ₀' hin hB x).trans ?_
  obtain ⟨hl, hr'⟩ := abs_le.1 (le_sub_iff_add_le.2 hin)
  gcongr
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall hnn) (hslice.intervalIntegrable _ _)

end FarTopology.InstantonClosed
