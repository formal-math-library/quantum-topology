/-
The length and the mass of approximate solutions along a surface, at its ends.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SpinorLength
import Canon.Lemmas.SeibergWitten.VortexEnd.SpinorMass
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse

/-!
# The length and the mass at the ends of a surface

Consider approximate solutions of the Seiberg-Witten equations along a surface. At late times their
length is nearly that of the vacuum where a section with the same zeros is not small. Their mass is
bounded off the zeros of the field.

## Main results

* `SeibergWitten.VortexEnd.StillSet.IsEndSection.exists_le_norm_sq`
* `SeibergWitten.VortexEnd.StillSet.IsEndSection.exists_integral_norm_le`
-/

open Filter Manifold MeasureTheory Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J}

/-- The vacuum is bounded. -/
private theorem StillSet.exists_norm_vacuum_le (N : StillSet he u J) :
    ∃ M, ∀ y ∈ N.core, ‖N.vacuum y‖ ≤ M :=
  N.isCompact_core.exists_bound_of_continuousOn fun y hy =>
    (N.eventually_vacuum.self_of_nhdsSet y hy).2.1.continuousAt.continuousWithinAt

variable [T2Space Y] [CompactSpace Y] {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {ι : Type*}
  [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]} {ς : ℝ}
  {G : Y → Fin 3 → ℝ} {s : Y → ℍ[ℝ]}
  (hς : ς = 1 ∨ ς = -1) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hs : N.IsEndSection v μ σ₀ ς G s) {f : ℂ → ℝ}
  (hf : IsProfile (1 / 2) f)

include hς hn hn1 h hs hf

/-- **The length of the start** of a surface at late times is nearly that of the vacuum where a
section with the same zeros is not small. -/
theorem StillSet.IsEndSection.exists_le_norm_sq :
    ∃ S₀ : ℝ, ∀ {S l r ε₀ ε ε' K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε' σ₀ σ → ε ≤ 1 → ∀ η : ℝ, 0 < η → ∃ S₁ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
        ∀ A φ : ℝ → Y → ℍ[ℝ],
          IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r 1 ε₀ ε K f σ P B a a' A φ → ∀ t, S₁ ≤ t →
            ∀ y, η ≤ ‖s y‖ → ρ ^ 2 * √(G y ⬝ᵥ G y) ≤ ‖φ (ς * t) y‖ ^ 2 + η * ρ ^ 2 := by
  obtain ⟨S₀, h1⟩ := h.exists_le_norm_alphaPart hn hn1 one_half_pos hf
  obtain ⟨s₀, hs₀, hss₀⟩ := hs.exists_limit
  obtain ⟨L, hL⟩ := h.isSteady_length.exists_norm_le []
  obtain ⟨M, hM⟩ := N.exists_norm_vacuum_le
  obtain ⟨c, hc, hμ⟩ := h.exists_pos
  refine ⟨S₀, fun {S l r ε₀ ε ε' K σ P B} => ?_⟩
  intro Ω hS hl hr hσ hp hε η hη
  obtain ⟨η', hη'⟩ : ∃ η', η' = min (min (η / 2) 1) (η / (4 * (|L| + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η' := hη' ▸ by positivity
  obtain ⟨hη1, hη3⟩ := le_min_iff.1 hη'.le
  obtain ⟨hη1, hη2⟩ := le_min_iff.1 hη1
  rw [le_div_iff₀ (by positivity)] at hη3
  obtain ⟨ρ₀, h1⟩ := h1 (ε₀ := ε₀) (K := K) hS hl hr hσ hp hε η' hη0
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hs₀ _ (half_pos hη)).and
    (hs.eventually_abs_sub_le hς h (half_pos hη)))
  refine ⟨S₁, max ρ₀ (max 1 ((2 * |M| + 3) / η)), fun ρ hρ A φ hst t ht y hy => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ, hρ1, hρη⟩ := hρ
  rw [div_le_iff₀ hη] at hρη
  obtain ⟨h2, h3⟩ := hS₁ t ht
  have hy0 : s y ≠ 0 := norm_pos_iff.1 (hη.trans_le hy)
  by_cases hyN : y ∈ interior N.carrier
  · have hyc := (hs.exists_eq_smul_vacuum y (interior_subset hyN) hy0).1
    have h4 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans
      (hst.norm_sub_vacuum_le (ς * t) y hyc).2)
    rw [norm_smul, mul_one_div_cancel two_ne_zero, Real.sqrt_one, mul_one,
      Real.norm_of_nonneg (by linarith)] at h4
    rw [← hs.norm_vacuum_sq hn1 hyc, ← mul_pow]
    have h5 := mul_le_mul_of_nonneg_left ((hM y hyc).trans (le_abs_self M)) (by linarith : 0 ≤ ρ)
    nlinarith [norm_nonneg (φ (ς * t) y), norm_nonneg (N.vacuum y)]
  · obtain ⟨r, ⟨hr0, hr1⟩, hsy⟩ := hss₀ y hyN
    have h4 : η ≤ ‖s₀ y‖ := by
      rw [hsy, norm_smul, Real.norm_of_nonneg hr0] at hy
      exact hy.trans (mul_le_of_le_one_left (norm_nonneg _) hr1)
    have h5 := (norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.trans_lt (h2 y)).le
    have h6 := (h1 ρ hρ A φ hst (ς * t) y hyN (by linarith)).trans (by
      simpa using norm_alphaPart_sub_le (h.dotProduct_self _ y) (hn1 y) (φ := φ (ς * t) y) (ψ := 0)
        (by simp))
    have h7 := hc.le.trans (hμ (ς * t) y)
    rw [mul_one_div_cancel two_ne_zero, one_mul] at h6
    have h8 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h6 2
    rw [mul_pow, mul_pow, Real.sq_sqrt h7] at h8
    have h9 : μ (ς * t) y ≤ |L| := (le_abs_self _).trans ((hL _ y).trans (le_abs_self L))
    have h10 : √(G y ⬝ᵥ G y) ≤ (1 - η') ^ 2 * μ (ς * t) y + η := by
      nlinarith [mul_le_mul_of_nonneg_left h9 hη0.le, mul_nonneg (sq_nonneg η') h7,
        abs_le.1 (h3 y hyN)]
    linarith [mul_le_mul_of_nonneg_left h10 (sq_nonneg ρ)]

/-- **The mass of the start** of a surface at late times is bounded off the zeros of the field. -/
theorem StillSet.IsEndSection.exists_integral_norm_le [MeasurableSpace Y] [BorelSpace Y]
    {S l r ε₀ ε K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} (hr : ∀ i, 2 * r ≤ (T i).radius)
    (hσ : IsTransverseSection he u v σ) (hσs : IsSteady e σ) (hσ' : IsNormalSection he u v
      (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B)
    {τ : ℝ} (hτ : 0 < τ) (C : ℝ) : ∃ C' ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ A φ : ℝ → Y → ℍ[ℝ],
      IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r (C / ρ) ε₀ ε K f σ P B a a' A φ →
      ∀ t, ρ ^ τ ≤ t → ∫ y in (⋃ j, (N.chart j).toFun '' (N.chart j).region)ᶜ,
        ‖spinorVector (direction he u y) (φ (ς * t) y) - ρ ^ 2 • G y‖ ∂frameVolume e ≤ C' := by
  obtain ⟨C₁, ρ₁, h1⟩ := h.exists_integral_norm_le hn hn1 one_half_pos hf hr hσ hσs hσ' hτ C
    (ε₀ := ε₀) (ε := ε) (K := K)
  obtain ⟨d, hd, D, hD⟩ := hs.exists_norm_sub_le hς h
  obtain ⟨M, hM⟩ := N.exists_norm_vacuum_le
  have := isFiniteMeasure_frameVolume he
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = |D| + |C| * (2 * |M| + |C|) := ⟨_, rfl⟩
  obtain ⟨ρ₂, h2⟩ := eventually_atTop.1
    ((tendsto_pow_mul_exp_neg_mul_rpow hτ hd 2).eventually_le_const one_pos)
  refine ⟨C₁ + C₂ * (frameVolume e).real univ, max ρ₁ (max 1 ρ₂), fun ρ hρ A φ hst t ht => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ₁, hρ1, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hρ0.le τ).trans ht
  have h3 := h1 ρ hρ₁ A φ hst (ς * t) (by
    obtain rfl | rfl := hς <;> simpa [abs_of_nonneg ht0] using ht)
  set F : Y → ℝ := fun y => ‖spinorVector (direction he u y) (φ (ς * t) y) -
    (2 * (1 / 2) * ρ ^ 2 * μ (ς * t) y) • v (ς * t) y‖
  have hc : Continuous fun y : Y => (ς * t, y) := by fun_prop
  have hφ := hst.contMDiff_spinor.continuous.comp hc
  have hFc : Continuous F := ((continuous_pi fun k => (continuous_const.mul hφ).inner
    (hφ.mul (continuous_imQ.comp hn.continuous))).sub ((continuous_const.mul
      (h.isSteady_length.contMDiff.continuous.comp hc)).smul
        (h.isSteady_field.contMDiff.continuous.comp hc))).norm
  have hO : IsOpen (⋃ j, (N.chart j).toFun '' (N.chart j).region) := isOpen_iUnion fun j =>
    (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (N.chart j).isOpen_region
      (subset_closure.trans (N.chart j).closure_subset)
  have h4 (y : Y) (hy : y ∈ (⋃ j, (N.chart j).toFun '' (N.chart j).region)ᶜ) :
      ‖spinorVector (direction he u y) (φ (ς * t) y) - ρ ^ 2 • G y‖ ≤
        (interior N.carrier)ᶜ.indicator F y + C₂ := by
    by_cases hyN : y ∈ interior N.carrier
    · have hyc := interior_subset ((N.carrier_subset (interior_subset hyN)).resolve_right hy)
      rw [indicator_of_notMem (not_not_intro hyN), zero_add]
      refine (norm_spinorVector_sub_le (hn1 y) hρ1 (hst.norm_sub_vacuum_le (ς * t) y hyc).2
        (a := ρ ^ 2 • G y) (S := |M|) (E := 0) ?_ ?_).trans ?_
      · rw [norm_smul, mul_one_div_cancel two_ne_zero, Real.sqrt_one, mul_one,
          Real.norm_of_nonneg hρ0.le, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM y hyc).trans (le_abs_self M)) hρ0.le
      · have h5 := (N.eventually_vacuum.self_of_nhdsSet y hyc).2.2.2
        rw [hs.field_eq y (.inl hyc)] at h5
        rw [show imQ (ρ ^ 2 • G y) = ρ ^ 2 • imQ (G y) from map_smul imQCLM _ _, ← h5,
          Quaternion.star_smul, smul_mul_assoc, smul_mul_smul_comm, mul_one_div_cancel two_ne_zero,
          Real.sqrt_one, mul_one, ← sq, sub_self, norm_zero]
      · rw [hC₂]
        nlinarith [le_abs_self C, abs_nonneg M, sq_abs C, abs_nonneg D]
    · rw [indicator_of_mem hyN]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_right ?_ (F y))
      rw [mul_one_div_cancel two_ne_zero, one_mul, ← smul_smul, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (sq_nonneg ρ)]
      calc _ ≤ ρ ^ 2 * (|D| * Real.exp (-(d * ρ ^ τ))) := by
            refine mul_le_mul_of_nonneg_left ((hD t ht0 y hyN).trans ?_) (sq_nonneg ρ)
            gcongr
            exact le_abs_self D
        _ = |D| * (ρ ^ 2 * Real.exp (-(d * ρ ^ τ))) := by ring
        _ ≤ |D| := mul_le_of_le_one_right (abs_nonneg D) (h2 ρ hρ₂)
        _ ≤ C₂ := hC₂ ▸ le_add_of_nonneg_right (by positivity)
  have h5 : Integrable ((interior N.carrier)ᶜ.indicator F) (frameVolume e) :=
    (hFc.integrable_of_hasCompactSupport (.of_compactSpace _)).indicator
      isOpen_interior.measurableSet.compl
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (h5.add (integrable_const C₂)).integrableOn
    (ae_restrict_of_forall_mem hO.measurableSet.compl h4)).trans ?_
  refine (setIntegral_le_integral (h5.add (integrable_const C₂)) (.of_forall fun y => ?_)).trans ?_
  · exact add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) y) (hC₂ ▸ by positivity)
  · rw [integral_add' h5 (integrable_const C₂), integral_indicator
      isOpen_interior.measurableSet.compl, integral_const, smul_eq_mul, mul_comm _ C₂]
    exact add_le_add_left h3 _

end SeibergWitten.VortexEnd
