/-
A normal section is replaced by another one near a closed set.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.JoinedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.PositiveMultiple
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules

/-!
# Patched normal sections

Normal sections that are positive multiples of one section, up to terms of second order, have the
same zeros and the same derivatives there. So such a section can be changed to another one near a
closed set.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.congr`: normal sections for fields that agree.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_patch`: the changed section.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Two vectors near a third one point to the same side. -/
private theorem sq_norm_div_le_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s a b : E} (ha : ‖a - s‖ ≤ ‖s‖ / 2) (hb : ‖b - s‖ ≤ ‖s‖ / 2) : ‖s‖ ^ 2 / 4 ≤ ⟪a, b⟫ := by
  have h1 := parallelogram_law_with_norm ℝ (a - s) (b - s)
  have h2 := norm_sub_norm_le ((2 : ℝ) • s) (-(a - s + (b - s)))
  have h3 : (2 : ℝ) • s - -(a - s + (b - s)) = a + b := by module
  rw [h3, norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two] at h2
  rw [sub_sub_sub_cancel_right] at h1
  have h4 := (norm_add_le (a - s) (b - s)).trans (add_le_add ha hb)
  have h5 := pow_le_pow_left₀ (by linarith [norm_nonneg s]) h2 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h7 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  nlinarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg (‖a - s + (b - s)‖ - ‖s‖)]

/-- Positive multiples of one section are positive multiples of each other, up to terms of second
order. -/
theorem IsPositiveMultiple.exists_le_inner {Y : Type*} {Ω : Set (ℝ × Y)} {c c₁ : ℝ}
    {σ₀ σ σ₁ : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c σ₀ σ)
    (h₁ : IsPositiveMultiple Ω c₁ σ₀ σ₁) : ∃ C d : ℝ, 0 < d ∧ ∀ p ∈ Ω,
      d * (‖σ p.1 p.2‖ ^ 2 + ‖σ₁ p.1 p.2‖ ^ 2) ≤ ⟪σ p.1 p.2, σ₁ p.1 p.2⟫ ∧
        ∃ f ∈ Icc d C, ‖σ p.1 p.2 - f • σ₁ p.1 p.2‖ ≤ C * ‖σ₁ p.1 p.2‖ ^ 2 := by
  obtain ⟨D, hD, hD'⟩ := h.exists_norm_le
  obtain ⟨D₁, hD₁, hD₁'⟩ := h₁.exists_norm_le
  obtain ⟨C, d, hd, h⟩ := h
  obtain ⟨C₁, d₁, hd₁, h₁⟩ := h₁
  refine ⟨max (|C| / d₁) ((|C| + |C| / d₁ * |C₁|) * D₁ ^ 2),
    min (d * d₁ / (4 * (D ^ 2 + D₁ ^ 2 + 1))) (d / (|C₁| + 1)), by positivity, fun p hp => ?_⟩
  obtain ⟨f, hf, hfC, h2, h3, -⟩ := h p hp
  obtain ⟨f₁, hf₁, hfC₁, h4, h5, -⟩ := h₁ p hp
  have hf0 : 0 < f := hd.trans_le hf
  have hf₁0 : 0 < f₁ := hd₁.trans_le hf₁
  have key {f : ℝ} {x s : ℍ[ℝ]} (hf : 0 < f) (h : ‖x - f • s‖ ≤ f / 2 * ‖s‖) :
      ‖f⁻¹ • x - s‖ ≤ ‖s‖ / 2 := by
    have h1 : f⁻¹ • x - s = f⁻¹ • (x - f • s) := by rw [smul_sub, inv_smul_smul₀ hf.ne']
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hf.le), inv_mul_le_iff₀ hf]
    linarith
  constructor
  · have h6 := sq_norm_div_le_inner (key hf0 h2) (key hf₁0 h4)
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
      le_inv_mul_iff₀ (by positivity)] at h6
    refine le_trans ?_ h6
    have h7 := pow_le_pow_left₀ (norm_nonneg _) (hD' p hp).2 2
    have h8 := pow_le_pow_left₀ (norm_nonneg _) (hD₁' p hp).2 2
    calc _ ≤ d * d₁ / (4 * (D ^ 2 + D₁ ^ 2 + 1)) *
            ((D * ‖σ₀ p.1 p.2‖) ^ 2 + (D₁ * ‖σ₀ p.1 p.2‖) ^ 2) :=
          mul_le_mul (min_le_left _ _) (add_le_add h7 h8) (by positivity) (by positivity)
      _ = d * d₁ * (‖σ₀ p.1 p.2‖ ^ 2 / 4) * ((D ^ 2 + D₁ ^ 2) / (D ^ 2 + D₁ ^ 2 + 1)) := by
          field_simp
      _ ≤ d * d₁ * (‖σ₀ p.1 p.2‖ ^ 2 / 4) := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
      _ ≤ _ := by gcongr
  · have h6 : f / f₁ ≤ |C| / d₁ := div_le_div₀ (abs_nonneg C) (hfC.trans (le_abs_self C)) hd₁ hf₁
    refine ⟨f / f₁, ⟨(min_le_right _ _).trans ?_, h6.trans (le_max_left _ _)⟩, ?_⟩
    · exact div_le_div₀ hf0.le hf hf₁0 ((hfC₁.trans (le_abs_self C₁)).trans (by linarith))
    have h7 : σ p.1 p.2 - (f / f₁) • σ₁ p.1 p.2 =
        σ p.1 p.2 - f • σ₀ p.1 p.2 - (f / f₁) • (σ₁ p.1 p.2 - f₁ • σ₀ p.1 p.2) := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hf₁0.ne']
      abel
    have h8 := pow_le_pow_left₀ (norm_nonneg _) (hD₁' p hp).1 2
    rw [h7]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ f / f₁)]
    calc _ ≤ |C| * ‖σ₀ p.1 p.2‖ ^ 2 + |C| / d₁ * (|C₁| * ‖σ₀ p.1 p.2‖ ^ 2) := by
          gcongr
          · exact h3.trans (by gcongr; exact le_abs_self C)
          · exact h5.trans (by gcongr; exact le_abs_self C₁)
      _ = (|C| + |C| / d₁ * |C₁|) * ‖σ₀ p.1 p.2‖ ^ 2 := by ring
      _ ≤ (|C| + |C| / d₁ * |C₁|) * (D₁ * ‖σ₁ p.1 p.2‖) ^ 2 := by gcongr
      _ = (|C| + |C| / d₁ * |C₁|) * D₁ ^ 2 * ‖σ₁ p.1 p.2‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v₁ : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {σ₀ σ P B σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]}

/-- Whether a section is normal depends on the fields near the points. -/
theorem IsNormalSection.congr (h : IsNormalSection he u v₁ Ω₁ σ₁ P₁ B₁) (hσ : HasBoundedDerivs e σ)
    (hP : HasBoundedDerivs e P) (hB : HasBoundedDerivs e B)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y)))
    (hΩ : ∀ p ∈ Ω, p ∈ Ω₁ ∧ v p.1 p.2 = v₁ p.1 p.2 ∧ P p.1 p.2 = P₁ p.1 p.2 ∧
      B p.1 p.2 = B₁ p.1 p.2 ∧ ∀ᶠ q in 𝓝 p, σ q.1 q.2 = σ₁ q.1 q.2) :
    IsNormalSection he u v Ω σ P B where
  contMDiff := hσ.contMDiff
  contMDiff_form := hP.contMDiff
  contMDiff_spinor := hB.contMDiff
  exists_norm_le l := by
    obtain ⟨C, hC⟩ := hσ.exists_norm_le l
    obtain ⟨C₁, hC₁⟩ := hP.exists_norm_le l
    obtain ⟨C₂, hC₂⟩ := hB.exists_norm_le l
    exact ⟨max C (max C₁ C₂), fun t y => ⟨(hC t y).trans (le_max_left _ _),
      (hC₁ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₂ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  imQ_mul := hσv
  imQ_mul_spinor := hBv
  exists_pathDirac_le := h.exists_pathDirac_le.imp fun C hC t y hy => by
    obtain ⟨h1, -, h2, h3, h4⟩ := hΩ _ hy
    have h5 : pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y =
        pathGradient e (fun s z => ‖σ₁ s z‖ ^ 2) t y := by
      rw [pathGradient, pathGradient, pathDeriv_congr (g := fun s z => ‖σ₁ s z‖ ^ 2)
        (h4.mono fun q hq => by rw [hq])]
    rw [pathDirac_congr h2 h4, h5, h3, h4.self_of_nhds]
    exact hC t y h1
  exists_normalVector_le := h.exists_normalVector_le.imp fun C hC t y hy w hw => by
    obtain ⟨h1, h2, -, -, h4⟩ := hΩ _ hy
    rw [normalVector, pathDeriv_congr h4, h4.self_of_nhds]
    exact hC t y h1 w (h2 ▸ hw)

variable [T2Space Y] [CompactSpace Y]

/-- **A normal section is changed** to another one near a closed set `K`, if both are positive
multiples of one section there. -/
theorem IsNormalSection.exists_patch (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsTransverseSection he u v σ)
    (hσn : IsNormalSection he u v Ω σ P B) (hs : ∀ j, IsSteady e (![σ, P, B] j)) {ε : ℝ}
    (hp : IsPositiveMultiple Ω ε σ₀ σ) (h₁ : IsNormalSection he u v₁ Ω₁ σ₁ P₁ B₁)
    (hs₁ : ∀ j, IsSteady e (![σ₁, P₁, B₁] j)) {K U : Set Y} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUΩ : ∀ t, ∀ y ∈ U, (t, y) ∈ Ω ∧ (t, y) ∈ Ω₁ ∧ v t y = v₁ t y)
    (hp₁ : IsPositiveMultiple {p | p.2 ∈ U} ε σ₀ σ₁) :
    ∃ σ' P' B' : ℝ → Y → ℍ[ℝ], IsTransverseSection he u v σ' ∧ IsNormalSection he u v Ω σ' P' B' ∧
      (∀ j, IsSteady e (![σ', P', B'] j)) ∧ IsPositiveMultiple Ω ε σ₀ σ' ∧
      (∀ᶠ y in 𝓝ˢ K, ∀ t, σ' t y = σ₁ t y ∧ P' t y = P₁ t y ∧ B' t y = B₁ t y) ∧
      ∀ t, ∀ y ∉ U, σ' t y = σ t y ∧ P' t y = P t y ∧ B' t y = B t y := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK.isCompact hU hKU
  obtain ⟨K₂, hK₂, hK₁₂, hK₂U⟩ := exists_compact_between hK₁ hU hK₁U
  obtain ⟨χ, hχ1, hχ0, hχ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hK hKK₁
  obtain ⟨ξ, hξ1, hξ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hK₁.isClosed hK₁₂
  have hχs : IsSteady e fun _ : ℝ => (χ : Y → ℝ) := .const he χ.contMDiff
  have hξs : IsSteady e fun _ : ℝ => (ξ : Y → ℝ) := .const he ξ.contMDiff
  have hξ1' {y : Y} (hy : y ∈ K₁) : ξ y = 1 :=
    (eventually_nhdsSet_iff_forall.1 hξ1 y hy).self_of_nhds
  -- the second section, off a neighbourhood of `K` changed to zero
  have h2 (j : Fin 3) : IsSteady e fun t y => ξ y • ![σ₁, P₁, B₁] j t y := hξs.smul he (hs₁ j)
  have h₂ : IsNormalSection he u v {p | p.2 ∈ K₁} (fun t y => ξ y • σ₁ t y)
      (fun t y => ξ y • P₁ t y) fun t y => ξ y • B₁ t y := by
    have h3 (t : ℝ) (y : Y) : ξ y = 0 ∨ v t y = v₁ t y := by
      by_cases hy : y ∈ U
      · exact .inr (hUΩ t y hy).2.2
      · exact .inl (hξ0 y fun h => hy (hK₂U h))
    refine h₁.congr (h2 0).1 (h2 1).1 (h2 2).1 (fun t y => ?_) (fun t y => ?_) fun p hp => ?_
    · rcases h3 t y with h3 | h3
      · simp [h3]
      · rw [mul_smul_comm, smul_mul_assoc, h3, h₁.imQ_mul]
    · rcases h3 t y with h3 | h3
      · simp [h3]
      · rw [mul_smul_comm, smul_mul_assoc, h3, h₁.imQ_mul_spinor, smul_neg]
    · obtain ⟨-, h4, h5⟩ := hUΩ p.1 p.2 (hK₁U hp)
      refine ⟨h4, h5, ?_, ?_, ?_⟩
      · rw [hξ1' hp, one_smul]
      · rw [hξ1' hp, one_smul]
      · filter_upwards [continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hξ1 p.2 hp)]
          with q hq
        rw [hq, one_smul]
  have hχt : (tsupport fun p : ℝ × Y => χ p.2) ⊆ {p | p.2 ∈ K₁} :=
    closure_minimal (fun p hp => by
      by_contra h
      exact hp (hχ0 p.2 h)) (hK₁.isClosed.preimage continuous_snd)
  have hχK {y : Y} (hy : χ y ≠ 0) : y ∈ K₁ := by
    by_contra h
    exact hy (hχ0 y h)
  obtain ⟨C, d, hd, hf⟩ := (hp.mono (Ω' := {p | p.2 ∈ U}) (fun p hp => (hUΩ p.1 p.2 hp).1) le_rfl
    fun _ _ => rfl).exists_le_inner hp₁
  -- both sections have the same zeros and derivatives
  have h0 (p : ℝ × Y) (hp : p ∈ tsupport fun p : ℝ × Y => χ p.2) (h0 : σ p.1 p.2 = 0) :
      ξ p.2 • σ₁ p.1 p.2 = 0 ∧ ∀ a,
        pathDeriv e (fun t y => ξ y • σ₁ t y) p.1 p.2 a = pathDeriv e σ p.1 p.2 a := by
    have hU' := hK₁U (hχt hp)
    have h3 : σ₁ p.1 p.2 = 0 := by
      obtain ⟨h3, -⟩ := hf p hU'
      rw [h0, inner_zero_left, norm_zero, zero_pow two_ne_zero, zero_add] at h3
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((nonpos_of_mul_nonpos_right h3 hd).antisymm (sq_nonneg _)))
    refine ⟨by rw [h3, smul_zero], fun a => (hσn.pathDeriv_eq h₂ hn hv.contMDiff (hUΩ p.1 p.2 hU').1
      (hχt hp) h0 (by rw [h3, smul_zero]) hd (C := C) ?_ a).symm⟩
    filter_upwards [continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hξ1 p.2 (hχt hp)),
      continuousAt_snd.eventually_mem (hU.mem_nhds hU')] with q hq hqU
    rw [hq, one_smul]
    exact (hf q hqU).2
  have h1 (j : Fin 6) : IsSteady e (![σ, P, B, fun t y => ξ y • σ₁ t y, fun t y => ξ y • P₁ t y,
      fun t y => ξ y • B₁ t y] j) := by
    fin_cases j
    exacts [hs 0, hs 1, hs 2, h2 0, h2 1, h2 2]
  obtain ⟨hσ', hσn'⟩ := IsNormalSection.joined hn hn1 hv hv1 hσ hσn h₂ h1 (χ := fun _ => χ) hχs
    (fun _ => hχ01) h0 hd fun t y hy => by
      rw [hξ1' (hχK hy), one_smul]
      exact le_trans (by gcongr; exact le_add_of_nonneg_right (sq_nonneg _))
        (hf (t, y) (hK₁U (hχK hy))).1
  have hp₂ : IsPositiveMultiple {p | p.2 ∈ K₁} ε σ₀ fun t y => ξ y • σ₁ t y := by
    obtain ⟨C, d, hd, h⟩ := hp₁
    exact ⟨C, d, hd, fun p hp => by simpa only [hξ1' hp, one_smul] using h p (hK₁U hp)⟩
  have h3 {x x₁ : ℝ → Y → ℍ[ℝ]} (hx : IsSteady e x) (hx₁ : IsSteady e x₁) :
      IsSteady e fun t y => x t y + χ y • (x₁ t y - x t y) :=
    hx.add he (hχs.smul he (hx₁.sub he hx))
  refine ⟨_, _, _, hσ', hσn'.mono fun p hp => ⟨fun _ => hp, hχK⟩, fun j => ?_,
    hp.add_smul_sub hp₂ (fun p => hχ01 p.2) fun p hp => hχ0 p.2 hp, ?_, fun t y hy => ?_⟩
  · fin_cases j
    exacts [h3 (hs 0) (h2 0), h3 (hs 1) (h2 1), h3 (hs 2) (h2 2)]
  · filter_upwards [hχ1, nhdsSet_mono (hKK₁.trans interior_subset) hξ1] with y hy hy' t
    simp [hy, hy']
  · simp [hχ0 y fun h => hy (hK₁U h)]

end SeibergWitten.VortexSurface
