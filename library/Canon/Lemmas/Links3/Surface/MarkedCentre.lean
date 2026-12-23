/-
Discs of charts with marked points at their centres.
-/
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Discs with marked centres

A disc of a chart with at most one marked point in it is the disc of another chart, in which the
marked point is the centre and no other marked point is seen.

## Main result

* `Published3.Links.QuasiFilling.exists_chart_notMem`
-/

open Set Metric Filter Topology

namespace Published3.Links.QuasiFilling

variable {B : Type*} [TopologicalSpace B]

/-- The plane is embedded as a slightly larger disc about the unit disc, which is kept. -/
theorem exists_squeeze_plane {r : ℝ} (hr : 1 < r) :
    ∃ σ : ℂ → ℂ, IsOpenEmbedding σ ∧ σ 0 = 0 ∧ range σ = ball 0 r ∧ ∀ z, ‖σ z‖ < 1 ↔ ‖z‖ < 1 := by
  have h0 : 0 < r ^ 2 - 1 := by nlinarith
  have hl : 0 < (√(r ^ 2 - 1))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 h0)
  have hl2 : ((√(r ^ 2 - 1))⁻¹) ^ 2 = (r ^ 2 - 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt h0.le]
  have hr0 : 0 < r := one_pos.trans hr
  set l := (√(r ^ 2 - 1))⁻¹
  let u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hu : IsOpenEmbedding u := u.isOpenEmbedding rfl
  refine ⟨fun z => r • u (l • z), (Homeomorph.smulOfNeZero r hr0.ne').isOpenEmbedding.comp
    (hu.comp (Homeomorph.smulOfNeZero l hl.ne').isOpenEmbedding), by simp [u], ?_, fun z => ?_⟩
  · have h1 : range (fun z => u (l • z)) = ball (0 : ℂ) 1 := by
      have h2 : range u = ball (0 : ℂ) 1 := by
        rw [← image_univ]
        exact u.image_source_eq_target
      rw [← h2]
      exact (Homeomorph.smulOfNeZero l hl.ne').surjective.range_comp u
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      have h2 : u (l • z) ∈ ball (0 : ℂ) 1 := h1 ▸ mem_range_self z
      rw [mem_ball_zero_iff] at h2 ⊢
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith
    · intro hw
      obtain ⟨z, hz⟩ : r⁻¹ • w ∈ range fun z => u (l • z) := by
        rw [h1, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0,
          inv_mul_lt_iff₀ hr0, mul_one]
        exact mem_ball_zero_iff.1 hw
      exact ⟨z, by simp only at hz ⊢; rw [hz, smul_inv_smul₀ hr0.ne']⟩
  · have hs : 0 < 1 + ‖l • z‖ ^ 2 := by positivity
    have hn : ‖r • u (l • z)‖ ^ 2 = r ^ 2 * (l ^ 2 * ‖z‖ ^ 2) / (1 + l ^ 2 * ‖z‖ ^ 2) := by
      have : u (l • z) = (√(1 + ‖l • z‖ ^ 2))⁻¹ • (l • z) := rfl
      rw [this, norm_smul, norm_smul, mul_pow, mul_pow, norm_inv, inv_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs.le, norm_smul, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have hd : 0 < 1 + l ^ 2 * ‖z‖ ^ 2 := by positivity
    rw [← sq_lt_one_iff₀ (norm_nonneg _), hn, div_lt_one hd, ← sq_lt_one_iff₀ (norm_nonneg z), hl2]
    have : r ^ 2 * ((r ^ 2 - 1)⁻¹ * ‖z‖ ^ 2) = (r ^ 2 - 1)⁻¹ * ‖z‖ ^ 2 + ‖z‖ ^ 2 := by
      field_simp
      ring
    rw [this]
    constructor <;> intro h <;> linarith

/-- **The centre of a disc moves to its marked point.**  A disc of a chart with at most one marked
point in it and none on its rim is the disc of a chart without marked points off its centre. -/
theorem exists_chart_notMem {D : ℂ → B} (hD : IsOpenEmbedding D) {C : Set B} (hC : C.Finite)
    (h1 : (D '' ball 0 1 ∩ C).Subsingleton) (h2 : Disjoint (D '' sphere 0 1) C) :
    ∃ g : ℂ → B, IsOpenEmbedding g ∧ g '' ball 0 1 = D '' ball 0 1 ∧ ∀ v, v ≠ 0 → g v ∉ C := by
  obtain ⟨p, hp, hpC⟩ : ∃ p ∈ ball (0 : ℂ) 1, ∀ q ∈ ball (0 : ℂ) 1, D q ∈ C → q = p := by
    by_cases h : ∃ p ∈ ball (0 : ℂ) 1, D p ∈ C
    · obtain ⟨p, hp, hpC⟩ := h
      exact ⟨p, hp, fun q hq hqC => hD.injective
        (h1 ⟨mem_image_of_mem D hq, hqC⟩ ⟨mem_image_of_mem D hp, hpC⟩)⟩
    · exact ⟨0, mem_ball_self one_pos, fun q hq hqC => (h ⟨q, hq, hqC⟩).elim⟩
  obtain ⟨T, hT, hTp⟩ := Jordan.exists_homeomorph_center (mem_ball_zero_iff.1 hp)
  have hTs : ∀ w, 1 ≤ ‖w‖ → T.symm w = w := fun w hw => T.symm_apply_eq.2 (hT w hw).symm
  have hTn : ∀ w, ‖T.symm w‖ < 1 ↔ ‖w‖ < 1 := fun w => by
    refine ⟨fun h => not_le.1 fun hw => ?_, fun h => not_le.1 fun hw => ?_⟩
    · rw [hTs w hw] at h
      exact hw.not_gt h
    · have := hT _ hw
      rw [T.apply_symm_apply] at this
      exact hw.not_gt (this ▸ h)
  have hE : ((D ∘ T.symm) ⁻¹' C).Finite :=
    hC.preimage (hD.injective.comp T.symm.injective).injOn
  have hE1 : ∀ z ∈ (D ∘ T.symm) ⁻¹' C, z ≠ 0 → 1 < ‖z‖ := by
    intro z hz hz0
    refine lt_of_le_of_ne (not_lt.1 fun h => hz0 ?_) fun h => ?_
    · rw [← hTp, ← hpC _ (mem_ball_zero_iff.2 ((hTn z).2 h)) hz, T.apply_symm_apply]
    · have hz' : D z ∈ C := by simpa [hTs z h.le] using hz
      exact disjoint_left.1 h2 (mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h.symm)) hz'
  obtain ⟨r, hr, hrE⟩ : ∃ r : ℝ, 1 < r ∧ ∀ z ∈ (D ∘ T.symm) ⁻¹' C, z ≠ 0 → r ≤ ‖z‖ := by
    have h : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ z ∈ (D ∘ T.symm) ⁻¹' C, z ≠ 0 → r ≤ ‖z‖ :=
      (eventually_all_finite hE).2 fun z hz => eventually_all.2 fun hz0 =>
        (eventually_le_nhds (hE1 z hz hz0)).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h).exists
  obtain ⟨σ, hσ, hσ0, hσr, hσn⟩ := exists_squeeze_plane hr
  refine ⟨D ∘ T.symm ∘ σ, hD.comp (T.symm.isOpenEmbedding.comp hσ), ?_, fun v hv hvC => ?_⟩
  · rw [image_comp]
    congr 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_ball_zero_iff.2 ((hTn _).2 ((hσn z).2 (mem_ball_zero_iff.1 hz)))
    · intro hw
      have hw' : ‖T w‖ < 1 := (hTn _).1 (by rwa [T.symm_apply_apply, ← mem_ball_zero_iff])
      obtain ⟨z, hz⟩ : T w ∈ range σ := hσr ▸ mem_ball_zero_iff.2 (hw'.trans hr)
      exact ⟨z, mem_ball_zero_iff.2 ((hσn z).1 (hz ▸ hw')), by
        rw [Function.comp_apply, hz, T.symm_apply_apply]⟩
  · have h3 := hrE (σ v) hvC fun h => hv (hσ.injective (h.trans hσ0.symm))
    exact h3.not_gt (mem_ball_zero_iff.1 (hσr ▸ mem_range_self v))

end Published3.Links.QuasiFilling
