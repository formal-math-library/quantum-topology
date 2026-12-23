/-
Functions that are one where the cut-off functions of the zeros of a field fall.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleStillSet

/-!
# Where the cut-off functions fall

The zeros of a field in the handles are cut off by functions that fall slowly along the rays of the
handles. Near a ray such a function changes only where another one, with support in this part of the
ray, has the value one. Its slope is given by the scale of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.exists_contMDiff_flat`: functions in flat coordinates.
* `SeibergWitten.HeegaardPlug.IsRayChart.exists_fallFunction`: the function in this part of the ray.
-/

open Complex Filter Function Manifold Metric MonopoleFloer Set SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **A function in flat coordinates** that vanishes off a closed part of the region is a function
on the manifold. -/
theorem exists_contMDiff_flat {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F) {β : ℝ × ℂ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {K : Set (ℝ × ℂ)} (hK : IsClosed K) (hKZ : K ⊆ Z.region)
    (h0 : ∀ p ∉ K, β p = 0) : ∃ b : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b ∧
      tsupport b ⊆ Z.toFun '' K ∧ ∀ p ∈ Z.source, b (Z.toFun p) = β p := by
  classical
  have hf := Z.isFlatLine.isFlatRegion
  have hrs : Z.region ⊆ Z.source := subset_closure.trans Z.closure_subset
  set b : Y → ℝ := fun y =>
    if y ∈ Z.toFun '' Z.source then β (invFunOn Z.toFun Z.source y) else 0 with hb
  have hbZ (p : ℝ × ℂ) (hp : p ∈ Z.source) : b (Z.toFun p) = β p := by
    rw [hb]
    simp only [if_pos (mem_image_of_mem _ hp), Z.isFlatLine.injOn.leftInvOn_invFunOn hp]
  have hcl : IsClosed (Z.toFun '' K) :=
    ((Z.isCompact_closure.of_isClosed_subset hK (hKZ.trans subset_closure)).image_of_continuousOn
      (hf.contMDiffOn.continuousOn.mono (hKZ.trans hrs))).isClosed
  have hsupp : tsupport b ⊆ Z.toFun '' K := closure_minimal (fun y hy => by
    by_contra hyK
    refine hy ?_
    by_cases h : y ∈ Z.toFun '' Z.source
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hbZ p hp, h0 p fun h => hyK ⟨p, h, rfl⟩]
    · exact if_neg h) hcl
  refine ⟨b, contMDiff_of_tsupport fun y hy => ?_, hsupp, hbZ⟩
  obtain ⟨p, hp, rfl⟩ := hsupp hy
  have hps := hrs (hKZ hp)
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => β (invFunOn Z.toFun Z.source y))
    (hβ.contMDiff.contMDiffAt.comp _ (hf.contMDiffAt_invFunOn he Z.isFlatLine.injOn hps)) ?_
  filter_upwards [(hf.isOpen_image he hf.isOpen subset_rfl).mem_nhds ⟨p, hps, rfl⟩] with y hy
    using if_pos hy

/-- **A function where the cut-off function `b` falls**, on the part of the ray between `r₀` and
`l`. The slope of `b` is given by the scale `μ` of the handle. -/
theorem IsRayChart.exists_fallFunction {F : Y → Fin 3 → ℝ} {Z : FlatChart he u F} {w d : ℝ}
    {H : Handle w d} {φ : EuclideanSpace ℝ (Fin 3) → Y} {σ μ r₀ r₁ l η : ℝ}
    (h : IsRayChart Z φ H.speed σ μ l (1 / 8)) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hr₀ : 0 ≤ r₀)
    (hr : r₀ < r₁) (hrl : r₁ < l) (hk : H.speed r₁ = 1) {b : Y → ℝ}
    (hbs : tsupport b ⊆ Z.toFun '' Z.region)
    (hb1 : ∀ r ∈ Icc 0 r₁, ∀ᶠ y in 𝓝 (φ (spacePoint (r, 0))), b y = 1)
    (hslow : ∃ Λ > 0, ∃ c > 0, ∀ p ∈ Z.region, Z.toFun p ∈ tsupport b →
      |Z.length p.1| ≤ Λ * ‖Z.rate‖ ∧
        (‖p.2‖ < c → 0 < Z.length p.1 → ∀ i, |frameDeriv e i b (Z.toFun p)| ≤ η / Λ)) :
    ∃ ψ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ y, ψ y ∈ Icc 0 1) ∧
      tsupport ψ ⊆ Z.toFun '' rayBox σ μ r₀ l (1 / 8) ∧
      ∃ c > 0, ∀ p ∈ Z.region, Z.toFun p ∈ tsupport b → |Z.length p.1| ≤ 2 * μ * ‖Z.rate‖ ∧
        (‖p.2‖ < c → 0 < Z.length p.1 →
          ∀ i, |frameDeriv e i b (Z.toFun p)| ≤ η / (2 * μ) * ψ (Z.toFun p)) := by
  have hZ := h.region_eq
  have hf := Z.isFlatLine.isFlatRegion
  have hrs : Z.region ⊆ Z.source := subset_closure.trans Z.closure_subset
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr₁ : 0 < r₁ := hr₀.trans_lt hr
  have hrate : 2 * μ * ‖Z.rate‖ = 1 := by
    rw [h.rate_eq, norm_mul, norm_I, mul_one, norm_real, norm_neg, norm_div, Real.norm_eq_abs, hσ1,
      Real.norm_of_nonneg (by positivity)]
    field_simp
  have hlen (t : ℝ) : |Z.length t| ≤ 1 := by
    rw [h.length_eq]
    exact abs_le.2 ⟨by linarith [H.isRayProfile.length_le_one (-(σ * t / μ)),
      H.isRayProfile.odd (σ * t / μ)], H.isRayProfile.length_le_one _⟩
  -- the scale
  obtain ⟨Λ, hΛ, c₀, hc₀, hs⟩ := hslow
  have hray (r : ℝ) (hr : r ∈ Icc 0 r₁) : (σ * (μ * r), (0 : ℂ)) ∈ Z.region ∧
      Z.toFun (σ * (μ * r), 0) = φ (spacePoint (r, 0)) := by
    have h1 : σ * (σ * (μ * r)) = μ * r := by rw [← mul_assoc, hσσ, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hZ]
      exact ⟨by rw [h1]; constructor <;> nlinarith [hr.1, hr.2], by rw [norm_zero]; positivity⟩
    · have h2 : ((σ : ℂ) * (σ * (μ * r) : ℝ)) / μ = r := by
        rw [← ofReal_mul, h1, ← ofReal_div, mul_div_cancel_left₀ _ hμ.ne']
      rw [h.toFun_eq]
      simp only [zero_re, zero_im, ofReal_zero, zero_mul, add_zero, mul_zero, zero_div]
      rw [h2]
  obtain ⟨ht₁, h2⟩ := hray r₁ ⟨hr₁.le, le_rfl⟩
  have ht₁b : Z.toFun (σ * (μ * r₁), 0) ∈ tsupport b := subset_tsupport _ (by
    rw [mem_support, h2, (hb1 r₁ ⟨hr₁.le, le_rfl⟩).self_of_nhds]
    exact one_ne_zero)
  have hΛμ : 2 * μ ≤ Λ := by
    have h3 := (hs _ ht₁ ht₁b).1
    rw [h.length_eq, ← mul_assoc, hσσ, one_mul, mul_div_cancel_left₀ _ hμ.ne', hk, abs_one] at h3
    by_contra! h4
    have h5 : 0 < ‖Z.rate‖ := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
    nlinarith
  -- the support of `b`
  have hC : IsCompact (closure Z.region ∩ Z.toFun ⁻¹' tsupport b) :=
    Z.isCompact_closure.of_isClosed_subset ((hf.contMDiffOn.continuousOn.mono
      Z.closure_subset).preimage_isClosed_of_isClosed isClosed_closure (isClosed_tsupport b))
      inter_subset_left
  obtain ⟨q, hq, hqm⟩ := hC.exists_isMaxOn ⟨_, subset_closure ht₁, ht₁b⟩
    (f := fun p : ℝ × ℂ => σ * p.1 / μ) (by fun_prop)
  set l' := σ * q.1 / μ with hl'
  have hl'l : l' < l := by
    obtain ⟨q', hq', h3⟩ := hbs hq.2
    obtain rfl := Z.isFlatLine.injOn (hrs hq') (Z.closure_subset hq.1) h3
    rw [hZ] at hq'
    exact (div_lt_iff₀' hμ).2 hq'.1.2
  -- the function
  have hd₁ : 0 < r₁ - r₀ := sub_pos.2 hr
  have hd₂ : 0 < l - l' := sub_pos.2 hl'l
  set f : ℝ → ℝ := fun t => Real.smoothTransition (4 * (t - r₀) / (r₁ - r₀) - 1) *
    Real.smoothTransition (4 * (l - t) / (l - l') - 1)
  set G : ℝ → ℝ := fun t => Real.smoothTransition ((1 / 70 - t) * 315)
  have hfc : ContDiff ℝ ∞ f := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hG : ContDiff ℝ ∞ G := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ : ContDiff ℝ ∞ fun p : ℝ × ℂ => f (σ * p.1 / μ) * G (‖p.2‖ ^ 2 / μ ^ 2) :=
    (hfc.comp (by fun_prop)).mul (hG.comp ((contDiff_snd.norm_sq ℝ).div_const _))
  set K : Set (ℝ × ℂ) := {p | σ * p.1 / μ ∈ Icc (r₀ + (r₁ - r₀) / 4) (l - (l - l') / 4) ∧
    ‖p.2‖ ^ 2 / μ ^ 2 ≤ 1 / 70}
  have hlt {a c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) : a ^ 2 / μ ^ 2 < c ^ 2 ↔ a < μ * c := by
    rw [← div_pow, pow_lt_pow_iff_left₀ (by positivity) hc.le two_ne_zero, div_lt_iff₀' hμ]
  have hKb : K ⊆ rayBox σ μ r₀ l (1 / 8) := fun p hp =>
    ⟨⟨(lt_div_iff₀' hμ).1 (by linarith [hp.1.1]), (div_lt_iff₀' hμ).1 (by linarith [hp.1.2])⟩,
      (hlt (by norm_num) (norm_nonneg _)).1 (hp.2.trans_lt (by norm_num))⟩
  have hbZ : rayBox σ μ r₀ l (1 / 8) ⊆ Z.region := fun p hp => by
    rw [hZ]
    exact ⟨⟨by nlinarith [hp.1.1], hp.1.2⟩, hp.2⟩
  obtain ⟨ψ, hψ, hψs, hψZ⟩ := exists_contMDiff_flat Z hβ (K := K)
    ((isClosed_Icc.preimage (f := fun p : ℝ × ℂ => σ * p.1 / μ) (by fun_prop)).inter
      (isClosed_le (f := fun p : ℝ × ℂ => ‖p.2‖ ^ 2 / μ ^ 2) (by fun_prop) continuous_const))
    (hKb.trans hbZ) fun p hp => by
      by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
      refine hp ⟨⟨?_, ?_⟩, ?_⟩
      · by_contra! h5
        refine h3 (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hd₁).2 ?_)))
        linarith
      · by_contra! h5
        refine h4 (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hd₂).2 ?_)))
        linarith
      · by_contra! h5
        exact h2 (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hψI (y : Y) : ψ y ∈ Icc 0 1 := by
    by_cases h : y ∈ tsupport ψ
    · obtain ⟨p, hp, rfl⟩ := hψs h
      rw [hψZ p (hrs (hbZ (hKb hp)))]
      have h1 (t : ℝ) : Real.smoothTransition t ∈ Icc 0 1 :=
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
      exact ⟨mul_nonneg (mul_nonneg (h1 _).1 (h1 _).1) (h1 _).1,
        mul_le_one₀ (mul_le_one₀ (h1 _).2 (h1 _).1 (h1 _).2) (h1 _).1 (h1 _).2⟩
    · rw [image_eq_zero_of_notMem_tsupport h]
      exact ⟨le_rfl, zero_le_one⟩
  -- near the first part of the ray `b` is one
  have hO : IsOpen (Z.source ∩ Z.toFun ⁻¹' interior {y | b y = 1}) :=
    hf.contMDiffOn.continuousOn.isOpen_inter_preimage hf.isOpen isOpen_interior
  obtain ⟨c₁, hc₁, hthick⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r₁)).image
    (f := fun r : ℝ => ((σ * (μ * r), 0) : ℝ × ℂ)) (by fun_prop) |>.exists_thickening_subset_open hO
      (by
        rintro _ ⟨r, hr, rfl⟩
        refine ⟨hrs (hray r hr).1, mem_interior_iff_mem_nhds.2 ?_⟩
        rw [(hray r hr).2]
        exact hb1 r hr)
  refine ⟨ψ, hψ, hψI, hψs.trans (image_mono hKb), min (min c₀ c₁) (μ / 10), by positivity,
    fun p hp hpb => ⟨(hlen _).trans_eq hrate.symm, fun hp2 hp1 i => ?_⟩⟩
  have hpos : 0 < σ * p.1 / μ := by
    by_contra! h3
    rw [h.length_eq] at hp1
    exact (H.isRayProfile.length_nonpos h3).not_gt hp1
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hp2
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h3
  have h7 := (hs p hp hpb).2 h5 hp1 i
  have h8 : η / Λ ≤ η / (2 * μ) := by
    have h9 : 0 ≤ η := by
      by_contra! h9
      exact (div_neg_of_neg_of_pos h9 hΛ).not_ge ((abs_nonneg _).trans h7)
    gcongr
  by_cases h9 : σ * p.1 / μ ≤ r₁
  · have h10 : p ∈ thickening c₁ ((fun r : ℝ => ((σ * (μ * r), 0) : ℝ × ℂ)) '' Icc 0 r₁) := by
      refine mem_thickening_iff.2 ⟨_, ⟨σ * p.1 / μ, ⟨hpos.le, h9⟩, rfl⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ hμ.ne', ← mul_assoc, hσσ, one_mul]
      simpa [Prod.dist_eq] using h6
    have h11 : b =ᶠ[𝓝 (Z.toFun p)] fun _ => (1 : ℝ) := mem_interior_iff_mem_nhds.1 (hthick h10).2
    have h12 : frameDeriv e i b (Z.toFun p) = 0 :=
      (DFunLike.congr_fun h11.mfderiv_eq _).trans (FrameHodge.frameDeriv_constant (1 : ℝ) i _)
    rw [h12, abs_zero]
    exact mul_nonneg (((abs_nonneg _).trans h7).trans h8) (hψI _).1
  · have h10 : σ * p.1 / μ ≤ l' := hqm ⟨subset_closure hp, hpb⟩
    have h11 := (hlt (c := 1 / 10) (by norm_num) (norm_nonneg p.2)).2
      (h4.trans_eq (mul_one_div μ 10).symm)
    have h12 : ψ (Z.toFun p) = 1 := by
      rw [hψZ p (hrs hp)]
      simp only [f, G]
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
        Real.smoothTransition.one_of_one_le, mul_one, mul_one]
      · linarith
      · rw [le_sub_iff_add_le, le_div_iff₀ hd₂]
        linarith
      · rw [le_sub_iff_add_le, le_div_iff₀ hd₁]
        linarith
    rw [h12, mul_one]
    exact h7.trans h8

end SeibergWitten.HeegaardPlug
