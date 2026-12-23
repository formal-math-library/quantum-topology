/-
Compactly supported maps of the plane approximated by smooth maps together with their derivatives.
-/
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximable pairs

`Riemannian.Width.IsApproximable p f f' L` says that `f` is continuous and that smooth maps
supported in the compact set `L` tend to it uniformly, their derivatives tending to `f'` in the
mean of the power `p`.  Such pairs serve as test functions of weak equations; they are closed
under differences, bilinear products and translations.

## Main results

* `Riemannian.Width.IsApproximable.sub`, `bilin`, `translate`, `mono`.
* `Riemannian.Width.isApproximable_of_contDiff`: smooth maps of compact support.
* `Riemannian.Width.isApproximable_of_weak`: maps with a weak derivative of finite power `p`.
-/

open Complex MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped ContDiff Topology ENNReal Convolution

noncomputable section

namespace Riemannian.Width

variable {F F' G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The power of a sum is at most a multiple of the sum of the powers. -/
theorem add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ _ := by gcongr; simpa using Real.rpow_nonneg ha p
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ _ := by gcongr; simpa using Real.rpow_nonneg hb p

omit [NormedSpace ℝ F] in
/-- A map whose norm is at most a sum of two has an integrable power if they have. -/
theorem integrable_rpow_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 0 ≤ p) {w : α → F} {a b : α → ℝ} (hw : AEStronglyMeasurable w μ) (ha0 : ∀ x, 0 ≤ a x)
    (hb0 : ∀ x, 0 ≤ b x) (hle : ∀ x, ‖w x‖ ≤ a x + b x) (ha : Integrable (fun x => a x ^ p) μ)
    (hb : Integrable (fun x => b x ^ p) μ) : Integrable (fun x => ‖w x‖ ^ p) μ := by
  refine ((ha.add hb).const_mul (2 ^ p)).mono'
    ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable hw.norm) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact (Real.rpow_le_rpow (norm_nonneg _) (hle x) hp).trans
    (add_rpow_le_two_rpow (ha0 x) (hb0 x) hp)

/-- Smooth maps supported in the compact set `L` tend to `f` uniformly, their derivatives to
`f'` in the mean of the power `p`. -/
structure IsApproximable (p : ℝ) (f : ℂ → F) (f' : ℂ → ℂ →L[ℝ] F) (L : Set ℂ) : Prop where
  /-- The supports lie in a compact set. -/
  isCompact : IsCompact L
  /-- The map is continuous. -/
  continuous : Continuous f
  /-- The derivative is measurable. -/
  measurable : AEStronglyMeasurable f' volume
  /-- The power of the derivative is integrable. -/
  integrable : Integrable fun z => ‖f' z‖ ^ p
  /-- The approximating sequence. -/
  exists_seq : ∃ s : ℕ → ℂ → F, (∀ n, ContDiff ℝ ∞ (s n)) ∧ (∀ n, tsupport (s n) ⊆ L) ∧
    TendstoUniformly s f atTop ∧
    Tendsto (fun n => ∫ z, ‖fderiv ℝ (s n) z - f' z‖ ^ p) atTop (𝓝 0)

variable {p : ℝ} {f : ℂ → F} {f' : ℂ → ℂ →L[ℝ] F} {L : Set ℂ}

/-- The power of the derivative of a smooth map of compact support is integrable. -/
theorem integrable_norm_fderiv_rpow (hp : 0 < p) {s : ℂ → F} (hs : ContDiff ℝ ∞ s)
    (hsc : HasCompactSupport s) : Integrable fun z => ‖fderiv ℝ s z‖ ^ p := by
  refine ((hs.continuous_fderiv (by simp)).norm.rpow_const fun _ => Or.inr hp.le)
    |>.integrable_of_hasCompactSupport ?_
  exact (hsc.fderiv ℝ).comp_left (g := fun w : ℂ →L[ℝ] F => ‖w‖ ^ p) (by simp [hp.ne'])

namespace IsApproximable

/-- The distance of the derivative to that of a smooth map is integrable. -/
theorem integrable_sub (h : IsApproximable p f f' L) (hp : 0 < p) {s : ℂ → F}
    (hs : ContDiff ℝ ∞ s) (hsc : HasCompactSupport s) :
    Integrable fun z => ‖fderiv ℝ s z - f' z‖ ^ p :=
  integrable_rpow_of_norm_le hp.le ((hs.continuous_fderiv (by simp)).aestronglyMeasurable.sub
    h.measurable) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
    (integrable_norm_fderiv_rpow hp hs hsc) h.integrable

/-- The map vanishes outside `L`. -/
theorem eq_zero (h : IsApproximable p f f' L) {z : ℂ} (hz : z ∉ L) : f z = 0 := by
  obtain ⟨s, -, hsL, hu, -⟩ := h.exists_seq
  refine tendsto_nhds_unique (hu.tendsto_at z) ?_
  simp [fun n => image_eq_zero_of_notMem_tsupport fun hm => hz (hsL n hm)]

/-- The support is compact. -/
theorem hasCompactSupport (h : IsApproximable p f f' L) : HasCompactSupport f :=
  HasCompactSupport.intro h.isCompact fun _ hz => h.eq_zero hz

/-- The derivative vanishes almost everywhere outside `L`. -/
theorem ae_eq_zero (h : IsApproximable p f f' L) (hp : 0 < p) :
    ∀ᵐ z, z ∉ L → f' z = 0 := by
  obtain ⟨s, hs, hsL, -, hd⟩ := h.exists_seq
  have hle : ∀ n, ∫ z in Lᶜ, ‖f' z‖ ^ p ≤ ∫ z, ‖fderiv ℝ (s n) z - f' z‖ ^ p := fun n => by
    have hi := h.integrable_sub hp (hs n) (h.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (hsL n))
    refine le_trans (le_of_eq (setIntegral_congr_fun h.isCompact.isClosed.measurableSet.compl
      fun z hz => ?_)) (setIntegral_le_integral hi (.of_forall fun _ => by positivity))
    show _ = ‖fderiv ℝ (s n) z - f' z‖ ^ p
    rw [fderiv_of_notMem_tsupport ℝ fun hm => hz (hsL n hm), zero_sub, norm_neg]
  have h0 : ∫ z in Lᶜ, ‖f' z‖ ^ p = 0 :=
    le_antisymm (ge_of_tendsto' hd hle) (integral_nonneg fun _ => by positivity)
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => by positivity)
    h.integrable.integrableOn).1 h0
  filter_upwards [(ae_restrict_iff' h.isCompact.isClosed.measurableSet.compl).1 h1] with z hz hzL
  simpa [Real.rpow_eq_zero (norm_nonneg _) hp.ne'] using hz hzL

/-- A larger compact set serves as well. -/
theorem mono (h : IsApproximable p f f' L) {L' : Set ℂ} (hL' : IsCompact L') (hLL' : L ⊆ L') :
    IsApproximable p f f' L' :=
  ⟨hL', h.continuous, h.measurable, h.integrable,
    let ⟨s, hs, hsL, hu, hd⟩ := h.exists_seq
    ⟨s, hs, fun n => (hsL n).trans hLL', hu, hd⟩⟩

/-- Translated pairs. -/
theorem translate (h : IsApproximable p f f' L) (a : ℂ) :
    IsApproximable p (fun z => f (z + a)) (fun z => f' (z + a)) ((fun z => z + a) ⁻¹' L) := by
  obtain ⟨s, hs, hsL, hu, hd⟩ := h.exists_seq
  refine ⟨(Homeomorph.addRight a).isCompact_preimage.2 h.isCompact,
    h.continuous.comp (continuous_add_const a),
    h.measurable.comp_measurePreserving (measurePreserving_add_right volume a),
    h.integrable.comp_add_right a, fun n z => s n (z + a),
    fun n => (hs n).comp (contDiff_id.add contDiff_const), fun n => ?_, hu.comp _, ?_⟩
  · exact (tsupport_comp_subset_preimage (g := s n) (Homeomorph.addRight a).continuous).trans
      (preimage_mono (hsL n))
  · refine hd.congr fun n => ?_
    rw [← integral_add_right_eq_self (fun z => ‖fderiv ℝ (s n) z - f' z‖ ^ p) a]
    simp [fderiv_comp_add_right]

/-- Differences. -/
theorem sub {g : ℂ → F} {g' : ℂ → ℂ →L[ℝ] F} {M : Set ℂ} (h : IsApproximable p f f' L)
    (hg : IsApproximable p g g' M) (hp : 0 < p) :
    IsApproximable p (fun z => f z - g z) (fun z => f' z - g' z) (L ∪ M) := by
  obtain ⟨s, hs, hsL, hu, hd⟩ := h.exists_seq
  obtain ⟨t, ht, htM, hv, he⟩ := hg.exists_seq
  refine ⟨h.isCompact.union hg.isCompact, h.continuous.sub hg.continuous,
    h.measurable.sub hg.measurable,
    integrable_rpow_of_norm_le hp.le (h.measurable.sub hg.measurable) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) h.integrable hg.integrable,
    fun n => s n - t n, fun n => (hs n).sub (ht n),
    fun n => (tsupport_sub _ _).trans (union_subset_union (hsL n) (htM n)), hu.sub hv, ?_⟩
  have hsc := fun n => h.isCompact.of_isClosed_subset (isClosed_tsupport _) (hsL n)
  have htc := fun n => hg.isCompact.of_isClosed_subset (isClosed_tsupport _) (htM n)
  refine squeeze_zero (fun n => integral_nonneg fun _ => by positivity) (fun n => ?_)
    (by simpa using (hd.add he).const_mul ((2 : ℝ) ^ p))
  rw [← integral_add (h.integrable_sub hp (hs n) (hsc n)) (hg.integrable_sub hp (ht n) (htc n)),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (((h.integrable_sub hp (hs n) (hsc n)).add (hg.integrable_sub hp (ht n) (htc n))).const_mul _)
    (.of_forall fun z => ?_)
  refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
    (add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) hp.le)
  rw [fderiv_sub ((hs n).differentiable (by simp) z) ((ht n).differentiable (by simp) z)]
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

/-- A bound of the map and, eventually, of the approximations. -/
theorem exists_bound (h : IsApproximable p f f' L) {s : ℕ → ℂ → F}
    (hu : TendstoUniformly s f atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z, ‖f z‖ ≤ C) ∧ ∀ᶠ n in atTop, ∀ z, ‖s n z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.hasCompactSupport.exists_bound_of_continuous h.continuous
  refine ⟨C + 1, by linarith [(norm_nonneg _).trans (hC 0)],
    fun z => (hC z).trans (by linarith), ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hu 1 one_pos] with n hn z
  have := hn z
  rw [dist_eq_norm] at this
  have h := norm_le_norm_add_norm_sub' (s n z) (f z)
  rw [norm_sub_rev] at this
  linarith [hC z]

end IsApproximable

/-- A smooth map of compact support is approximable by itself. -/
theorem isApproximable_of_contDiff (hp : 0 < p) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsApproximable p f (fderiv ℝ f) (tsupport f) :=
  ⟨hc, hf.continuous, (hf.continuous_fderiv (by simp)).aestronglyMeasurable,
    integrable_norm_fderiv_rpow hp hf hc, fun _ => f, fun _ => hf, fun _ => subset_rfl,
    tendstoUniformly_iff.2 fun e he => .of_forall fun _ z => by simpa using he,
    by simp [Real.zero_rpow hp.ne']⟩

/-- The derivative of a bilinear product. -/
abbrev bilinDeriv (β : F →L[ℝ] F' →L[ℝ] G) (f : ℂ → F) (f' : ℂ → ℂ →L[ℝ] F) (g : ℂ → F')
    (g' : ℂ → ℂ →L[ℝ] F') (z : ℂ) : ℂ →L[ℝ] G :=
  β.precompR ℂ (f z) (g' z) + β.precompL ℂ (f' z) (g z)

/-- The derivative of a product is bounded by the factors and their derivatives. -/
theorem norm_bilinDeriv_le (β : F →L[ℝ] F' →L[ℝ] G) (f : ℂ → F) (f' : ℂ → ℂ →L[ℝ] F)
    (g : ℂ → F') (g' : ℂ → ℂ →L[ℝ] F') (z : ℂ) :
    ‖bilinDeriv β f f' g g' z‖ ≤ ‖β‖ * (‖f z‖ * ‖g' z‖ + ‖f' z‖ * ‖g z‖) := by
  refine (norm_add_le _ _).trans ?_
  have h1 := (β.precompR ℂ).le_opNorm₂ (f z) (g' z)
  have h2 := (β.precompL ℂ).le_opNorm₂ (f' z) (g z)
  have h3 := norm_precompR_le (Eₗ := ℂ) β
  have h4 := norm_precompL_le (Eₗ := ℂ) β
  nlinarith [mul_nonneg (norm_nonneg (f z)) (norm_nonneg (g' z)),
    mul_nonneg (norm_nonneg (f' z)) (norm_nonneg (g z))]

/-- Bilinear products. -/
theorem IsApproximable.bilin (β : F →L[ℝ] F' →L[ℝ] G) {g : ℂ → F'} {g' : ℂ → ℂ →L[ℝ] F'}
    {M : Set ℂ} (h : IsApproximable p f f' L) (hg : IsApproximable p g g' M) (hp : 0 < p) :
    IsApproximable p (fun z => β (f z) (g z)) (bilinDeriv β f f' g g') L := by
  obtain ⟨s, hs, hsL, hu, hd⟩ := h.exists_seq
  obtain ⟨t, ht, htM, hv, he⟩ := hg.exists_seq
  obtain ⟨Cf, hCf0, hCf, hCs⟩ := h.exists_bound hu
  obtain ⟨Cg, hCg0, hCg, hCt⟩ := hg.exists_bound hv
  have hmeas : AEStronglyMeasurable (bilinDeriv β f f' g g') volume :=
    ((β.precompR ℂ).aestronglyMeasurable_comp₂ h.continuous.aestronglyMeasurable
      hg.measurable).add ((β.precompL ℂ).aestronglyMeasurable_comp₂ h.measurable
      hg.continuous.aestronglyMeasurable)
  have hint : ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B →
      Integrable fun z => (A * ‖g' z‖) ^ p + (B * ‖f' z‖) ^ p := fun A B hA hB => by
    simp only [Real.mul_rpow hA (norm_nonneg _), Real.mul_rpow hB (norm_nonneg _)]
    exact (hg.integrable.const_mul _).add (h.integrable.const_mul _)
  refine ⟨h.isCompact, (β.continuous₂.comp (h.continuous.prodMk hg.continuous)), hmeas, ?_,
    fun n z => β (s n z) (t n z), fun n => (β.contDiff.comp (hs n)).clm_apply (ht n),
    fun n => ?_, ?_, ?_⟩
  · refine (hint (‖β‖ * Cf) (‖β‖ * Cg) (by positivity) (by positivity)).const_mul ((2 : ℝ) ^ p)
      |>.mono' ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hmeas.norm)
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
      (add_rpow_le_two_rpow (by positivity) (by positivity) hp.le)
    refine (norm_bilinDeriv_le β f f' g g' z).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCf z) (norm_nonneg (g' z)))
        (norm_nonneg β),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCg z) (norm_nonneg (f' z)))
        (norm_nonneg β)]
  · refine closure_minimal (fun z hz => ?_) h.isCompact.isClosed
    by_contra hzL
    exact hz (by simp [image_eq_zero_of_notMem_tsupport fun hm => hzL (hsL n hm)])
  · refine Metric.tendstoUniformly_iff.2 fun e he0 => ?_
    have hb : 0 < ‖β‖ * (Cf + Cg) + 1 := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hu _ (div_pos he0 hb),
      Metric.tendstoUniformly_iff.1 hv _ (div_pos he0 hb), hCt] with n h1 h2 h3 z
    have e1 := (h1 z).le
    have e2 := (h2 z).le
    rw [dist_eq_norm] at e1 e2 ⊢
    set η := e / (‖β‖ * (Cf + Cg) + 1)
    have hη : η * (‖β‖ * (Cf + Cg) + 1) = e := div_mul_cancel₀ _ hb.ne'
    have hη0 : 0 < η := div_pos he0 hb
    calc ‖β (f z) (g z) - β (s n z) (t n z)‖
        = ‖β (f z) (g z - t n z) + β (f z - s n z) (t n z)‖ := by simp
      _ ≤ ‖β‖ * ‖f z‖ * ‖g z - t n z‖ + ‖β‖ * ‖f z - s n z‖ * ‖t n z‖ :=
          (norm_add_le _ _).trans (add_le_add (β.le_opNorm₂ _ _) (β.le_opNorm₂ _ _))
      _ ≤ ‖β‖ * Cf * η + ‖β‖ * η * Cg := by
          gcongr
          exacts [hCf z, h3 z]
      _ < e := by nlinarith
  · -- the derivatives
    set B := ‖β‖ * (Cf + Cg + 1)
    have hB : 0 ≤ B := by positivity
    have key : ∀ δ > 0, ∀ᶠ n in atTop, ∫ z, ‖fderiv ℝ (fun z => β (s n z) (t n z)) z -
        bilinDeriv β f f' g g' z‖ ^ p ≤
        (2 * 2) ^ p * B ^ p * ((∫ z, ‖fderiv ℝ (t n) z - g' z‖ ^ p) +
          (∫ z, ‖fderiv ℝ (s n) z - f' z‖ ^ p) +
          δ ^ p * ((∫ z, ‖g' z‖ ^ p) + ∫ z, ‖f' z‖ ^ p)) := by
      intro δ hδ
      filter_upwards [Metric.tendstoUniformly_iff.1 hu δ hδ, Metric.tendstoUniformly_iff.1 hv δ hδ,
        hCs, hCt] with n h1 h2 h3 h4
      have hI1 := hg.integrable_sub hp (ht n)
        (hg.isCompact.of_isClosed_subset (isClosed_tsupport _) (htM n))
      have hI2 := h.integrable_sub hp (hs n)
        (h.isCompact.of_isClosed_subset (isClosed_tsupport _) (hsL n))
      have hI3 : Integrable fun z => δ ^ p * (‖g' z‖ ^ p + ‖f' z‖ ^ p) :=
        (hg.integrable.add h.integrable).const_mul _
      calc ∫ z, ‖fderiv ℝ (fun z => β (s n z) (t n z)) z - bilinDeriv β f f' g g' z‖ ^ p
          ≤ ∫ z, (2 * 2) ^ p * B ^ p * ((‖fderiv ℝ (t n) z - g' z‖ ^ p +
              ‖fderiv ℝ (s n) z - f' z‖ ^ p) + δ ^ p * (‖g' z‖ ^ p + ‖f' z‖ ^ p)) := by
            refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
              (((hI1.add hI2).add hI3).const_mul _) (.of_forall fun z => ?_)
            beta_reduce
            rw [β.fderiv_of_bilinear ((hs n).differentiable (by simp) z)
              ((ht n).differentiable (by simp) z)]
            have e1 := (h1 z).le
            have e2 := (h2 z).le
            rw [dist_eq_norm, norm_sub_rev] at e1 e2
            set a := fderiv ℝ (s n) z
            set b := fderiv ℝ (t n) z
            have hsplit : (β.precompR ℂ (s n z) b + β.precompL ℂ a (t n z)) -
                bilinDeriv β f f' g g' z =
                (β.precompR ℂ (s n z) (b - g' z) + β.precompL ℂ (a - f' z) (t n z)) +
                (β.precompR ℂ (s n z - f z) (g' z) + β.precompL ℂ (f' z) (t n z - g z)) := by
              simp only [bilinDeriv, map_sub, sub_apply]
              abel
            have hR := norm_precompR_le (Eₗ := ℂ) β
            have hL' := norm_precompL_le (Eₗ := ℂ) β
            have hBs : ‖β‖ * ‖s n z‖ ≤ B :=
              mul_le_mul_of_nonneg_left (by linarith [h3 z]) (norm_nonneg β)
            have hBt : ‖β‖ * ‖t n z‖ ≤ B :=
              mul_le_mul_of_nonneg_left (by linarith [h4 z]) (norm_nonneg β)
            have hβB : ‖β‖ ≤ B := le_mul_of_one_le_right (norm_nonneg β) (by linarith)
            have hn1 : ‖β.precompR ℂ (s n z) (b - g' z)‖ ≤ B * ‖b - g' z‖ :=
              ((β.precompR ℂ).le_opNorm₂ _ _).trans (le_trans (by gcongr)
                (mul_le_mul_of_nonneg_right hBs (norm_nonneg _)))
            have hn2 : ‖β.precompL ℂ (a - f' z) (t n z)‖ ≤ B * ‖a - f' z‖ :=
              ((β.precompL ℂ).le_opNorm₂ _ _).trans (le_trans (by gcongr)
                ((mul_right_comm _ _ _).le.trans
                  (mul_le_mul_of_nonneg_right hBt (norm_nonneg _))))
            have hn3 : ‖β.precompR ℂ (s n z - f z) (g' z)‖ ≤ B * (δ * ‖g' z‖) :=
              ((β.precompR ℂ).le_opNorm₂ _ _).trans (le_trans (by gcongr)
                ((mul_assoc _ _ _).le.trans (mul_le_mul hβB (mul_le_mul_of_nonneg_right e1
                  (norm_nonneg _)) (by positivity) hB)))
            have hn4 : ‖β.precompL ℂ (f' z) (t n z - g z)‖ ≤ B * (δ * ‖f' z‖) :=
              ((β.precompL ℂ).le_opNorm₂ _ _).trans (le_trans (by gcongr)
                ((mul_assoc _ _ _).le.trans (mul_le_mul hβB
                  ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)))
                  (by positivity) hB)))
            rw [hsplit]
            refine (Real.rpow_le_rpow (norm_nonneg _)
              (norm_add_le_of_le (norm_add_le_of_le hn1 hn2) (norm_add_le_of_le hn3 hn4))
              hp.le).trans ?_
            refine (add_rpow_le_two_rpow (by positivity) (by positivity) hp.le).trans ?_
            refine (mul_le_mul_of_nonneg_left (add_le_add
              (add_rpow_le_two_rpow (by positivity) (by positivity) hp.le)
              (add_rpow_le_two_rpow (by positivity) (by positivity) hp.le))
              (by positivity)).trans (le_of_eq ?_)
            simp only [Real.mul_rpow hB (norm_nonneg _), Real.mul_rpow hB (mul_nonneg hδ.le
              (norm_nonneg _)), Real.mul_rpow hδ.le (norm_nonneg _),
              Real.mul_rpow (zero_le_two : (0 : ℝ) ≤ 2) zero_le_two]
            ring
        _ = _ := by
            have hI12 : Integrable fun z => ‖fderiv ℝ (t n) z - g' z‖ ^ p +
                ‖fderiv ℝ (s n) z - f' z‖ ^ p := hI1.add hI2
            rw [integral_const_mul, integral_add hI12 hI3, integral_add hI1 hI2,
              integral_const_mul, integral_add hg.integrable h.integrable]
    refine Metric.tendsto_nhds.2 fun e he0 => ?_
    set S := (∫ z, ‖g' z‖ ^ p) + ∫ z, ‖f' z‖ ^ p
    have hS : 0 ≤ S := by positivity
    set c := (2 * 2 : ℝ) ^ p * B ^ p
    have hc : 0 ≤ c := by positivity
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, c * (δ ^ p * S) < e / 2 := by
      have : Tendsto (fun δ : ℝ => c * (δ ^ p * S)) (𝓝[>] 0) (𝓝 0) := by
        have h0 := ((Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [Real.zero_rpow hp.ne'] using (h0.mul_const S).const_mul c
      obtain ⟨δ, h1, h2⟩ := ((this.eventually_lt_const (half_pos he0)).and
        self_mem_nhdsWithin).exists
      exact ⟨δ, h2, h1⟩
    have hlim : Tendsto (fun n => c * ((∫ z, ‖fderiv ℝ (t n) z - g' z‖ ^ p) +
        ∫ z, ‖fderiv ℝ (s n) z - f' z‖ ^ p)) atTop (𝓝 0) := by
      simpa using (he.add hd).const_mul c
    filter_upwards [key δ hδ0, hlim.eventually_lt_const (half_pos he0)] with n h1 h2
    rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    nlinarith

/-- The mollifications of a continuous map of compact support that has a weak derivative of
finite power `p` approximate it. -/
theorem isApproximable_of_weak [CompleteSpace F] (hp : 1 ≤ p) (hf : Continuous f)
    (hc : HasCompactSupport f) (hm : AEStronglyMeasurable f' volume)
    (hi : Integrable fun z => ‖f' z‖ ^ p)
    (hw : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ v, ∫ z, φ z • f' z v = -∫ z, fderiv ℝ φ z v • f z) :
    IsApproximable p f f' (cthickening 1 (tsupport f)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hmem : MemLp f' q volume := (integrable_norm_rpow_iff hm hq0 ENNReal.ofReal_ne_top).1
    (by rwa [hqr])
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
      by gcongr; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ1 : ∀ n, (φ n).rOut ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  set s := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hs : ∀ n, ContDiff ℝ ∞ (s n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hf.locallyIntegrable
  refine ⟨hc.isCompact.cthickening, hf, hm, hi, s, hs, fun n => ?_, ?_, ?_⟩
  · refine closure_minimal (fun z hz => ?_) isClosed_cthickening
    by_contra hzL
    refine hz (convolution_eq_right' (lsmul ℝ ℝ) (φ n).support_normed_eq.subset
      (fun y hy => ?_) |>.trans ?_)
    · have h0 : ∀ w, dist w z < (1 : ℝ) → f w = 0 := fun w hw =>
        image_eq_zero_of_notMem_tsupport fun hm => hzL
          (mem_cthickening_of_dist_le z w 1 _ hm (by rw [dist_comm]; linarith))
      rw [h0 y (lt_of_lt_of_le (mem_ball.1 hy) (by linarith [hφ1 n])),
        h0 z (by simp)]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hzL (self_subset_cthickening _ hm)]
  · refine Metric.tendstoUniformly_iff.2 fun e he => ?_
    obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuous_iff.1
      (hc.uniformContinuous_of_continuous hf) (e / 2) (half_pos he)
    filter_upwards [hφ.eventually_lt_const hη] with n hn z
    rw [dist_comm]
    exact lt_of_le_of_lt (ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable
      fun w hw => (hfη (lt_trans (mem_ball.1 hw) hn)).le) (half_lt_self he)
  · have hD : ∀ n z, fderiv ℝ (s n) z = ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f') z := by
      intro n z
      ext1 v
      have hv : MemLp (fun z => f' z v) q volume :=
        (ContinuousLinearMap.apply ℝ F v).comp_memLp' hmem
      rw [FloerAnalysis.LP.fderiv_convolution_eq_convolution_of_weak hf.locallyIntegrable
        (fun ψ h1 h2 => hw ψ h1 h2 v) (φ n).contDiff_normed (φ n).hasCompactSupport_normed z,
        convolution_def, convolution_def, ContinuousLinearMap.integral_apply]
      · simp
      · exact (φ n).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
          (φ n).continuous_normed (hmem.locallyIntegrable hq1) z
    have hconv := FloerAnalysis.LP.tendsto_eLpNorm_normed_convolution_sub hφ hq1
      ENNReal.ofReal_ne_top hmem
    have hmn : ∀ n, MemLp (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f') - f') q volume :=
      fun n => by
      refine ((MemLp.congr_norm ?_ ?_ (.of_forall fun z => congrArg norm (hD n z))).sub hmem)
      · exact ((hs n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
          ((HasCompactSupport.convolution (lsmul ℝ ℝ) (φ n).hasCompactSupport_normed hc).fderiv ℝ)
      · exact ((hs n).continuous_fderiv (by simp)).aestronglyMeasurable.congr
          (.of_forall fun z => hD n z)
    have hp' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv).rpow_const
      (p := p) (Or.inr hp0.le)
    rw [ENNReal.toReal_zero, Real.zero_rpow hp0.ne'] at hp'
    refine hp'.congr fun n => ?_
    simp only [Function.comp, MemLp.eLpNorm_eq_integral_rpow_norm hq0 ENNReal.ofReal_ne_top (hmn n),
      hqr]
    rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_inv_rpow
      (integral_nonneg fun _ => by positivity) hp0.ne']
    simp [hD]

end Riemannian.Width
