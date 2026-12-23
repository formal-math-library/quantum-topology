/-
Injectivity of functions holomorphic in coordinates near the identity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.NearIdentity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Injectivity by the degree

A `C¹` map of the plane equal to the identity outside a compact set has degree one:
`∫ det DF · (α ⊗ β)(F) = ∫ α · ∫ β`.  A function holomorphic in coordinates has nonnegative
Jacobian and is open, so if it is close to the identity and takes a value twice, it covers a
small square about the value twice, and the integral is too large.

## Main statements

* `StableMappingClass.Moduli.integral_det_fderiv_mul`: the degree formula.
* `StableMappingClass.Moduli.IsHolomorphicInCoordinates.injOn_ball`: injectivity on the disc of
  radius one half.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The Jacobian in coordinates. -/
theorem det_fderiv_eq_re_mul_im (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det =
      (fderiv ℝ f z 1).re * (fderiv ℝ f z I).im - (fderiv ℝ f z I).re * (fderiv ℝ f z 1).im := by
  rw [det_fderiv, fderiv_apply_one_eq, fderiv_apply_I_eq]
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
  ring

/-- The derivative of a primitive composed with a real linear form of a map. -/
theorem fderiv_ofReal_primitive_comp {A α : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (α x) x)
    (L : ℂ →L[ℝ] ℝ) {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z) (v : ℂ) :
    fderiv ℝ (fun w => (A (L (G w)) : ℂ)) z v =
      ((α (L (G z)) * L (fderiv ℝ G z v) : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun w => (A (L (G w)) : ℂ))
      (ofRealCLM.comp (α (L (G z)) • L.comp (fderiv ℝ G z))) z :=
    ofRealCLM.hasFDerivAt.comp z
      ((hA (L (G z))).comp_hasFDerivAt z (L.hasFDerivAt.comp z hG.hasFDerivAt))
  rw [h.fderiv]
  simp

/-- The pairing of the differentials of a primitive of `α` at `Re G` and one of `β` at `Im G`. -/
theorem fderiv_primitive_pairing {A B α β : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (α x) x)
    (hB : ∀ x, HasDerivAt B (β x) x) {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    fderiv ℝ (fun w => (A (G w).re : ℂ)) z 1 * fderiv ℝ (fun w => (B (G w).im : ℂ)) z I -
        fderiv ℝ (fun w => (A (G w).re : ℂ)) z I * fderiv ℝ (fun w => (B (G w).im : ℂ)) z 1 =
      (((fderiv ℝ G z).det * (α (G z).re * β (G z).im) : ℝ) : ℂ) := by
  have ha := fderiv_ofReal_primitive_comp hA reCLM hG
  have hb := fderiv_ofReal_primitive_comp hB imCLM hG
  simp only [reCLM_apply, imCLM_apply] at ha hb
  rw [ha, ha, hb, hb, det_fderiv_eq_re_mul_im]
  push_cast
  ring

/-- Green's identity as a vanishing integral of the pairing of two differentials. -/
theorem integral_fderiv_pairing_eq_zero {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    (Integrable fun z => fderiv ℝ f z 1 * fderiv ℝ g z I - fderiv ℝ f z I * fderiv ℝ g z 1) ∧
      ∫ z, (fderiv ℝ f z 1 * fderiv ℝ g z I - fderiv ℝ f z I * fderiv ℝ g z 1) = 0 := by
  have hi : ∀ v w, Integrable fun z => fderiv ℝ f z w * fderiv ℝ g z v := fun v w =>
    integrable_mul_of_tsupport_subset isOpen_univ
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hgc.fderiv_apply ℝ v)
      (subset_univ _)
  refine ⟨(hi I 1).sub (hi 1 I), ?_⟩
  rw [integral_sub (hi I 1) (hi 1 I),
    integral_fderiv_mul_fderiv_comm isOpen_univ hf.contDiffOn hg hgc (subset_univ _), sub_self]

/-- **The degree formula.**  For a `C¹` map `F` equal to the identity outside a compact set,
`∫ det DF · α(Re F) β(Im F) = ∫ α · ∫ β`. -/
theorem integral_det_fderiv_mul {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport fun z => F z - z) {α β : ℝ → ℝ} (hα : Continuous α)
    (hαc : HasCompactSupport α) (hβ : Continuous β) (hβc : HasCompactSupport β) :
    (Integrable fun z => (fderiv ℝ F z).det * (α (F z).re * β (F z).im)) ∧
      ∫ z, (fderiv ℝ F z).det * (α (F z).re * β (F z).im) = (∫ x, α x) * ∫ y, β y := by
  set A : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, α t
  set B : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, β t
  have hA : ∀ x, HasDerivAt A (α x) x := fun x => (hα.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hB : ∀ x, HasDerivAt B (β x) x := fun x => (hβ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hA1 : ContDiff ℝ 1 A := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hA x).differentiableAt, by simpa only [funext fun x => (hA x).deriv] using hα⟩
  have hB1 : ContDiff ℝ 1 B := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x => (hB x).differentiableAt, by simpa only [funext fun x => (hB x).deriv] using hβ⟩
  have had : ∀ {G : ℂ → ℂ}, ContDiff ℝ 1 G → ContDiff ℝ 1 fun z => (A (G z).re : ℂ) := fun hG =>
    ofRealCLM.contDiff.comp (hA1.comp (reCLM.contDiff.comp hG))
  have hbd : ∀ {G : ℂ → ℂ}, ContDiff ℝ 1 G → ContDiff ℝ 1 fun z => (B (G z).im : ℂ) := fun hG =>
    ofRealCLM.contDiff.comp (hB1.comp (imCLM.contDiff.comp hG))
  -- supports
  obtain ⟨Rα, hRα⟩ := hαc.isBounded.subset_closedBall 0
  obtain ⟨Rβ, hRβ⟩ := hβc.isBounded.subset_closedBall 0
  have hbox : ∀ w : ℂ, α w.re * β w.im ≠ 0 → w ∈ closedBall (0 : ℂ) (Rα + Rβ) := fun w hw => by
    have h1 := hRα (subset_tsupport _ (left_ne_zero_of_mul hw))
    have h2 := hRβ (subset_tsupport _ (right_ne_zero_of_mul hw))
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1 h2
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_le_abs_re_add_abs_im w]
  have hJi : ∀ {G : ℂ → ℂ}, ContDiff ℝ 1 G → HasCompactSupport (fun z => G z - z) →
      Integrable fun z => (fderiv ℝ G z).det * (α (G z).re * β (G z).im) := fun {G} hG hGc => by
    have hd : ∀ v, Continuous fun z => fderiv ℝ G z v := fun v =>
      (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont : Continuous fun z => (fderiv ℝ G z).det * (α (G z).re * β (G z).im) := by
      simp only [det_fderiv_eq_re_mul_im]
      exact (((continuous_re.comp (hd 1)).mul (continuous_im.comp (hd I))).sub
        ((continuous_re.comp (hd I)).mul (continuous_im.comp (hd 1)))).mul
        ((hα.comp (continuous_re.comp hG.continuous)).mul
          (hβ.comp (continuous_im.comp hG.continuous)))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hGc.isCompact.union (isCompact_closedBall 0 (Rα + Rβ))) fun z hz => ?_)
    by_cases h : z ∈ tsupport fun z => G z - z
    · exact Or.inl h
    · refine Or.inr ?_
      have := hbox (G z) (right_ne_zero_of_mul hz)
      rwa [sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun w => G w - w) h)] at this
  have hid : HasCompactSupport fun z : ℂ => z - z := by
    simp only [sub_self]
    exact HasCompactSupport.zero
  have hi0 := hJi contDiff_id hid
  -- the differences from the case of the identity have compact support
  have hsupp : ∀ P : ℂ → ℂ, HasCompactSupport fun z => P (F z) - P z := fun P =>
    HasCompactSupport.of_support_subset_isCompact hFc fun z hz => by
      by_contra h
      exact hz (by simp [sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport
        (f := fun w => F w - w) h)])
  obtain ⟨i1, h1⟩ := integral_fderiv_pairing_eq_zero (had hF) ((hbd hF).sub (hbd contDiff_id))
    (hsupp fun w => (B w.im : ℂ))
  obtain ⟨i2, h2⟩ := integral_fderiv_pairing_eq_zero (hbd contDiff_id)
    ((had hF).sub (had contDiff_id)) (hsupp fun w => (A w.re : ℂ))
  have hpt : ∀ z, (((fderiv ℝ F z).det * (α (F z).re * β (F z).im) : ℝ) : ℂ) -
      (((fderiv ℝ id z).det * (α (id z : ℂ).re * β (id z : ℂ).im) : ℝ) : ℂ) =
      (fderiv ℝ (fun w => (A (F w).re : ℂ)) z 1 *
          fderiv ℝ (fun w => (B (F w).im : ℂ) - (B (id w : ℂ).im : ℂ)) z I -
        fderiv ℝ (fun w => (A (F w).re : ℂ)) z I *
          fderiv ℝ (fun w => (B (F w).im : ℂ) - (B (id w : ℂ).im : ℂ)) z 1) -
      (fderiv ℝ (fun w => (B (id w : ℂ).im : ℂ)) z 1 *
          fderiv ℝ (fun w => (A (F w).re : ℂ) - (A (id w : ℂ).re : ℂ)) z I -
        fderiv ℝ (fun w => (B (id w : ℂ).im : ℂ)) z I *
          fderiv ℝ (fun w => (A (F w).re : ℂ) - (A (id w : ℂ).re : ℂ)) z 1) := by
    intro z
    rw [← fderiv_primitive_pairing hA hB (hF.differentiable one_ne_zero z),
      ← fderiv_primitive_pairing hA hB (G := id) differentiableAt_id,
      fderiv_fun_sub ((hbd hF).differentiable one_ne_zero z)
        ((hbd contDiff_id).differentiable one_ne_zero z),
      fderiv_fun_sub ((had hF).differentiable one_ne_zero z)
        ((had contDiff_id).differentiable one_ne_zero z)]
    simp only [sub_apply]
    ring
  have hsub := (integral_congr_ae (μ := volume) (ae_of_all _ hpt)).trans
    ((integral_sub i1 i2).trans (by rw [h1, h2, sub_zero] : _ = (0 : ℂ)))
  rw [integral_sub (hJi hF hFc).ofReal hi0.ofReal, sub_eq_zero, integral_complex_ofReal,
    integral_complex_ofReal, ofReal_inj] at hsub
  refine ⟨hJi hF hFc, hsub.trans ?_⟩
  rw [← integral_prod_mul, ← Measure.volume_eq_prod,
    ← volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ContinuousLinearMap.det, measurableEquivRealProd_apply]

namespace IsHolomorphicInCoordinates

variable {F : ℂ → ℂ} {U : Set ℂ}

/-- **Injectivity**: a function holomorphic in coordinates and uniformly close to the identity
is injective on the disc of radius one half. -/
theorem injOn_ball (hF : IsHolomorphicInCoordinates F U) (hU : IsOpen U) (hc : IsPreconnected U)
    {δ : ℝ} (hδ : δ ≤ 1 / 200) (hsub : closedBall 0 (29 / 50) ⊆ U)
    (hnear : ∀ z ∈ closedBall (0 : ℂ) (29 / 50), ‖F z - z‖ ≤ δ) :
    InjOn F (ball 0 (1 / 2)) := by
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 29 / 50 → z ∈ closedBall (0 : ℂ) (29 / 50) := fun z hz =>
    mem_closedBall_zero_iff.2 hz
  have hne : ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y := by
    refine ⟨0, hsub (hmem 0 (by norm_num)), 1 / 4, hsub (hmem _ (by norm_num)), fun h => ?_⟩
    have h1 := hnear 0 (hmem 0 (by norm_num))
    have h2 := hnear (1 / 4) (hmem _ (by norm_num))
    rw [← h] at h2
    rw [sub_zero] at h1
    have h3 := norm_sub_norm_le (1 / 4 : ℂ) (F 0)
    rw [norm_sub_rev] at h3
    norm_num at h3
    linarith
  -- the map cut off
  let η : ContDiffBump (0 : ℂ) := ⟨14 / 25, 29 / 50, by norm_num, by norm_num⟩
  set G : ℂ → ℂ := fun z => z + (η z : ℂ) * (F z - z) with hG
  have hηsupp : ∀ z, z ∉ closedBall (0 : ℂ) (29 / 50) → η z = 0 := fun z hz =>
    η.zero_of_le_dist (le_of_lt (by simpa using hz))
  have hGc : HasCompactSupport fun z => G z - z :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (29 / 50)) fun z hz => by
      by_contra h
      exact hz (by simp [G, hηsupp z h])
  have hGd : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ closedBall (0 : ℂ) (29 / 50)
    · exact contDiffAt_id.add ((ofRealCLM.contDiff.contDiffAt.comp z η.contDiffAt).mul
        ((hF.contDiffOn.contDiffAt (hU.mem_nhds (hsub hz))).sub contDiffAt_id))
    · refine (contDiffAt_id (n := 1)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      simp [G, hηsupp w hw]
  have hGnear : ∀ z, ‖G z - z‖ ≤ max δ 0 := fun z => by
    by_cases hz : z ∈ closedBall (0 : ℂ) (29 / 50)
    · rw [hG, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg η.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) η.le_one).trans
        ((hnear z hz).trans (le_max_left _ _))
    · simp [G, hηsupp z hz]
  have hGF : ∀ z : ℂ, ‖z‖ < 14 / 25 → G =ᶠ[𝓝 z] F := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    have h1 : η w = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hw)
    simp [G, h1]
  have hball : ∀ z : ℂ, ‖z‖ < 14 / 25 → z ∈ U := fun z hz => hsub (hmem z (by linarith))
  intro p hp q hq hpq
  by_contra hne'
  rw [mem_ball_zero_iff] at hp hq
  set c := F p
  have hcn : ‖c‖ ≤ 1 / 2 + δ := by
    have := hnear p (hmem p (by linarith))
    have := norm_le_norm_add_norm_sub' (F p) p
    linarith
  -- disjoint neighbourhoods of the two preimages
  obtain ⟨Np, Nq, hNp, hNq, hpN, hqN, hdisj⟩ := t2_separation hne'
  set Mp := Np ∩ ball (0 : ℂ) (1 / 2)
  set Mq := Nq ∩ ball (0 : ℂ) (1 / 2)
  have hFp : F '' Mp ∈ 𝓝 c := hF.image_mem_nhds hU hc hne (hball p (by linarith))
    ((hNp.inter isOpen_ball).mem_nhds ⟨hpN, mem_ball_zero_iff.2 hp⟩)
  have hFq : F '' Mq ∈ 𝓝 c := hpq ▸ hF.image_mem_nhds hU hc hne (hball q (by linarith))
    ((hNq.inter isOpen_ball).mem_nhds ⟨hqN, mem_ball_zero_iff.2 hq⟩)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hFp hFq)
  set R := min (ρ / 2) (1 / 200)
  have hR : 0 < R := lt_min (by linarith) (by norm_num)
  let α : ContDiffBump c.re := ⟨4 / 5 * R, R, by linarith, by linarith⟩
  let β : ContDiffBump c.im := ⟨4 / 5 * R, R, by linarith, by linarith⟩
  obtain ⟨hi, hdeg⟩ := integral_det_fderiv_mul hGd hGc α.continuous α.hasCompactSupport
    β.continuous β.hasCompactSupport
  set J : ℂ → ℝ := fun z => (fderiv ℝ G z).det * (α (G z).re * β (G z).im)
  have hclose : ∀ z, α (G z).re * β (G z).im ≠ 0 → ‖z‖ < 14 / 25 := by
    intro z h
    have h1 : |(G z).re - c.re| < R := by
      rw [← Real.dist_eq]
      by_contra hh
      exact left_ne_zero_of_mul h (α.zero_of_le_dist (not_lt.1 hh))
    have h2 : |(G z).im - c.im| < R := by
      rw [← Real.dist_eq]
      by_contra hh
      exact right_ne_zero_of_mul h (β.zero_of_le_dist (not_lt.1 hh))
    have h3 : ‖G z - c‖ ≤ |(G z).re - c.re| + |(G z).im - c.im| := by
      simpa using norm_le_abs_re_add_abs_im (G z - c)
    have hR' : R ≤ 1 / 200 := min_le_right _ _
    have h4 := norm_le_norm_add_norm_sub' (G z) c
    have h5 := norm_le_norm_add_norm_sub' z (G z)
    rw [norm_sub_rev] at h5
    have h6 : max δ 0 ≤ 1 / 200 := max_le hδ (by norm_num)
    linarith [hGnear z]
  have hJ0 : ∀ z, 0 ≤ J z := fun z => by
    by_cases h : α (G z).re * β (G z).im = 0
    · simp [J, h]
    · refine mul_nonneg ?_ (mul_nonneg α.nonneg β.nonneg)
      rw [(hGF z (hclose z h)).fderiv_eq]
      exact hF.det_fderiv_nonneg (hball z (hclose z h))
  set S := centredSquare c (4 / 5 * R)
  -- each preimage contributes the area of the inner square
  have hlow : ∀ M : Set ℂ, IsOpen M → M ⊆ ball 0 (1 / 2) → closedBall c ρ ⊆ F '' M →
      ∃ s : Set ℂ, s ⊆ M ∧ MeasurableSet s ∧ (8 / 5 * R) * (8 / 5 * R) ≤ ∫ z in s, J z := by
    intro M hMo hM hMsub
    have hM14 : ∀ z ∈ M, ‖z‖ < 14 / 25 := fun z hz => by
      linarith [mem_ball_zero_iff.1 (hM hz)]
    set s := M ∩ G ⁻¹' S
    have hs : MeasurableSet s := hMo.measurableSet.inter
      ((isCompact_centredSquare c _).isClosed.preimage hGd.continuous).measurableSet
    refine ⟨s, inter_subset_left, hs, ?_⟩
    have himg : S ⊆ G '' s := fun w hw => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := id hw
      have hwρ : w ∈ closedBall c ρ := by
        rw [mem_closedBall, dist_eq_norm]
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        have e1 : |(w - c).re| ≤ 4 / 5 * R := by
          rw [sub_re, abs_le]; constructor <;> linarith
        have e2 : |(w - c).im| ≤ 4 / 5 * R := by
          rw [sub_im, abs_le]; constructor <;> linarith
        linarith [min_le_left (ρ / 2) (1 / 200 : ℝ)]
      obtain ⟨z, hz, rfl⟩ := hMsub hwρ
      have hGz := (hGF z (hM14 z hz)).self_of_nhds
      exact ⟨z, ⟨hz, by rwa [mem_preimage, hGz]⟩, hGz⟩
    have hbound := (measure_mono himg).trans (addHaar_image_le_lintegral_abs_det_fderiv
      (μ := volume) hs fun z _ =>
        (hGd.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    have heq : ∀ z ∈ s, |(fderiv ℝ G z).det| = J z := fun z hz => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz.2
      have e1 : α (G z).re = 1 := α.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> simp only [α] <;> linarith)
      have e2 : β (G z).im = 1 := β.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> simp only [β] <;> linarith)
      have hdet : 0 ≤ (fderiv ℝ G z).det := by
        rw [(hGF z (hM14 z hz.1)).fderiv_eq]
        exact hF.det_fderiv_nonneg (hball z (hM14 z hz.1))
      simp [J, e1, e2, abs_of_nonneg hdet]
    rw [setLIntegral_congr_fun hs fun z hz => congrArg ENNReal.ofReal (heq z hz),
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hJ0)] at hbound
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [← measureReal_def, volume_real_centredSquare c (by linarith),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ => hJ0 z)] at h
    linarith
  obtain ⟨sp, hspM, hspm, hsp⟩ := hlow Mp (hNp.inter isOpen_ball) inter_subset_right
    fun w hw => (hρsub hw).1
  obtain ⟨sq, hsqM, hsqm, hsq⟩ := hlow Mq (hNq.inter isOpen_ball) inter_subset_right
    fun w hw => (hρsub hw).2
  have hsum : (∫ z in sp, J z) + ∫ z in sq, J z ≤ ∫ z, J z := by
    rw [← setIntegral_union (hdisj.mono (hspM.trans inter_subset_left)
      (hsqM.trans inter_subset_left)) hsqm hi.integrableOn hi.integrableOn]
    exact setIntegral_le_integral hi (ae_of_all _ hJ0)
  have hup : ∀ {x : ℝ} (f : ContDiffBump x), ∫ t, f t ≤ 2 * f.rOut := fun {x} f => by
    refine (f.integral_le_measure_closedBall volume).trans_eq ?_
    rw [Real.volume_real_closedBall f.rOut_pos.le]
  have hab : (∫ t, α t) * ∫ t, β t ≤ (2 * R) * (2 * R) :=
    mul_le_mul (hup α) (hup β) (integral_nonneg fun t => β.nonneg) (by linarith)
  nlinarith [hdeg, hR]

end IsHolomorphicInCoordinates

end StableMappingClass.Moduli
