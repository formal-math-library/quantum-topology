/-
The length–area inequality for test functions carried by almost conformal maps.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Length and area

A test function `g` of the plane is carried to a surface by an almost conformal embedding `a`.
Its energy along any other almost conformal map `c` is bounded by a multiple of the square of its
Lipschitz bound and the area of its support, whatever `a` and `c` are.  So on a long strip there
is a segment across on which finitely many such functions hardly vary.

## Main results

* `StableMappingClass.Moduli.exists_energy_le`: the bound on the energy.
* `StableMappingClass.Moduli.exists_segment_oscillation_le`: the segment.
-/

open Set Function Metric MeasureTheory Topology Filter
open scoped Manifold ContDiff Complex

noncomputable section

namespace StableMappingClass.Moduli

/-- The function `g` carried to the target of `a` from `V`, extended by zero. -/
def carry {Y : Type*} (a : ℂ → Y) (V : Set ℂ) (g : ℂ → ℝ) : Y → ℝ := by
  classical exact fun y => if y ∈ a '' V then g (invFunOn a V y) else 0

/-- The carried function at an image point. -/
theorem carry_apply {Y : Type*} {a : ℂ → Y} {V : Set ℂ} {g : ℂ → ℝ} (hinj : InjOn a V) {u : ℂ}
    (hu : u ∈ V) : carry a V g (a u) = g u := by
  simp [carry, mem_image_of_mem a hu, hinj.leftInvOn_invFunOn hu]

/-- The carried function vanishes off the image of the closed support. -/
theorem carry_eq_zero {Y : Type*} {a : ℂ → Y} {V : Set ℂ} {g : ℂ → ℝ} {y : Y}
    (hy : y ∉ a '' tsupport g) : carry a V g y = 0 := by
  simp only [carry]
  split_ifs with h
  · by_contra hne
    exact hy ⟨_, subset_tsupport g hne, invFunOn_eq h⟩
  · rfl

/-- If `B = A ∘ L` for real linear maps `A` and `B` of dilatation at most one half, then
`|L i|²` is at most `12 det L`. -/
theorem sq_norm_le_mul_det {A B L : ℂ →L[ℝ] ℂ} (hA : Bijective A)
    (hAd : ‖A 1 + Complex.I * A Complex.I‖ ≤ 1 / 2 * ‖A 1 - Complex.I * A Complex.I‖)
    (hBd : ‖B 1 + Complex.I * B Complex.I‖ ≤ 1 / 2 * ‖B 1 - Complex.I * B Complex.I‖)
    (hB : B = A.comp L) : ‖L Complex.I‖ ^ 2 ≤ 12 * L.det := by
  have hdet : ∀ T : ℂ →L[ℝ] ℂ, 4 * T.det =
      ‖T 1 - Complex.I * T Complex.I‖ ^ 2 - ‖T 1 + Complex.I * T Complex.I‖ ^ 2 := fun T => by
    have h := det_fderiv T 0
    rw [wirtinger, wirtingerBar, T.fderiv, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_div, norm_div, Complex.norm_ofNat] at h
    linear_combination 4 * h
  set a := ‖A 1 - Complex.I * A Complex.I‖
  set a' := ‖A 1 + Complex.I * A Complex.I‖
  set b := ‖B 1 - Complex.I * B Complex.I‖
  set b' := ‖B 1 + Complex.I * B Complex.I‖
  have e := two_mul_apply_eq A (L Complex.I)
  have h1 : (a - a') * ‖L Complex.I‖ ≤ 2 * ‖B Complex.I‖ := by
    have := congrArg (fun v : ℂ => ‖v‖) e
    simp only [norm_mul, Complex.norm_ofNat] at this
    rw [hB, ContinuousLinearMap.comp_apply, this]
    refine le_trans (le_of_eq ?_) (norm_sub_le_norm_add _ _)
    rw [norm_mul, norm_mul, Complex.norm_conj, sub_mul]
  have h2 : 2 * ‖B Complex.I‖ ≤ b + b' := by
    have := congrArg (fun v : ℂ => ‖v‖) (two_mul_apply_eq B Complex.I)
    simp only [norm_mul, Complex.norm_ofNat] at this
    rw [this]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, mul_one, mul_one]
  have ha : 0 < a := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have ha' : A 1 + Complex.I * A Complex.I = 0 :=
      norm_le_zero_iff.1 (hAd.trans_eq (mul_eq_zero_of_right _ h0.symm))
    have h3 := two_mul_apply_eq A 1
    rw [ha', norm_eq_zero.1 h0.symm, zero_mul, zero_mul, zero_add, mul_eq_zero] at h3
    exact one_ne_zero (hA.1 ((h3.resolve_left two_ne_zero).trans (map_zero A).symm))
  have hc : B.det = A.det * L.det := by
    rw [hB]
    exact LinearMap.det_comp _ _
  have ha0 := norm_nonneg (A 1 + Complex.I * A Complex.I)
  have hb0 := norm_nonneg (B 1 + Complex.I * B Complex.I)
  have hl := norm_nonneg (L Complex.I)
  have h3 : a * ‖L Complex.I‖ ≤ 3 * b := by nlinarith
  have h4 : 3 * b ^ 2 ≤ 4 * a ^ 2 * L.det := by
    have hBpos : 3 * b ^ 2 ≤ 16 * B.det := by nlinarith [hdet B]
    have hAle : 4 * A.det ≤ a ^ 2 := by nlinarith [hdet A]
    have hApos : 0 < A.det := by nlinarith [hdet A, sq_pos_of_pos ha]
    have hLpos : 0 ≤ L.det := by
      have h0 : 0 ≤ A.det * L.det := by nlinarith [sq_nonneg b]
      exact nonneg_of_mul_nonneg_right h0 hApos
    nlinarith [mul_le_mul_of_nonneg_right hAle hLpos]
  have h5 : (a * ‖L Complex.I‖) ^ 2 ≤ (3 * b) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hl) h3 2
  refine le_of_mul_le_mul_left (a := a ^ 2) ?_ (sq_pos_of_pos ha)
  nlinarith

section Surface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- In a chart of the target a map of the plane keeps its derivative bound. -/
theorem HasDilatationLE.chart_comp {f : ℂ → Y} {u : ℂ} {V : Set ℂ} {ε : ℝ} (hV : IsOpen V)
    (hu : u ∈ V) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f V) (hd : HasDilatationLE f V ε)
    {ψ : OpenPartialHomeomorph Y ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    (hfu : f u ∈ ψ.source) :
    ContDiffAt ℝ 1 (ψ ∘ f) u ∧ Bijective (fderiv ℝ (ψ ∘ f) u) ∧
      ‖fderiv ℝ (ψ ∘ f) u 1 + Complex.I * fderiv ℝ (ψ ∘ f) u Complex.I‖ ≤
        ε * ‖fderiv ℝ (ψ ∘ f) u 1 - Complex.I * fderiv ℝ (ψ ∘ f) u Complex.I‖ := by
  have hψm : ψ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩
  have hψr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ (f u) :=
    ((contMDiffOn_real_of_mdifferentiableOn ψ.open_source hψm.1).of_le
      (by exact_mod_cast le_top)).contMDiffAt (ψ.open_source.mem_nhds hfu)
  have hfu' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f u := hf.contMDiffAt (hV.mem_nhds hu)
  have h0 : HasDilatationLE ψ (f '' {u}) 0 := by
    rw [image_singleton]
    refine hasDilatationLE_of_leftInverse (g := ψ.symm) le_rfl ?_ ?_ ?_ <;>
      rintro _ rfl
    exacts [hψm.mdifferentiableAt hfu, hψm.mdifferentiableAt_symm (ψ.map_source hfu),
      eventually_of_mem (ψ.open_source.mem_nhds hfu) fun y hy => ψ.left_inv hy]
  have h := HasDilatationLE.comp h0 (hd.mono (singleton_subset_iff.2 hu) le_rfl)
    (by rintro _ rfl; exact hfu'.mdifferentiableAt one_ne_zero)
    (by rintro _ rfl; exact hψr.mdifferentiableAt one_ne_zero) (by simp)
  have h' := h u rfl _ rfl
  rw [mfderiv_eq_fderiv] at h'
  simp only [add_zero, mul_zero, sub_zero, div_one] at h'
  exact ⟨(hψr.comp u hfu').contDiffAt, h'⟩

/-- Where `c` runs through the image of `a` the coordinate of `c` along `a` is `C¹`, with
`|L i|² ≤ 12 det L`. -/
theorem contDiffAt_invFunOn_comp {a c : ℂ → Y} {V O : Set ℂ} (hV : IsOpen V) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 a V) (hainj : InjOn a V)
    (had : HasDilatationLE a V (1 / 2)) (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c O)
    (hcd : HasDilatationLE c O (1 / 2)) {w : ℂ} (hw : w ∈ O) (hwV : c w ∈ a '' V) :
    (∀ᶠ v in 𝓝 w, c v ∈ a '' V) ∧ ContDiffAt ℝ 1 (invFunOn a V ∘ c) w ∧
      ‖fderiv ℝ (invFunOn a V ∘ c) w Complex.I‖ ^ 2 ≤
        12 * (fderiv ℝ (invFunOn a V ∘ c) w).det := by
  obtain ⟨u, hu, huw⟩ := hwV
  have hmap : Filter.map a (𝓝 u) = 𝓝 (c w) := huw ▸
    Manifold.map_nhds_eq_of_bijective_mfderiv (ha.contMDiffAt (hV.mem_nhds hu)) (had u hu _ rfl).1
  set ψ := chartAt ℂ (c w)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := IsManifold.chart_mem_maximalAtlas (c w)
  have hcs : c w ∈ ψ.source := mem_chart_source ℂ _
  obtain ⟨hN, hNb, hNd⟩ := HasDilatationLE.chart_comp hV hu ha had hψ (by rw [huw]; exact hcs)
  obtain ⟨hM, -, hMd⟩ := HasDilatationLE.chart_comp hO hw hc hcd hψ hcs
  set N := ψ ∘ a
  set M := ψ ∘ c
  set Ψ := invFunOn a V ∘ c
  have hcw : ContinuousAt c w := hc.continuousOn.continuousAt (hO.mem_nhds hw)
  have himg : ∀ᶠ v in 𝓝 w, c v ∈ a '' V :=
    hcw.eventually_mem (hmap ▸ image_mem_map (hV.mem_nhds hu))
  have hΨw : Ψ w = u := by simp [Ψ, ← huw, hainj.leftInvOn_invFunOn hu]
  have hΨc : ContinuousAt Ψ w := by
    refine ContinuousAt.comp ?_ hcw
    rw [ContinuousAt, ← huw, hainj.leftInvOn_invFunOn hu, huw, ← hmap, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hV.mem_nhds hu] with v hv
    exact (hainj.leftInvOn_invFunOn hv).symm
  have hNΨ : ∀ᶠ v in 𝓝 w, N (Ψ v) = M v := himg.mono fun v hv => congrArg ψ (invFunOn_eq hv)
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = fderiv ℝ N u :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hNb.1)
      (LinearMap.range_eq_top.2 hNb.2), by ext; rfl⟩
  have hNe : HasFDerivAt N (e : ℂ →L[ℝ] ℂ) u :=
    he ▸ (hN.differentiableAt one_ne_zero).hasFDerivAt
  have hloc : ContDiffAt ℝ 1 (hN.localInverse hNe one_ne_zero) (N u) :=
    hN.to_localInverse hNe one_ne_zero
  have hΨeq : Ψ =ᶠ[𝓝 w] hN.localInverse hNe one_ne_zero ∘ M := by
    have h1 := (hN.hasStrictFDerivAt' hNe one_ne_zero).eventually_left_inverse
    have h2 : ∀ᶠ v in 𝓝 w, hN.localInverse hNe one_ne_zero (N (Ψ v)) = Ψ v :=
      hΨc.eventually (by rw [hΨw]; exact h1)
    filter_upwards [hNΨ, h2] with v hv hv'
    rw [comp_apply, ← hv]
    exact hv'.symm
  have hMw : M w = N u := by simp [M, N, huw]
  have hΨd : ContDiffAt ℝ 1 Ψ w := ((hMw ▸ hloc).comp w hM).congr_of_eventuallyEq hΨeq
  refine ⟨himg, hΨd, sq_norm_le_mul_det hNb hNd hMd ?_⟩
  have hd : HasFDerivAt (N ∘ Ψ) ((fderiv ℝ N u).comp (fderiv ℝ Ψ w)) w := by
    refine HasFDerivAt.comp w ?_ (hΨd.differentiableAt one_ne_zero).hasFDerivAt
    rw [hΨw, ← he]
    exact hNe
  exact (hd.congr_of_eventuallyEq (hNΨ.mono fun v hv => hv.symm)).fderiv

/-- **The energy of a carried test function** along an almost conformal map is bounded by a
constant of the test function alone. -/
theorem exists_energy_le {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ E : ℝ, ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
      {a c : ℂ → Z} {V O K S : Set ℂ}, IsOpen V → tsupport g ⊆ V →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 a V → InjOn a V → HasDilatationLE a V (1 / 2) → IsOpen O →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c O → HasDilatationLE c O (1 / 2) → IsCompact K → K ⊆ O →
      S ⊆ K → MeasurableSet S → InjOn c S →
      ContDiffOn ℝ 1 (carry a V g ∘ c) O ∧
        ∫ w in S, (fderiv ℝ (carry a V g ∘ c) w Complex.I) ^ 2 ≤ E := by
  obtain ⟨B, hB⟩ := hgc.isCompact.bddAbove_image
    (hg.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨12 * (max B 0) ^ 2 * volume.real (tsupport g), fun {Z} _ _ _ {a c V O K S} hV hgV ha
    hainj had hO hc hcd hK hKO hSK hS hinj => ?_⟩
  set P := carry a V g ∘ c
  set T := a '' tsupport g
  have hT : IsCompact T := hgc.isCompact.image_of_continuousOn (ha.continuousOn.mono hgV)
  have hzero : ∀ w ∈ O, c w ∉ T → P =ᶠ[𝓝 w] fun _ => (0 : ℝ) := fun w hw hwT =>
    ((hc.continuousOn.continuousAt (hO.mem_nhds hw)).eventually_mem
      (hT.isClosed.isOpen_compl.mem_nhds hwT)).mono fun v hv => carry_eq_zero hv
  set Ψ := invFunOn a V ∘ c
  have hloc : ∀ w ∈ O, c w ∈ T → P =ᶠ[𝓝 w] g ∘ Ψ ∧ ContDiffAt ℝ 1 Ψ w ∧
      ‖fderiv ℝ Ψ w Complex.I‖ ^ 2 ≤ 12 * (fderiv ℝ Ψ w).det ∧ Ψ w ∈ tsupport g := by
    intro w hw hwT
    obtain ⟨u, hu, huw⟩ := hwT
    obtain ⟨himg, hΨ, hdet⟩ :=
      contDiffAt_invFunOn_comp hV hO ha hainj had hc hcd hw (huw ▸ mem_image_of_mem a (hgV hu))
    refine ⟨himg.mono fun v hv => ?_, hΨ, hdet, ?_⟩
    · obtain ⟨x, hx, hxv⟩ := hv
      show carry a V g (c v) = g (invFunOn a V (c v))
      rw [← hxv, carry_apply hainj hx, hainj.leftInvOn_invFunOn hx]
    · show invFunOn a V (c w) ∈ _
      rwa [← huw, hainj.leftInvOn_invFunOn (hgV hu)]
  have hP : ContDiffOn ℝ 1 P O := fun w hw => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hwT : c w ∈ T
    · exact (hg.contDiffAt.comp w (hloc w hw hwT).2.1).congr_of_eventuallyEq (hloc w hw hwT).1
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero w hw hwT)
  refine ⟨hP, ?_⟩
  set K' := K ∩ c ⁻¹' T
  have hK' : IsCompact K' :=
    hK.of_isClosed_subset ((hc.continuousOn.mono hKO).preimage_isClosed_of_isClosed hK.isClosed
      hT.isClosed) inter_subset_left
  set W := S ∩ K'
  have hW : MeasurableSet W := hS.inter hK'.measurableSet
  have hq : ContinuousOn (fun w => fderiv ℝ P w Complex.I) O :=
    (hP.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hΨO : ∀ w ∈ K', ContinuousAt (fderiv ℝ Ψ) w := fun w hw =>
    (hloc w (hKO hw.1) hw.2).2.1.fderiv_right (m := 0) le_rfl |>.continuousAt
  have hdeti : IntegrableOn (fun w => (fderiv ℝ Ψ w).det) W :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn fun w hw =>
      (hΨO w hw).continuousWithinAt).integrableOn_compact hK').mono_set inter_subset_right
  have hbound : ∀ w ∈ W,
      (fderiv ℝ P w Complex.I) ^ 2 ≤ 12 * (max B 0) ^ 2 * |(fderiv ℝ Ψ w).det| := by
    intro w hw
    obtain ⟨hPΨ, hΨ, hdet, hΨmem⟩ := hloc w (hKO hw.2.1) hw.2.2
    rw [hPΨ.fderiv_eq,
      fderiv_comp w (hg.differentiable one_ne_zero _) (hΨ.differentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, ← sq_abs, ← Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ g (Ψ w)).le_opNorm _) 2).trans ?_
    rw [mul_pow, mul_right_comm, mul_comm (_ * |_|)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      ((hB (mem_image_of_mem (fun v => ‖fderiv ℝ g v‖) hΨmem)).trans (le_max_left _ _)) 2)
      (hdet.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
      (by positivity) (by positivity)
  have hsplit : ∫ w in S, (fderiv ℝ P w Complex.I) ^ 2 =
      ∫ w in W, (fderiv ℝ P w Complex.I) ^ 2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS inter_subset_left fun w hw => ?_
    have hwT : c w ∉ T := fun h => hw.2 ⟨hw.1, hSK hw.1, h⟩
    rw [(hzero w (hKO (hSK hw.1)) hwT).fderiv_eq]
    simp
  have harea : ∫ w in W, |(fderiv ℝ Ψ w).det| ≤ volume.real (tsupport g) := by
    have := integral_image_eq_integral_abs_det_fderiv_smul volume hW (f := Ψ)
      (fun w hw => ((hloc w (hKO hw.2.1) hw.2.2).2.1.differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt) (fun v hv w hw he => ?_) (fun _ => (1 : ℝ))
    · simp only [smul_eq_mul, mul_one, setIntegral_const] at this
      rw [← this]
      refine measureReal_mono ?_ hgc.isCompact.measure_lt_top.ne
      rintro _ ⟨w, hw, rfl⟩
      exact (hloc w (hKO hw.2.1) hw.2.2).2.2.2
    · refine hinj hv.1 hw.1 ?_
      obtain ⟨u, hu, huv⟩ := hv.2.2
      obtain ⟨u', hu', huw⟩ := hw.2.2
      have he' : invFunOn a V (c v) = invFunOn a V (c w) := he
      rw [← huv, ← huw, hainj.leftInvOn_invFunOn (hgV hu),
        hainj.leftInvOn_invFunOn (hgV hu')] at he'
      rw [← huv, ← huw, he']
  rw [hsplit]
  refine (setIntegral_mono_on (((hq.pow 2).mono hKO).integrableOn_compact hK |>.mono_set
    (inter_subset_left.trans hSK)) (hdeti.abs.const_mul _) hW hbound).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left harea (by positivity)

end Surface

/-- **Length and area.**  On a long strip finitely many functions of bounded energy hardly vary
on some segment across. -/
theorem exists_segment_oscillation_le {ι : Type*} [Fintype ι] (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ t₁ t₂ : ℝ, M ≤ t₂ - t₁ → ∀ (P : ι → ℂ → ℝ) (O : Set ℂ), IsOpen O →
      Icc t₁ t₂ ×ℂ Icc 0 (2 * Real.pi) ⊆ O → (∀ j, ContDiffOn ℝ 1 (P j) O) →
      (∀ j, ∫ w in Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi),
        (fderiv ℝ (P j) w Complex.I) ^ 2 ≤ E) →
      ∃ t ∈ Icc t₁ t₂, ∀ j, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ θ' ∈ Icc (0 : ℝ) (2 * Real.pi),
        |P j (t + θ * Complex.I) - P j (t + θ' * Complex.I)| ≤ η := by
  have hπ := Real.two_pi_pos
  set δ := η / (2 * Real.pi)
  have hδ : 0 < δ := div_pos hη hπ
  refine ⟨max (Fintype.card ι * |E| / (η * δ)) 1, fun t₁ t₂ hM P O hO hsub hP hE => ?_⟩
  have ht : t₁ < t₂ := by linarith [le_max_right (Fintype.card ι * |E| / (η * δ)) 1]
  set R := Icc t₁ t₂ ×ℂ Icc 0 (2 * Real.pi)
  set q := fun j w => (fderiv ℝ (P j) w Complex.I) ^ 2
  have hqc : ∀ j, ContinuousOn (q j) R := fun j =>
    ((((hP j).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const).pow 2).mono
      hsub
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  set S := fun w => ∑ j, q j w
  have hSc : ContinuousOn S R := continuousOn_finsetSum _ fun j _ => hqc j
  set J := fun x : ℝ => ∫ y in Ico 0 (2 * Real.pi), S (x + y * Complex.I)
  have he : MeasurePreserving Complex.measurableEquivRealProd.symm :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' (Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi)) =
      Icc t₁ t₂ ×ˢ Ico 0 (2 * Real.pi) := rfl
  have hfun : (fun p : ℝ × ℝ => S (Complex.measurableEquivRealProd.symm p)) =
      fun p => S (p.1 + p.2 * Complex.I) := by
    funext p
    rw [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  have hsubR : Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi) ⊆ R := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.le⟩
  have hi : IntegrableOn (fun p : ℝ × ℝ => S (p.1 + p.2 * Complex.I))
      (Icc t₁ t₂ ×ˢ Ico 0 (2 * Real.pi)) := by
    rw [← hfun, ← hpre]
    exact (he.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.symm.measurableEmbedding).2
        ((hSc.integrableOn_compact hR).mono_set hsubR)
  have heq : ∫ p in Icc t₁ t₂ ×ˢ Ico 0 (2 * Real.pi), S (p.1 + p.2 * Complex.I) =
      ∫ w in Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi), S w := by
    rw [← hfun, ← hpre]
    exact he.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding S _
  rw [Measure.volume_eq_prod] at hi heq
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [← Measure.prod_restrict] at heq
  have htot : ∫ x in Icc t₁ t₂, J x ≤ Fintype.card ι * |E| := by
    rw [integral_integral hi, heq,
      integral_finsetSum _ fun j _ => ((hqc j).integrableOn_compact hR).mono_set hsubR]
    calc ∑ j, ∫ w in Icc t₁ t₂ ×ℂ Ico 0 (2 * Real.pi), q j w ≤ ∑ _j : ι, |E| :=
          Finset.sum_le_sum fun j _ => (hE j).trans (le_abs_self E)
      _ = Fintype.card ι * |E| := by simp
  obtain ⟨t, htI, htJ⟩ : ∃ t ∈ Icc t₁ t₂, J t ≤ η * δ := by
    by_contra! hall
    have hlt : ∫ _x in Icc t₁ t₂, η * δ < ∫ x in Icc t₁ t₂, J x := by
      refine sub_pos.1 ?_
      rw [← integral_sub hi.integral_prod_left (integrable_const _),
        setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_iff' measurableSet_Icc |>.2
          (Eventually.of_forall fun x hx => (sub_pos.2 (hall x hx)).le))
          (hi.integral_prod_left.sub (integrable_const _))]
      refine lt_of_lt_of_le ?_ (measure_mono fun x hx => ⟨(sub_pos.2 (hall x hx)).ne', hx⟩)
      simp [ht]
    simp only [setIntegral_const, Real.volume_real_Icc_of_le ht.le, smul_eq_mul] at hlt
    have := (div_le_iff₀ (mul_pos hη hδ)).1 ((le_max_left _ _).trans hM)
    linarith
  refine ⟨t, htI, fun j => ?_⟩
  suffices key : ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ β ∈ Icc (0 : ℝ) (2 * Real.pi), α ≤ β →
      |P j (t + β * Complex.I) - P j (t + α * Complex.I)| ≤ η by
    intro θ hθ θ' hθ'
    rcases le_total θ θ' with h | h
    · rw [abs_sub_comm]
      exact key θ hθ θ' hθ' h
    · exact key θ' hθ' θ hθ h
  intro α hα β hβ hαβ
  have hmem : ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi), (t : ℂ) + y * Complex.I ∈ R := fun y hy => by
    simp [R, Complex.mem_reProdIm, htI.1, htI.2, hy.1, hy.2]
  set d := fun y : ℝ => fderiv ℝ (P j) (t + y * Complex.I) Complex.I
  have hd : ∀ y ∈ Icc α β, HasDerivAt (fun y : ℝ => P j (t + y * Complex.I)) (d y) y :=
    fun y hy => by
    have hw : (t : ℂ) + y * Complex.I ∈ R := hmem y ⟨hα.1.trans hy.1, hy.2.trans hβ.2⟩
    have h1 : HasDerivAt (fun y : ℝ => (t : ℂ) + y * Complex.I) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (t : ℂ)
    exact (((hP j).contDiffAt (hO.mem_nhds (hsub hw))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt y h1
  have hdc : ContinuousOn d (Icc α β) :=
    (((hP j).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const).comp
      (by fun_prop) fun y hy => hsub (hmem y ⟨hα.1.trans hy.1, hy.2.trans hβ.2⟩)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hd y (uIcc_of_le hαβ ▸ hy)) (hdc.intervalIntegrable_of_Icc hαβ)]
  refine (intervalIntegral.abs_integral_le_integral_abs hαβ).trans ?_
  have hSl : ContinuousOn (fun y : ℝ => S (t + y * Complex.I)) (Icc 0 (2 * Real.pi)) :=
    hSc.comp (by fun_prop) hmem
  calc ∫ y in α..β, |d y| ≤ ∫ y in α..β, (δ + S (t + y * Complex.I) / δ) / 2 := by
        refine intervalIntegral.integral_mono_on hαβ
          (hdc.abs.intervalIntegrable_of_Icc hαβ) ?_ fun y hy => ?_
        · exact ((continuousOn_const.add ((hSl.mono (Icc_subset_Icc hα.1 hβ.2)).div_const δ)
            ).div_const 2).intervalIntegrable_of_Icc hαβ
        · have h1 : d y ^ 2 ≤ S (t + y * Complex.I) :=
            Finset.single_le_sum (f := fun j => q j (t + y * Complex.I))
              (fun j _ => sq_nonneg _) (Finset.mem_univ j)
          rw [le_div_iff₀ two_pos]
          refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right h1 hδ.le))
          field_simp
          nlinarith [sq_nonneg (|d y| - δ), sq_abs (d y)]
    _ ≤ ∫ y in (0 : ℝ)..2 * Real.pi, (δ + S (t + y * Complex.I) / δ) / 2 := by
        refine intervalIntegral.integral_mono_interval hα.1 hαβ hβ.2 ?_ ?_
        · refine Eventually.of_forall fun y => ?_
          have : 0 ≤ S (t + y * Complex.I) := Finset.sum_nonneg fun j _ => sq_nonneg _
          show (0 : ℝ) ≤ _
          positivity
        · exact ((continuousOn_const.add (hSl.div_const δ)).div_const
            2).intervalIntegrable_of_Icc hπ.le
    _ = (2 * Real.pi * δ + J t / δ) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add
          intervalIntegrable_const ((hSl.div_const δ).intervalIntegrable_of_Icc hπ.le),
          intervalIntegral.integral_const, intervalIntegral.integral_div,
          intervalIntegral.integral_of_le hπ.le]
        simp only [J, sub_zero, smul_eq_mul, ← integral_Ico_eq_integral_Ioc]
    _ ≤ η := by
        have h1 : J t / δ ≤ η := (div_le_iff₀ hδ).2 htJ
        have h2 : 2 * Real.pi * δ = η := mul_div_cancel₀ η hπ.ne'
        linarith

end StableMappingClass.Moduli
