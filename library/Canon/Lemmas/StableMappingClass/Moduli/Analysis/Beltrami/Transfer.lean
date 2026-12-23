/-
Weak solutions of the Beltrami equation read in an almost conformal coordinate.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Green
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Weak solutions in a coordinate

Let `g` be an injective `C¹` map of an open set with `∂̄g = μ ∂g` and positive Jacobian.  If `F`
is in `L¹` the limit of smooth `F n` with `∂̄(F n) - μ ∂(F n) → 0`, then `F ∘ g⁻¹` is orthogonal
to `∂̄` of test functions, by a change of variables and Green's identity; by Weyl's lemma `F` is
a holomorphic function of `g` almost everywhere.

## Main statements

* `StableMappingClass.Moduli.exists_differentiableOn_comp_ae_eq`: the statement above.
-/

open Complex Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

namespace StableMappingClass.Moduli

variable {g : ℂ → ℂ} {V : Set ℂ}

/-- A `C¹` map with positive Jacobian at a point is open there. -/
theorem map_nhds_eq_of_normSq_lt {z : ℂ} (hg : ContDiffAt ℝ 1 g z)
    (h : normSq (wirtingerBar g z) < normSq (wirtinger g z)) :
    Filter.map g (𝓝 z) = 𝓝 (g z) := by
  refine (hg.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj ?_
  have hdet : (fderiv ℝ g z).det ≠ 0 := by rw [det_fderiv]; linarith
  exact LinearMap.range_eq_top.2
    ((LinearMap.equivOfDetNeZero (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ) hdet).surjective)

/-- A continuous function on an open set, vanishing off a compact subset of it, is continuous. -/
theorem continuous_indicator_of_isCompact {f : ℂ → ℂ} {K : Set ℂ} (hV : IsOpen V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hf : ContinuousOn f V) (h0 : ∀ z ∈ V, z ∉ K → f z = 0) :
    Continuous (V.indicator f) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · refine (hf.continuousAt (hV.mem_nhds hz)).congr ?_
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [indicator_of_mem hw]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKV h)] with w hw
    by_cases hwV : w ∈ V
    · rw [indicator_of_mem hwV, h0 w hwV hw]
    · rw [indicator_of_notMem hwV]

/-- **A weak solution of the Beltrami equation is holomorphic in an almost conformal
coordinate.** -/
theorem exists_differentiableOn_comp_ae_eq {μ F : ℂ → ℂ} {Fn : ℕ → ℂ → ℂ} (hV : IsOpen V)
    (hg : ContDiffOn ℝ 1 g V) (hinj : InjOn g V)
    (hpos : ∀ z ∈ V, normSq (wirtingerBar g z) < normSq (wirtinger g z))
    (hbel : ∀ z ∈ V, wirtingerBar g z = μ z * wirtinger g z)
    (hF : IntegrableOn F V) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hFi : ∀ n, IntegrableOn (Fn n) V)
    (hDi : ∀ n, IntegrableOn (fun z => wirtingerBar (Fn n) z - μ z * wirtinger (Fn n) z) V)
    (hlim : Tendsto (fun n => ∫ z in V, ‖Fn n z - F z‖) atTop (𝓝 0))
    (hdef : Tendsto (fun n => ∫ z in V, ‖wirtingerBar (Fn n) z - μ z * wirtinger (Fn n) z‖)
      atTop (𝓝 0)) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (g '' V) ∧ F =ᵐ[volume.restrict V] k ∘ g := by
  classical
  have hgd : ∀ z ∈ V, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hz)
  have hmap : ∀ z ∈ V, Filter.map g (𝓝 z) = 𝓝 (g z) := fun z hz =>
    map_nhds_eq_of_normSq_lt (hg.contDiffAt (hV.mem_nhds hz)) (hpos z hz)
  have hderiv : ∀ z ∈ V, HasFDerivWithinAt g (fderiv ℝ g z) V z := fun z hz =>
    (hgd z hz).hasFDerivAt.hasFDerivWithinAt
  have habs : ∀ z ∈ V, |(fderiv ℝ g z).det| = (fderiv ℝ g z).det := fun z hz =>
    abs_of_pos (by rw [det_fderiv]; linarith [hpos z hz])
  obtain ⟨hwc, hwbc⟩ := continuousOn_wirtinger hV hg
  have hdetc : ContinuousOn (fun z => (fderiv ℝ g z).det) V := by
    simp only [det_fderiv]
    exact (continuous_normSq.comp_continuousOn hwc).sub (continuous_normSq.comp_continuousOn hwbc)
  set W := g '' V
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 (by
    rintro w ⟨z, hz, rfl⟩
    rw [← hmap z hz]
    exact image_mem_map (hV.mem_nhds hz))
  set inv := invFunOn g V
  have hinv : ∀ z ∈ V, inv (g z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hinvV : ∀ w ∈ W, inv w ∈ V ∧ g (inv w) = w := fun w hw =>
    ⟨invFunOn_mem hw, invFunOn_eq hw⟩
  have hinvc : ContinuousOn inv W := by
    rintro w ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt fun s hs => ?_
    rw [hinv z hz] at hs
    rw [Filter.mem_map, ← hmap z hz, Filter.mem_map]
    filter_upwards [hV.mem_nhds hz, hs] with y hy hys
    simpa only [mem_preimage, hinv y hy] using hys
  set G : ℂ → ℂ := fun w => F (inv w) with hG
  have hGloc : LocallyIntegrableOn G W := by
    refine (locallyIntegrableOn_iff hW.isLocallyClosed).2 fun K hKW hK => ?_
    set K' := inv '' K
    have hK' : IsCompact K' := hK.image_of_continuousOn (hinvc.mono hKW)
    have hK'V : K' ⊆ V := image_subset_iff.2 fun w hw => (hinvV w (hKW hw)).1
    have hKim : g '' K' = K := by
      rw [image_image]
      exact (image_congr fun w hw => (hinvV w (hKW hw)).2).trans (image_id' K)
    rw [← hKim, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK'.measurableSet
      (fun z hz => (hderiv z (hK'V hz)).mono hK'V) (hinj.mono hK'V)]
    refine ((hF.mono_set hK'V).continuousOn_mul (g := fun z => ((fderiv ℝ g z).det : ℂ))
      (continuous_ofReal.comp_continuousOn (hdetc.mono hK'V)) hK').congr_fun (fun z hz => ?_)
      hK'.measurableSet
    simp only [hG, hinv z (hK'V hz), habs z (hK'V hz), Complex.real_smul]
  have hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ w, G w * wirtingerBar φ w = 0 := by
    intro φ hφ hφc hφW
    have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
    set ψ : ℂ → ℂ := V.indicator (φ ∘ g)
    set K := inv '' tsupport φ
    have hK : IsCompact K := hφc.isCompact.image_of_continuousOn (hinvc.mono hφW)
    have hKV : K ⊆ V := image_subset_iff.2 fun w hw => (hinvV w (hφW hw)).1
    have hKmem : ∀ z ∈ V, z ∉ K → g z ∉ tsupport φ := fun z hz hzK h =>
      hzK ⟨g z, h, hinv z hz⟩
    have hψeq : ∀ z ∈ V, ψ =ᶠ[𝓝 z] φ ∘ g := fun z hz => by
      filter_upwards [hV.mem_nhds hz] with y hy
      exact indicator_of_mem hy _
    have hψsupp : tsupport ψ ⊆ K := closure_minimal (fun z hz => by
      by_contra h
      by_cases hzV : z ∈ V
      · exact hz (by simp [ψ, hzV, image_eq_zero_of_notMem_tsupport (hKmem z hzV h)])
      · exact hz (indicator_of_notMem hzV _)) hK.isClosed
    have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _) hψsupp
    have hψd : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ V
      · exact (((hφ.of_le (by simp)).contDiffAt).comp z
          (hg.contDiffAt (hV.mem_nhds hz))).congr_of_eventuallyEq (hψeq z hz)
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hKV (hψsupp h)))
    have hψfc : Continuous (wirtinger ψ) ∧ Continuous (wirtingerBar ψ) := by
      simpa [continuousOn_univ] using continuousOn_wirtinger isOpen_univ hψd.contDiffOn
    set q : ℂ → ℂ :=
      fun z => wirtinger g z * wirtingerBar ψ z - wirtingerBar g z * wirtinger ψ z
    have hq0 : ∀ z ∈ V, z ∉ K → q z = 0 := fun z _ hzK => by
      simp [q, wirtinger_of_notMem_tsupport fun h => hzK (hψsupp h)]
    have hqc : Continuous (V.indicator q) := continuous_indicator_of_isCompact hV hK hKV
      ((hwc.mul hψfc.2.continuousOn).sub (hwbc.mul hψfc.1.continuousOn)) hq0
    -- the pairing in the coordinate is the integral of `F q`
    have hpair : ∫ w, G w * wirtingerBar φ w = ∫ z in V, F z * V.indicator q z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun w hw => by
          simp [(wirtinger_of_notMem_tsupport fun h => hw (hφW h)).2],
        integral_image_eq_integral_abs_det_fderiv_smul volume hV.measurableSet hderiv hinj]
      refine setIntegral_congr_fun hV.measurableSet fun z hz => ?_
      obtain ⟨e1, e2⟩ := wirtinger_comp (hφd (g z)) (hgd z hz)
      obtain ⟨c1, c2⟩ := wirtinger_congr (hψeq z hz)
      simp only [hG, hinv z hz, habs z hz, indicator_of_mem hz, q, c1, c2, e1, e2]
      rw [det_fderiv, Complex.real_smul, ofReal_sub, normSq_eq_conj_mul_self,
        normSq_eq_conj_mul_self]
      ring
    -- for the smooth approximants it is minus the integral of the defect
    set p : ℂ → ℂ := V.indicator fun z => ψ z * wirtinger g z
    have hpc : Continuous p := continuous_indicator_of_isCompact hV hK hKV
      (hψd.continuous.continuousOn.mul hwc) fun z _ hzK => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hzK (hψsupp h)]
    obtain ⟨Mq, hMq⟩ := hqc.bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact hK fun z hz => by
        by_contra h
        by_cases hzV : z ∈ V
        · exact hz (by rw [indicator_of_mem hzV]; exact hq0 z hzV h)
        · exact hz (indicator_of_notMem hzV _))
    obtain ⟨Mp, hMp⟩ := hpc.bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact hK fun z hz => by
        by_contra h
        by_cases hzV : z ∈ V
        · exact hz (by
            simp [p, hzV, image_eq_zero_of_notMem_tsupport fun h' => h (hψsupp h')])
        · exact hz (indicator_of_notMem hzV _))
    have hmul : ∀ {f : ℂ → ℂ}, IntegrableOn f V → ∀ {b : ℂ → ℂ}, Continuous b → ∀ {M : ℝ},
        (∀ z, ‖b z‖ ≤ M) → IntegrableOn (fun z => f z * b z) V := fun hf _ hb _ hM =>
      hf.mul_bdd hb.aestronglyMeasurable.restrict (ae_of_all _ hM)
    have hgreen : ∀ n, ∫ z in V, Fn n z * V.indicator q z =
        -∫ z in V, (wirtingerBar (Fn n) z - μ z * wirtinger (Fn n) z) * p z := by
      intro n
      have hb : ContDiff ℝ 1 fun z => Fn n z * ψ z := (hFn n).mul hψd
      have hbs : tsupport (fun z => Fn n z * ψ z) ⊆ V :=
        tsupport_mul_subset_right.trans (hψsupp.trans hKV)
      have h := integral_wirtinger_mul_sub_eq_zero hV hg hb hψc.mul_left hbs
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun z hz => by
        simp [wirtinger_of_notMem_tsupport fun h' => hz (hbs h')]] at h
      have he : ∀ z ∈ V, wirtinger g z * wirtingerBar (fun w => Fn n w * ψ w) z -
          wirtingerBar g z * wirtinger (fun w => Fn n w * ψ w) z =
          (wirtingerBar (Fn n) z - μ z * wirtinger (Fn n) z) * p z +
            Fn n z * V.indicator q z := fun z hz => by
        obtain ⟨m1, m2⟩ := wirtinger_mul ((hFn n).differentiable one_ne_zero z)
          (hψd.differentiable one_ne_zero z)
        simp only [m1, m2, p, q, indicator_of_mem hz, hbel z hz]
        ring
      rw [setIntegral_congr_fun hV.measurableSet he,
        integral_add (hmul (hDi n) hpc hMp) (hmul (hFi n) hqc hMq)] at h
      linear_combination h
    have hA : Tendsto (fun n => ∫ z in V, Fn n z * V.indicator q z) atTop
        (𝓝 (∫ z in V, F z * V.indicator q z)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => ?_) (by simpa using hlim.const_mul Mq))
      rw [← integral_sub (hmul (hFi n) hqc hMq) (hmul hF hqc hMq), ← integral_const_mul]
      refine norm_integral_le_of_norm_le (((hFi n).sub hF).norm.const_mul Mq)
        (ae_of_all _ fun z => ?_)
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMq z) (norm_nonneg _)
    have hB : Tendsto (fun n => ∫ z in V, Fn n z * V.indicator q z) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by simpa using hdef.const_mul Mp)
      rw [hgreen n, norm_neg, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hDi n).norm.const_mul Mp) (ae_of_all _ fun z => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMp z) (norm_nonneg _)
    rw [hpair]
    exact tendsto_nhds_unique hA hB
  obtain ⟨k, hk, hGk⟩ := exists_differentiableOn_ae_eq hW hGloc hweak
  refine ⟨k, hk, ?_⟩
  have h0 : ∫⁻ w in W, ‖G w - k w‖ₑ = 0 := by
    rw [lintegral_congr_ae (hGk.mono fun w hw => by rw [hw, sub_self, enorm_zero])]
    exact lintegral_zero
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV.measurableSet hderiv hinj] at h0
  have hcont : ContinuousOn (fun z => k (g z)) V :=
    hk.continuousOn.comp hg.continuousOn (mapsTo_image g V)
  have heq : ∫⁻ z in V, ENNReal.ofReal (fderiv ℝ g z).det * ‖F z - k (g z)‖ₑ = 0 := by
    refine Eq.trans (setLIntegral_congr_fun hV.measurableSet fun z hz => ?_) h0
    simp only [hG, hinv z hz, habs z hz]
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (fderiv ℝ g z).det * ‖F z - k (g z)‖ₑ)
      (volume.restrict V) :=
    ((hdetc.aestronglyMeasurable hV.measurableSet).aemeasurable.ennreal_ofReal).mul
      ((hF.aestronglyMeasurable.sub (hcont.aestronglyMeasurable hV.measurableSet)).enorm)
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 heq, ae_restrict_mem hV.measurableSet]
    with z hz hzV
  rcases mul_eq_zero.1 hz with h | h
  · rw [ENNReal.ofReal_eq_zero, det_fderiv] at h
    linarith [hpos z hzV]
  · simpa [sub_eq_zero] using h

end StableMappingClass.Moduli
