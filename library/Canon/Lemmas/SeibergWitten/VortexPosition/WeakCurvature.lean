/-
The curvature of a vortex section is near the two-form of its zeros as a distribution.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.SeibergWitten.VortexPosition.Fibre

/-!
# The curvature and the zeros of a vortex section

The curvature of a vortex section is near the closed two-form of its zeros up to the sign, as a
distribution. The difference is the exterior derivative of the phase of the section, and this phase
is nearly conjugate to the logarithm of the length.

## Main definition

* `SeibergWitten.VortexPosition.phaseAlong w A y`: the derivative of the phase along `y`.

## Main results

* `SeibergWitten.VortexPosition.integral_mul_windingForm_add`: the curvature and the zeros in terms
  of the phase.
* `SeibergWitten.VortexPosition.exists_abs_integral_windingForm_add_le`: the curvature and the
  zeros.
* `SeibergWitten.VortexPosition.integral_fderiv_mul_connectionCurvature`: the curvature is closed.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.VortexPosition

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The product of a function of compact support and a function that is continuous near it. -/
theorem integrable_mul_of_tsupport_subset [IsLocallyFiniteMeasure μ] {f g : E → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) (hg : ContinuousOn g U) :
    Integrable (fun p => f p * g p) μ :=
  (integrableOn_iff_integrable_of_support_subset (s := tsupport f)
    fun _ hp => subset_tsupport f (left_ne_zero_of_mul hp)).1
      ((hf.continuousOn.mul (hg.mono hs)).integrableOn_compact hc)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The product of the norm of a function of compact support and a function that is continuous near
it. -/
theorem integrable_norm_mul_of_tsupport_subset [IsLocallyFiniteMeasure μ] {F : Type*}
    [NormedAddCommGroup F] {f : E → F} {g : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) (hg : ContinuousOn g U) : Integrable (fun p => ‖f p‖ * g p) μ :=
  integrable_mul_of_tsupport_subset hf.norm hc.norm
    ((closure_mono (Function.support_subset_iff'.2 fun p hp => by
      rw [Function.notMem_support.1 hp, norm_zero])).trans hs) hg

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product of a smooth function and a function that is smooth near its support. -/
theorem contDiff_smul_of_tsupport_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : E → ℝ} {g : E → F} (hf : ContDiff ℝ n f) (hU : IsOpen U)
    (hs : tsupport f ⊆ U) (hg : ContDiffOn ℝ n g U) : ContDiff ℝ n fun p => f p • g p :=
  contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport f
    · exact hf.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds (hs hp)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      rw [hq, Pi.zero_apply, zero_smul]

/-- Integration by parts with a function of compact support. -/
theorem integral_mul_fderiv_of_tsupport_subset {f g : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hU : IsOpen U) (hs : tsupport f ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (v : E) : ∫ p, f p * fderiv ℝ g p v ∂μ = -∫ p, fderiv ℝ f p v * g p ∂μ := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_tsupport_subset ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const) (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
      hg.continuousOn
  · exact integrable_mul_of_tsupport_subset hf.continuous hc hs
      ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  · exact integrable_mul_of_tsupport_subset hf.continuous hc hs hg.continuousOn
  · exact fun p _ => hf.differentiable one_ne_zero p
  · exact fun p hp => (hg.contDiffAt (hU.mem_nhds (hs hp))).differentiableAt one_ne_zero

/-- Integration by parts with a vector field of compact support. -/
theorem exists_abs_integral_fderiv_apply_le (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C, 0 ≤ C ∧ ∀ {U : Set E} {V : E → E} {G : E → ℝ}, IsOpen U → ContDiff ℝ 1 V →
      HasCompactSupport V → tsupport V ⊆ U → ContDiffOn ℝ 1 G U →
        |∫ p, fderiv ℝ G p (V p) ∂μ| ≤ C * ∫ p, ‖fderiv ℝ V p‖ * |G p| ∂μ := by
  let b := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖c i‖ * ‖b i‖, by positivity, fun {U V G} hU hV hVc hs hG => ?_⟩
  have hcV (i) : ContDiff ℝ 1 fun p => c i (V p) := (c i).contDiff.comp hV
  have hcc (i) : HasCompactSupport fun p => c i (V p) := hVc.comp_left (map_zero _)
  have hcs (i) : tsupport (fun p => c i (V p)) ⊆ U :=
    (closure_mono (Function.support_subset_iff'.2 fun p hp => by
      simp [Function.notMem_support.1 hp])).trans hs
  have h1 (p : E) : fderiv ℝ G p (V p) = ∑ i, c i (V p) * fderiv ℝ G p (b i) := by
    conv_lhs => rw [← b.sum_repr (V p), map_sum]
    simp [c]
  have h2 : Integrable (fun p => ‖fderiv ℝ V p‖ * |G p|) μ :=
    integrable_norm_mul_of_tsupport_subset (hV.continuous_fderiv one_ne_zero) (hVc.fderiv ℝ)
      ((tsupport_fderiv_subset ℝ).trans hs) hG.continuousOn.abs
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_mul_of_tsupport_subset (hcV i).continuous (hcc i)
    (hcs i) ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const),
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [integral_mul_fderiv_of_tsupport_subset (hcV i) (hcc i) hU (hcs i) hG, abs_neg,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h2.const_mul _) (.of_forall fun p => ?_)
  have h3 : fderiv ℝ (fun p => c i (V p)) p = (c i).comp (fderiv ℝ V p) :=
    ((c i).hasFDerivAt.comp p (hV.differentiable one_ne_zero p).hasFDerivAt).fderiv
  rw [h3, norm_mul, Real.norm_eq_abs (G p), ← mul_assoc]
  gcongr
  refine ((c i).le_opNorm _).trans ?_
  rw [mul_assoc, mul_comm ‖b i‖]
  gcongr
  exact (fderiv ℝ V p).le_opNorm _

end Parts

theorem abs_cutInverse_le (t : ℝ) : |cutInverse t| ≤ 2 := by
  rw [cutInverse]
  rcases le_or_gt t (5 / 8) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, abs_zero]
    exact zero_le_two
  · rw [abs_of_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (by linarith)),
      div_le_iff₀ (by linarith)]
    linarith [Real.smoothTransition.le_one (8 * t - 5)]

theorem abs_cutLog_le (t : ℝ) : |cutLog t| ≤ 2 * |1 - t| := by
  rw [abs_sub_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := cutInverse)
    fun u _ => abs_cutInverse_le u

/-- The derivative of the phase of a section along a vector, cut off near the zeros. -/
def phaseAlong (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (y p : ℂ × ℂ) : ℝ :=
  cutInverse (‖w p‖ ^ 2) * (conj (w p) * covariantDeriv A w p y).im

variable {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

theorem contDiffOn_phaseAlong (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U)
    (y : ℂ × ℂ) : ContDiffOn ℝ ∞ (phaseAlong w A y) U :=
  (((contDiffOn_sectionForm hU hw hA).clm_apply contDiffOn_const).add
    (hA.clm_apply (contDiffOn_const (c := y)))).congr fun p _ => by
      rw [sectionForm_apply, sub_add_cancel, phaseAlong]

/-- The curvature and the two-form of the zeros. -/
private theorem windingForm_add_eq (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) {p : ℂ × ℂ} (hp : p ∈ U) (x y : ℂ × ℂ) :
    2 * π * windingForm w A p ![x, y] + connectionCurvature A p x y =
      fderiv ℝ (phaseAlong w A y) p x - fderiv ℝ (phaseAlong w A x) p y := by
  have h1 := ((contDiffOn_sectionForm hU hw hA).contDiffAt (hU.mem_nhds hp)).differentiableAt
    (by simp)
  have h2 := (hA.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h3 (y v : ℂ × ℂ) : fderiv ℝ (phaseAlong w A y) p v =
      fderiv ℝ (sectionForm w A) p v y + fderiv ℝ A p v y := by
    have h4 : phaseAlong w A y = fun p => sectionForm w A p y + A p y := by
      ext p
      rw [sectionForm_apply, sub_add_cancel, phaseAlong]
    have h5 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const y p)).add
      (h2.hasFDerivAt.clm_apply (hasFDerivAt_const y p))
    rw [h4, show fderiv ℝ (fun p => sectionForm w A p y + A p y) p = _ from h5.fderiv]
    simp
  rw [windingForm_apply h1, connectionCurvature, h3, h3]
  ring

/-- The derivative of the phase and that of the length. -/
theorem phaseAlong_add_eq {p : ℂ × ℂ} (hw : DifferentiableAt ℝ w p) (x y : ℂ × ℂ) :
    phaseAlong w A y p + 1 / 2 * fderiv ℝ (fun q => cutLog (‖w q‖ ^ 2)) p x =
      cutInverse (‖w p‖ ^ 2) *
        (conj (w p) * (covariantDeriv A w p x - I * covariantDeriv A w p y)).re := by
  have h1 := (hasDerivAt_cutLog (‖w p‖ ^ 2)).comp_hasFDerivAt p hw.hasFDerivAt.norm_sq
  have h2 : fderiv ℝ (fun q => cutLog (‖w q‖ ^ 2)) p x =
      cutInverse (‖w p‖ ^ 2) * (2 * (conj (w p) * covariantDeriv A w p x).re) := by
    rw [show fderiv ℝ (fun q => cutLog (‖w q‖ ^ 2)) p = _ from h1.fderiv]
    simp [covariantDeriv, Complex.inner]
    exact .inl (by ring)
  rw [phaseAlong, h2]
  simp
  ring

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r : ℝ}

/-- The derivative of the phase is that of the length along `i x`, up to a bounded error. -/
private theorem abs_phaseAlong_add_le (h : IsVortexSection J K r U w A) (hU : IsOpen U) {p : ℂ × ℂ}
    (hp : p ∈ U) (y : ℂ × ℂ) :
    |phaseAlong w A y p + 1 / 2 * fderiv ℝ (fun q => cutLog (‖w q‖ ^ 2)) p (J p y)| ≤
      4 * |K| * ‖y‖ := by
  rw [phaseAlong_add_eq ((h.contDiffOn.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)),
    abs_mul]
  have h3 := (abs_re_le_norm (conj (w p) *
    (covariantDeriv A w p (J p y) - I * covariantDeriv A w p y))).trans_eq (norm_mul _ _)
  rw [norm_conj] at h3
  have h4 := mul_le_mul (h.norm_le p hp) ((h.norm_sub_le p hp y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg y))) (norm_nonneg _) zero_le_two
  exact (mul_le_mul (abs_cutInverse_le _) (h3.trans h4) (abs_nonneg _) zero_le_two).trans_eq
    (by ring)

/-- The derivative of the almost complex structure. -/
theorem _root_.EmbeddedContact.IsNearlyStandard.norm_fderiv_le (hJ : IsNearlyStandard J K U)
    (hU : IsOpen U) {p : ℂ × ℂ} (hp : p ∈ U) : ‖fderiv ℝ J p‖ ≤ |K| :=
  norm_fderiv_le_of_lip' ℝ (abs_nonneg K) (by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (hJ.norm_sub_le q p hq hp).trans (by gcongr; exact le_abs_self K))

private theorem norm_fderiv_smul_le (hJ : IsNearlyStandard J K U) (hJs : ContDiffOn ℝ ∞ J U)
    (hU : IsOpen U) {h : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h) {p : ℂ × ℂ} (hp : p ∈ U) (x y : ℂ × ℂ) :
    ‖fderiv ℝ (fun q => fderiv ℝ h q x • J q y) p‖ ≤
      ‖x‖ * ‖y‖ * (|K| * ‖fderiv ℝ h p‖ + 2 * ‖fderiv ℝ (fderiv ℝ h) p‖) := by
  have h1 := ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt.clm_apply
    (hasFDerivAt_const x p)
  have h2 := ((hJs.contDiffAt (hU.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y p)
  rw [show fderiv ℝ (fun q => fderiv ℝ h q x • J q y) p = _ from (h1.smul h2).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h3 : ‖fderiv ℝ h p x • fderiv ℝ J p v y‖ ≤ ‖fderiv ℝ h p‖ * ‖x‖ * (|K| * ‖v‖ * ‖y‖) := by
    rw [norm_smul]
    refine mul_le_mul ((fderiv ℝ h p).le_opNorm x) (((fderiv ℝ J p v).le_opNorm y).trans ?_)
      (norm_nonneg _) (by positivity)
    gcongr
    exact (fderiv ℝ J p).le_of_opNorm_le (hJ.norm_fderiv_le hU hp) v
  have h4 : ‖fderiv ℝ (fderiv ℝ h) p v x • J p y‖ ≤
      ‖fderiv ℝ (fderiv ℝ h) p‖ * ‖v‖ * ‖x‖ * (2 * ‖y‖) := by
    rw [norm_smul]
    refine mul_le_mul (((fderiv ℝ (fderiv ℝ h) p v).le_opNorm x).trans ?_)
      ((hJ.norm_apply_le hp y).trans ?_) (norm_nonneg _) (by positivity)
    · gcongr
      exact (fderiv ℝ (fderiv ℝ h) p).le_opNorm v
    · gcongr
      norm_num
  simp
  refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans_eq (by ring))

private theorem exists_abs_integral_fderiv_mul_le (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {J r U w A} {h : ℂ × ℂ → ℝ}, IsOpen U → ContDiffOn ℝ ∞ J U → IsNearlyStandard J K U →
    IsVortexSection J K r U w A → ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ U → ∀ x y,
      |∫ p, fderiv ℝ h p x * phaseAlong w A y p| ≤ C * ‖x‖ * ‖y‖ *
        ∫ p, (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2|) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C₁, hC₁, hdiv⟩ := exists_abs_integral_fderiv_apply_le (volume : Measure (ℂ × ℂ))
  refine ⟨4 * |K| + C₁ * (10 + 10 * |K|), by positivity,
    fun {J r U w A h} hU hJs hJ hw hh hc hs x y => ?_⟩
  let G (p : ℂ × ℂ) : ℝ := cutLog (‖w p‖ ^ 2)
  let V (p : ℂ × ℂ) : ℂ × ℂ := fderiv ℝ h p x • J p y
  have hG : ContDiffOn ℝ 1 G U :=
    (contDiff_cutLog.comp_contDiffOn (ContDiffOn.norm_sq ℝ hw.contDiffOn)).of_le (by simp)
  have hhx : ContDiff ℝ ∞ fun p => fderiv ℝ h p x :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hhs : tsupport (fun p => fderiv ℝ h p x) ⊆ U := (tsupport_fderiv_apply_subset ℝ x).trans hs
  have hhc : HasCompactSupport fun p => fderiv ℝ h p x := hc.fderiv_apply ℝ x
  have hJy : ContDiffOn ℝ ∞ (fun p => J p y) U := hJs.clm_apply contDiffOn_const
  have hV : ContDiff ℝ 1 V :=
    (contDiff_smul_of_tsupport_subset hhx hU hhs hJy).of_le (by simp)
  have hVs : tsupport V ⊆ tsupport h := (closure_mono (Function.support_subset_iff'.2 fun p hp => by
    simp [V, Function.notMem_support.1 hp])).trans (tsupport_fderiv_apply_subset ℝ x)
  have h1 := hdiv hU hV (hc.of_isClosed_subset isClosed_closure hVs) (hVs.trans hs) hG
  have hi1 : Integrable fun p => fderiv ℝ h p x * phaseAlong w A y p :=
    integrable_mul_of_tsupport_subset hhx.continuous hhc hhs
      (contDiffOn_phaseAlong hU hw.contDiffOn hw.contDiffOn_form y).continuousOn
  have hi2 : Integrable fun p => fderiv ℝ G p (V p) := by
    simp only [V, map_smul, smul_eq_mul]
    exact integrable_mul_of_tsupport_subset hhx.continuous hhc hhs
      ((hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hJy.continuousOn)
  have hi3 : Integrable fun p => ‖fderiv ℝ h p‖ := (hh.continuous_fderiv
    (by simp)).norm.integrable_of_hasCompactSupport (hc.fderiv ℝ).norm
  have hi4 : Integrable fun p => ‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2| :=
    integrable_norm_mul_of_tsupport_subset
      ((hh.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp))
      ((hc.fderiv ℝ).fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans
        ((tsupport_fderiv_subset ℝ).trans hs))
      (continuousOn_const.sub (hw.contDiffOn.continuousOn.norm.pow 2)).abs
  have h2 : |∫ p, (fderiv ℝ h p x * phaseAlong w A y p + 1 / 2 * fderiv ℝ G p (V p))| ≤
      4 * |K| * ‖x‖ * ‖y‖ * ∫ p, ‖fderiv ℝ h p‖ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi3.const_mul _) (.of_forall fun p => ?_)
    have e : fderiv ℝ h p x * phaseAlong w A y p + 1 / 2 * fderiv ℝ G p (V p) =
        fderiv ℝ h p x * (phaseAlong w A y p + 1 / 2 * fderiv ℝ G p (J p y)) := by
      simp only [V, map_smul, smul_eq_mul]
      ring
    rw [e, norm_mul]
    by_cases hp : p ∈ tsupport h
    · exact (mul_le_mul ((fderiv ℝ h p).le_opNorm x) (abs_phaseAlong_add_le hw hU (hs hp) y)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [fderiv_of_notMem_tsupport ℝ hp]
      simp
  have h3 : ∫ p, ‖fderiv ℝ V p‖ * |G p| ≤ ‖x‖ * ‖y‖ * (6 * |K| * (∫ p, ‖fderiv ℝ h p‖) +
      4 * ∫ p, ‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2|) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi3.const_mul _)
      (hi4.const_mul _), ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun p => by positivity)
      (((hi3.const_mul _).add (hi4.const_mul _)).const_mul _) (.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport h
    swap
    · simp only [fderiv_of_notMem_tsupport ℝ fun h' => hp (hVs h'), norm_zero, zero_mul]
      positivity
    have h4 := norm_fderiv_smul_le hJ hJs hU hh (hs hp) x y
    have h5 := hw.norm_le p (hs hp)
    have h6 : |1 - ‖w p‖ ^ 2| ≤ 3 := abs_le.2 ⟨by nlinarith [norm_nonneg (w p)],
      by nlinarith [norm_nonneg (w p)]⟩
    have h7 : |K| * ‖fderiv ℝ h p‖ * |1 - ‖w p‖ ^ 2| ≤ |K| * ‖fderiv ℝ h p‖ * 3 := by gcongr
    calc _ ≤ ‖x‖ * ‖y‖ * (|K| * ‖fderiv ℝ h p‖ + 2 * ‖fderiv ℝ (fderiv ℝ h) p‖) *
          (2 * |1 - ‖w p‖ ^ 2|) := mul_le_mul h4 (abs_cutLog_le _) (abs_nonneg _) (by positivity)
      _ = ‖x‖ * ‖y‖ * (2 * (|K| * ‖fderiv ℝ h p‖ * |1 - ‖w p‖ ^ 2|) +
          4 * (‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [integral_add hi1 (hi2.const_mul _), integral_const_mul] at h2
  rw [integral_add hi3 hi4]
  have h4 : 0 ≤ ∫ p, ‖fderiv ℝ h p‖ := integral_nonneg fun _ => norm_nonneg _
  have h5 : 0 ≤ ∫ p, ‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2| :=
    integral_nonneg fun _ => by positivity
  have h6 := h1.trans (mul_le_mul_of_nonneg_left h3 hC₁)
  generalize (∫ p, ‖fderiv ℝ h p‖) = a at *
  generalize (∫ p, ‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2|) = b at *
  generalize (∫ p, fderiv ℝ G p (V p)) = c at *
  generalize (∫ p, fderiv ℝ h p x * phaseAlong w A y p) = d at *
  have h7 := abs_sub (d + 1 / 2 * c) (1 / 2 * c)
  rw [add_sub_cancel_right, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h7
  have h8 : 0 ≤ C₁ * (‖x‖ * ‖y‖) * ((10 + 7 * |K|) * a + 8 * b + 10 * |K| * b) := by positivity
  have h9 : 0 ≤ |K| * (‖x‖ * ‖y‖) * b := by positivity
  linarith

/-- The curvature and the two-form of the zeros in terms of the phase. -/
theorem integral_mul_windingForm_add (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) {h : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ U) (x y : ℂ × ℂ) :
    ∫ p, h p * (2 * π * windingForm w A p ![x, y] + connectionCurvature A p x y) =
      (∫ p, fderiv ℝ h p y * phaseAlong w A x p) - ∫ p, fderiv ℝ h p x * phaseAlong w A y p := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hp (y) := (contDiffOn_phaseAlong hU hw hA y).of_le (m := 1) (by simp)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by simp)
  have hi (x y) : Integrable fun p => h p * fderiv ℝ (phaseAlong w A y) p x :=
    integrable_mul_of_tsupport_subset hh.continuous hc hs
      (((hp y).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  rw [← neg_sub_neg, ← integral_mul_fderiv_of_tsupport_subset hh1 hc hU hs (hp x),
    ← integral_mul_fderiv_of_tsupport_subset hh1 hc hU hs (hp y), ← integral_sub (hi x y) (hi y x)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport h
  · simp only [windingForm_add_eq hU hw hA (hs hp), mul_sub]
  · simp [image_eq_zero_of_notMem_tsupport hp]

/-- **The curvature** of a vortex section is near the two-form of its zeros as a distribution, up to
the sign. -/
theorem exists_abs_integral_windingForm_add_le (K : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {J r U w A} {h : ℂ × ℂ → ℝ}, IsOpen U → ContDiffOn ℝ ∞ J U → IsNearlyStandard J K U →
    IsVortexSection J K r U w A → ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ U → ∀ x y,
      |∫ p, h p * (2 * π * windingForm w A p ![x, y] + connectionCurvature A p x y)| ≤
        C * ‖x‖ * ‖y‖ *
          ∫ p, (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ * |1 - ‖w p‖ ^ 2|) := by
  obtain ⟨C, hC, hphase⟩ := exists_abs_integral_fderiv_mul_le K
  refine ⟨2 * C, by positivity, fun {J r U w A h} hU hJs hJ hw hh hc hs x y => ?_⟩
  have h2 := hphase hU hJs hJ hw hh hc hs x y
  have h3 := hphase hU hJs hJ hw hh hc hs y x
  rw [integral_mul_windingForm_add hU hw.contDiffOn hw.contDiffOn_form hh hc hs]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **The curvature is closed**, as a distribution. -/
theorem integral_fderiv_mul_connectionCurvature (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {h : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (hs : tsupport h ⊆ U)
    (x y z : ℂ × ℂ) : ∫ p, fderiv ℝ h p x * connectionCurvature A p y z =
      (∫ p, fderiv ℝ h p y * connectionCurvature A p x z) -
        ∫ p, fderiv ℝ h p z * connectionCurvature A p x y := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hv (v : ℂ × ℂ) : ContDiff ℝ ∞ fun p => fderiv ℝ h p v :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hvs (v : ℂ × ℂ) : tsupport (fun p => fderiv ℝ h p v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hAc (v : ℂ × ℂ) : ContDiffOn ℝ 1 (fun p => A p v) U :=
    (hA.clm_apply contDiffOn_const).of_le (by simp)
  have hi (u v w : ℂ × ℂ) : Integrable fun p => fderiv ℝ h p u * fderiv ℝ (fun p => A p w) p v :=
    integrable_mul_of_tsupport_subset (hv u).continuous (hc.fderiv_apply ℝ u) (hvs u)
      (((hAc w).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have h1 (u v w : ℂ × ℂ) : ∫ p, fderiv ℝ h p u * connectionCurvature A p v w =
      (∫ p, fderiv ℝ (fderiv ℝ h) p w u * A p v) - ∫ p, fderiv ℝ (fderiv ℝ h) p v u * A p w := by
    have h2 (v w : ℂ × ℂ) : ∫ p, fderiv ℝ h p u * fderiv ℝ (fun p => A p w) p v =
        -∫ p, fderiv ℝ (fderiv ℝ h) p v u * A p w := by
      rw [integral_mul_fderiv_of_tsupport_subset ((hv u).of_le (by simp)) (hc.fderiv_apply ℝ u) hU
        (hvs u) (hAc w)]
      refine congrArg _ (integral_congr_ae (.of_forall fun p => ?_))
      have h3 := ((hh.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const u p)
      simp [h3.fderiv]
    have h3 : ∫ p, fderiv ℝ h p u * connectionCurvature A p v w =
        (∫ p, fderiv ℝ h p u * fderiv ℝ (fun p => A p w) p v) -
          ∫ p, fderiv ℝ h p u * fderiv ℝ (fun p => A p v) p w := by
      rw [← integral_sub (hi u v w) (hi u w v)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      by_cases hp : p ∈ tsupport h
      · have h4 (w : ℂ × ℂ) := (((hA.contDiffAt (hU.mem_nhds (hs hp))).differentiableAt
          (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
        simp [h4, connectionCurvature, mul_sub]
      · simp [fderiv_of_notMem_tsupport ℝ hp]
    rw [h3, h2, h2]
    ring
  have h2 (u v w : ℂ × ℂ) : ∫ p, fderiv ℝ (fderiv ℝ h) p u v * A p w =
      ∫ p, fderiv ℝ (fderiv ℝ h) p v u * A p w :=
    integral_congr_ae (.of_forall fun p => by
      simp only [((hh.contDiffAt (x := p)).of_le (m := 2)
        (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) |>.eq u v])
  rw [h1, h1, h1, h2 x y, h2 x z, h2 y z]
  ring

end SeibergWitten.VortexPosition
