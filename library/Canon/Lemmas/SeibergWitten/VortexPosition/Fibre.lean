/-
The closed two-form of the zeros of a nearly holomorphic section, on a complex line.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionForm
import Canon.Lemmas.SeibergWitten.PlaneVortex.Flux
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The zeros of a section on a complex line

The integral of the two-form of the zeros of a section against a function on the complex line of the
points `(l z, z)`. If the section is nearly holomorphic, and the function vanishes near its zeros,
then this depends up to a small error only on the length of the section: the two-form is nearly a
Laplacian.

## Main definitions

* `SeibergWitten.VortexPosition.cutLog`: the logarithm, cut off smoothly near zero.
* `SeibergWitten.VortexPosition.lineForm`: the one-form of a section on a complex line.

## Main result

* `SeibergWitten.VortexPosition.norm_integral_windingForm_sub_le`: the integral off the zeros.
-/

open Complex EmbeddedContact MeasureTheory Metric Set Topology
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Interval Laplacian

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The logarithm, cut off smoothly near zero. -/
def cutLog (t : ℝ) : ℝ := ∫ s in 1..t, cutInverse s

theorem hasDerivAt_cutLog (t : ℝ) : HasDerivAt cutLog (cutInverse t) t :=
  have h1 : Continuous cutInverse := contDiff_cutInverse.continuous
  intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
    (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt

theorem contDiff_cutLog : ContDiff ℝ ∞ cutLog := by
  have h1 : deriv cutLog = cutInverse := funext fun t => (hasDerivAt_cutLog t).deriv
  exact contDiff_infty_iff_deriv.2
    ⟨fun t => (hasDerivAt_cutLog t).differentiableAt, h1 ▸ contDiff_cutInverse⟩

theorem cutLog_eq_log {t : ℝ} (ht : 3 / 4 ≤ t) : cutLog t = Real.log t := by
  have h1 : ∀ s ∈ [[1, t]], cutInverse s = s⁻¹ := fun s hs => by
    have h2 : 3 / 4 ≤ s := (le_min (by norm_num) ht).trans hs.1
    rw [cutInverse, Real.smoothTransition.one_of_one_le (by linarith), one_div]
  rw [cutLog, intervalIntegral.integral_congr h1, integral_inv_of_pos one_pos
      (lt_of_lt_of_le (by norm_num) ht),
    div_one]

variable {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {l z : ℂ}

/-- The one-form of a section on the complex line of the points `(l z, z)`, as a complex
function. -/
def lineForm (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (l z : ℂ) : ℂ :=
  sectionForm w A (l * z, z) (l, 1) + I * sectionForm w A (l * z, z) (l * I, I)

private theorem hasFDerivAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℂ × ℂ → V} (hF : DifferentiableAt ℝ F (l * z, z)) :
    HasFDerivAt (fun y => F (l * y, y)) ((fderiv ℝ F (l * z, z)).comp
      ((ContinuousLinearMap.mul ℝ ℂ l).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
  HasFDerivAt.comp (g := F) (f := fun y => (l * y, y)) z hF.hasFDerivAt
    ((ContinuousLinearMap.mul ℝ ℂ l).prod (ContinuousLinearMap.id ℝ ℂ)).hasFDerivAt

theorem contDiffOn_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℂ × ℂ → V}
    (hF : ContDiffOn ℝ ∞ F U) (l : ℂ) :
    ContDiffOn ℝ ∞ (fun y => F (l * y, y)) {y | (l * y, y) ∈ U} :=
  hF.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_id).contDiffOn fun _ hy => hy

theorem isOpen_line (hU : IsOpen U) (l : ℂ) : IsOpen {y | (l * y, y) ∈ U} :=
  hU.preimage ((continuous_const_mul l).prodMk continuous_id)

theorem contDiffOn_lineForm (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hA : ContDiffOn ℝ ∞ A U)
    (l : ℂ) : ContDiffOn ℝ ∞ (lineForm w A l) {y | (l * y, y) ∈ U} := by
  have h1 := contDiffOn_line (contDiffOn_sectionForm hU hw hA) l
  exact (ofRealCLM.contDiff.comp_contDiffOn (h1.clm_apply contDiffOn_const)).add
    (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn (h1.clm_apply contDiffOn_const)))

/-- The two-form of the zeros on a complex line. -/
theorem two_pi_mul_windingForm_line (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) (hz : (l * z, z) ∈ U) :
    2 * Real.pi * windingForm w A (l * z, z) ![(l, 1), (l * I, I)] =
      2 * (wirtinger (lineForm w A l) z).im := by
  have h1 := ((contDiffOn_sectionForm hU hw hA).contDiffAt (hU.mem_nhds hz)).differentiableAt
    (by simp)
  have h2 (x : ℂ × ℂ) : HasFDerivAt (fun y => (sectionForm w A (l * y, y) x : ℂ)) _ z :=
    ofRealCLM.hasFDerivAt.comp z ((hasFDerivAt_line h1).clm_apply (hasFDerivAt_const x z))
  have h3 : HasFDerivAt (lineForm w A l) _ z := (h2 (l, 1)).add ((h2 (l * I, I)).const_mul I)
  rw [windingForm_apply h1, wirtinger, h3.fderiv]
  simp
  ring

/-- The derivative of a function of the length of a function. -/
private theorem wirtingerBar_comp_norm_sq {v : ℂ → ℂ} (hv : DifferentiableAt ℝ v z) {g : ℝ → ℝ}
    {c : ℝ} (hg : HasDerivAt g c (‖v z‖ ^ 2)) : wirtingerBar (fun y => (g (‖v y‖ ^ 2) : ℂ)) z =
      c * (conj (v z) * wirtingerBar v z + v z * conj (wirtinger v z)) := by
  have h1 : HasFDerivAt (fun y => (g (‖v y‖ ^ 2) : ℂ)) _ z :=
    ofRealCLM.hasFDerivAt.comp z (hg.comp_hasFDerivAt z hv.hasFDerivAt.norm_sq)
  refine (eq_wirtinger_of_fderiv_apply
    (a := c * conj (conj (v z) * wirtingerBar v z + v z * conj (wirtinger v z))) fun x => ?_).2
  have h2 : ((2 * (fderiv ℝ v z x * conj (v z)).re : ℝ) : ℂ) =
      fderiv ℝ v z x * conj (v z) + conj (fderiv ℝ v z x) * v z := by
    rw [← add_conj, map_mul, conj_conj]
  rw [fderiv_apply_eq] at h2
  rw [h1.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    Complex.inner, ofRealCLM_apply, smul_eq_mul, fderiv_apply_eq, nsmul_eq_mul]
  push_cast at h2 ⊢
  simp only [map_add, map_mul, conj_conj] at h2 ⊢
  linear_combination (c : ℂ) * h2

/-- The one-form of a nearly holomorphic section on a complex line, off the zeros. -/
private theorem lineForm_eq (hw : DifferentiableAt ℝ w (l * z, z)) (h0 : w (l * z, z) ≠ 0) :
    lineForm w A l z = I * wirtingerBar (fun y => (cutLog (‖w (l * y, y)‖ ^ 2) : ℂ)) z -
      2 * I * (wirtingerBar (fun y => w (l * y, y)) z * (w (l * z, z))⁻¹) +
        (cutInverse (‖w (l * z, z)‖ ^ 2) * ‖w (l * z, z)‖ ^ 2 - 1) * (w (l * z, z))⁻¹ *
          (covariantDeriv A w (l * z, z) (l * I, I) -
            I * covariantDeriv A w (l * z, z) (l, 1)) := by
  have h1 := hasFDerivAt_line hw
  have h2 (x : ℂ) : fderiv ℝ w (l * z, z) (l * x, x) = fderiv ℝ (fun y => w (l * y, y)) z x := by
    rw [h1.fderiv]
    rfl
  have h3 := h2 1
  rw [mul_one] at h3
  have h4 : ((‖w (l * z, z)‖ : ℂ)) ^ 2 = conj (w (l * z, z)) * w (l * z, z) := by
    rw [← conj_mul']
  rw [wirtingerBar_comp_norm_sq h1.differentiableAt (hasDerivAt_cutLog _), lineForm]
  simp only [sectionForm_apply, covariantDeriv, h2, h3, fderiv_apply_one_eq, fderiv_apply_I_eq]
  push_cast
  simp only [im_eq_sub_conj, map_mul, map_add, map_sub, conj_I, conj_ofReal, conj_conj, h4]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

/-- The mixed derivatives agree. -/
private theorem wirtinger_wirtingerBar {v : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hv : ContDiffOn ℝ ∞ v U) (hz : z ∈ U) :
    wirtinger (wirtingerBar v) z = wirtingerBar (wirtinger v) z := by
  have h1 := (hv.contDiffAt (hU.mem_nhds hz)).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have h2 : wirtinger (fun y => conj (v y)) =ᶠ[𝓝 z] fun y => conj (wirtingerBar v y) := by
    filter_upwards [hU.mem_nhds hz] with y hy using
      (wirtinger_conj ((hv.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))).1
  have h3 : Δ (fun y => conj (v y)) z = conj (Δ v z) :=
    h1.laplacian_CLM_comp_left (l := conjCLE.toContinuousLinearMap)
  rw [laplacian_eq_wirtinger h1, laplacian_eq_wirtinger (f := fun y => conj (v y))
    (conjCLE.contDiff.contDiffAt.comp z h1), (wirtinger_congr h2).2, (wirtinger_conj
      (((contDiffOn_wirtinger hU hv).2.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).2,
    map_mul, Complex.conj_ofNat] at h3
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ (by norm_num) h3)

/-- The Laplacian of the logarithm of the length of a function. -/
private theorem wirtingerBar_wirtinger_log_norm {v : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hv : ContDiffOn ℝ ∞ v U) (h0 : ∀ y ∈ U, v y ≠ 0) (hz : z ∈ U) :
    wirtingerBar (wirtinger fun y => (Real.log ‖v y‖ : ℂ)) z =
      (wirtinger (fun y => wirtingerBar v y * (v y)⁻¹) z).re := by
  have hd {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) {y : ℂ} (hy : y ∈ U) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 := contDiffOn_wirtinger hU hv
  have h2 : ContDiffOn ℝ ∞ (fun y => (v y)⁻¹) U := hv.inv h0
  have h3 : wirtinger (fun y => (Real.log ‖v y‖ : ℂ)) =ᶠ[𝓝 z] fun y =>
      2⁻¹ * (wirtinger v y * (v y)⁻¹ + conj (wirtingerBar v y * (v y)⁻¹)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    have h3 : DifferentiableAt ℝ (fun x : ℂ => (Real.log ‖x‖ : ℂ)) (v y) :=
      ofRealCLM.differentiableAt.comp _ (((contDiffAt_norm ℝ (h0 y hy)).differentiableAt
        one_ne_zero).log (norm_ne_zero_iff.2 (h0 y hy)))
    have h4 := (wirtinger_comp h3 (hd hv hy)).1
    rw [(wirtinger_log_norm (h0 y hy)).1, (wirtinger_log_norm (h0 y hy)).2] at h4
    refine h4.trans ?_
    simp only [map_mul, map_inv₀, mul_inv]
    ring
  have h5 := hd (h1.1.mul h2) hz
  have h6 := hd (h1.2.mul h2) hz
  have h7 : DifferentiableAt ℝ (fun y => conj (wirtingerBar v y * (v y)⁻¹)) z :=
    conjCLE.differentiableAt.comp z h6
  -- the derivatives of the inverse
  have h8 := wirtinger_mul (hd hv hz) (hd h2 hz)
  have h9 : (fun y => v y * (v y)⁻¹) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hU.mem_nhds hz] with y hy using mul_inv_cancel₀ (h0 y hy)
  have h10 := wirtinger_of_differentiableAt (f := fun _ => 1) (z := z) (differentiableAt_const 1)
  rw [(wirtinger_congr h9).1, (wirtinger_congr h9).2, h10.1, h10.2, deriv_const] at h8
  have h11 : wirtingerBar (fun y => wirtinger v y * (v y)⁻¹) z =
      wirtinger (fun y => wirtingerBar v y * (v y)⁻¹) z := by
    rw [(wirtinger_mul (hd h1.1 hz) (hd h2 hz)).2, (wirtinger_mul (hd h1.2 hz) (hd h2 hz)).1,
      wirtinger_wirtingerBar hU hv hz]
    refine congrArg _ (mul_left_cancel₀ (h0 z hz) ?_)
    linear_combination wirtingerBar v z * h8.1 - wirtinger v z * h8.2
  rw [(wirtinger_congr h3).2, (wirtinger_const_mul _ (h5.fun_add h7)).2, (wirtinger_add h5 h7).2,
    h11, (wirtinger_conj h6).2, re_eq_add_conj]
  ring

/-- **The two-form of the zeros** of a nearly holomorphic section on a complex line, off the zeros:
up to the error it is a Laplacian. -/
theorem norm_integral_windingForm_sub_le (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    (hA : ContDiffOn ℝ ∞ A U) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hc : HasCompactSupport X)
    (hs : ∀ z ∈ tsupport X, (l * z, z) ∈ U) {m δ : ℝ} (hm : 0 < m)
    (hv : ∀ z ∈ tsupport X, m ≤ ‖w (l * z, z)‖) (he : ∀ z ∈ tsupport X,
      ‖covariantDeriv A w (l * z, z) (l * I, I) - I * covariantDeriv A w (l * z, z) (l, 1)‖ ≤ δ) :
    ‖(∫ z, (2 * Real.pi * windingForm w A (l * z, z) ![(l, 1), (l * I, I)] : ℝ) * X z) -
      2 * ∫ z, (cutLog (‖w (l * z, z)‖ ^ 2) - 2 * Real.log ‖w (l * z, z)‖ : ℝ) *
        wirtinger (wirtingerBar X) z‖ ≤
          δ / m * ∫ z, (‖wirtinger X z‖ + ‖wirtingerBar X z‖) := by
  set v : ℂ → ℂ := fun y => w (l * y, y) with hvdef
  have hvs : ContDiffOn ℝ ∞ v {y | (l * y, y) ∈ U} := contDiffOn_line hw l
  set O : Set ℂ := {y | (l * y, y) ∈ U} ∩ v ⁻¹' {0}ᶜ with hOdef
  have hO : IsOpen O := hvs.continuousOn.isOpen_inter_preimage
    (isOpen_line hU l) isOpen_compl_singleton
  have hOU : O ⊆ {y | (l * y, y) ∈ U} := inter_subset_left
  have h0 : ∀ y ∈ O, v y ≠ 0 := fun y hy => hy.2
  have hsO : tsupport X ⊆ O := fun z hz => ⟨hs z hz, norm_pos_iff.1 (hm.trans_le (hv z hz))⟩
  have hd {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f O) {y : ℂ} (hy : y ∈ O) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  set g : ℂ → ℂ := fun y => (cutLog (‖v y‖ ^ 2) : ℂ) with hg
  have hgs : ContDiffOn ℝ ∞ g O := ofRealCLM.contDiff.comp_contDiffOn
    (contDiff_cutLog.comp_contDiffOn ((hvs.mono hOU).norm_sq ℝ))
  set L : ℂ → ℂ := fun y => (Real.log ‖v y‖ : ℂ) with hL
  have hLs : ContDiffOn ℝ ∞ L O := ofRealCLM.contDiff.comp_contDiffOn
    (((hvs.mono hOU).norm ℝ h0).log fun y hy => norm_ne_zero_iff.2 (h0 y hy))
  set k : ℂ → ℂ := fun y => wirtingerBar v y * (v y)⁻¹ with hk
  have hks : ContDiffOn ℝ ∞ k O :=
    (contDiffOn_wirtinger hO (hvs.mono hOU)).2.mul ((hvs.mono hOU).inv h0)
  set E : ℂ → ℂ := fun y => lineForm w A l y - (I * wirtingerBar g y - 2 * I * k y) with hE
  have hN := contDiffOn_lineForm hU hw hA l
  have hEs : ContDiffOn ℝ ∞ E O := (hN.mono hOU).sub ((contDiffOn_const.mul
    (contDiffOn_wirtinger hO hgs).2).sub (contDiffOn_const.mul hks))
  set F : ℂ → ℂ := fun y => ((cutLog (‖v y‖ ^ 2) - 2 * Real.log ‖v y‖ : ℝ) : ℂ) with hF
  have hFe : F = fun y => g y + -2 * L y := funext fun y => by simp [hF, hg, hL]; exact rfl
  have hFs : ContDiffOn ℝ ∞ F O := hFe ▸ hgs.add (contDiffOn_const.mul hLs)
  -- the two-form at a point that is not a zero
  have h1 (z : ℂ) (hz : z ∈ O) :
      ((2 * Real.pi * windingForm w A (l * z, z) ![(l, 1), (l * I, I)] : ℝ) : ℂ) =
        2 * wirtingerBar (wirtinger F) z - I * (wirtinger E z - conj (wirtinger E z)) := by
    have h2 : lineForm w A l = fun y => E y + (I * wirtingerBar g y + -2 * I * k y) :=
      funext fun y => by simp only [hE]; ring
    have h3 := hd (contDiffOn_wirtinger hO hgs).2 hz
    have h4 : wirtinger F =ᶠ[𝓝 z] fun y => wirtinger g y + -2 * wirtinger L y := by
      filter_upwards [hO.mem_nhds hz] with y hy
      rw [hFe, (wirtinger_add (hd hgs hy) ((hd hLs hy).const_mul (-2))).1,
        (wirtinger_const_mul _ (hd hLs hy)).1]
    have h5 := hd (contDiffOn_wirtinger hO hLs).1 hz
    have h6 : wirtingerBar (wirtinger g) z = _ := wirtingerBar_wirtinger_ofReal
      (((contDiff_cutLog.comp_contDiffOn ((hvs.mono hOU).norm_sq ℝ)).contDiffAt
        (hO.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top))
    have h7 : wirtingerBar (wirtinger L) z = _ :=
      wirtingerBar_wirtinger_log_norm hO (hvs.mono hOU) h0 hz
    have h8 := congrArg conj h6
    rw [conj_ofReal, ← h6] at h8
    rw [two_pi_mul_windingForm_line hU hw hA (hOU hz), h2, (wirtinger_add (hd hEs hz)
      ((h3.const_mul I).fun_add ((hd hks hz).const_mul _))).1,
      (wirtinger_add (h3.const_mul I) ((hd hks hz).const_mul _)).1, (wirtinger_const_mul I h3).1,
      (wirtinger_const_mul _ (hd hks hz)).1, wirtinger_wirtingerBar hO hgs hz,
      (wirtinger_congr h4).2, (wirtinger_add (hd (contDiffOn_wirtinger hO hgs).1 hz)
        (h5.const_mul _)).2, (wirtinger_const_mul _ h5).2, h7]
    push_cast
    rw [im_eq_sub_conj, re_eq_add_conj]
    simp only [map_add, map_mul, map_neg, conj_I, Complex.conj_ofNat, h8]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  -- integration by parts
  have h2 := contDiff_wirtinger hX
  have h3 := hasCompactSupport_wirtinger hc
  have h4 := tsupport_wirtinger_subset X
  have hi {f Y : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f O) (hY : ContDiff ℝ ∞ Y) (hc : HasCompactSupport Y)
      (hs : tsupport Y ⊆ O) : Integrable fun z => f z * Y z :=
    integrable_mul_of_tsupport_subset hO hf.continuousOn hY.continuous hc hs
  have hEc : ContDiffOn ℝ ∞ (fun y => conj (E y)) O := conjCLE.contDiff.comp_contDiffOn hEs
  have h5 : (∫ z, (2 * Real.pi * windingForm w A (l * z, z) ![(l, 1), (l * I, I)] : ℝ) * X z) -
      2 * ∫ z, F z * wirtinger (wirtingerBar X) z =
        ∫ z, I * (E z * wirtinger X z - conj (E z) * wirtingerBar X z) := by
    have a1 : ∫ z, (2 * Real.pi * windingForm w A (l * z, z) ![(l, 1), (l * I, I)] : ℝ) * X z =
        ∫ z, (2 * (wirtingerBar (wirtinger F) z * X z) - I * (wirtinger E z * X z -
          wirtingerBar (fun y => conj (E y)) z * X z)) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport X
      · simp only [h1 z (hsO hz), (wirtinger_conj (hd hEs (hsO hz))).2]
        ring
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, sub_self]
    have a2 := hi (contDiffOn_wirtinger hO (contDiffOn_wirtinger hO hFs).1).2 hX hc hsO
    have a3 := hi (contDiffOn_wirtinger hO hEs).1 hX hc hsO
    have a4 := hi (contDiffOn_wirtinger hO hEc).2 hX hc hsO
    have a5 := hi hEs h2.1 h3.1 (h4.1.trans hsO)
    have a6 := hi hEc h2.2 h3.2 (h4.2.trans hsO)
    have a7 := (integral_mul_wirtinger hO (contDiffOn_wirtinger hO hFs).1 hX hc hsO).2
    have a8 := (integral_mul_wirtinger hO hFs h2.2 h3.2 (h4.2.trans hsO)).1
    have a9 : Integrable fun z =>
      wirtinger E z * X z - wirtingerBar (fun y => conj (E y)) z * X z := a3.sub a4
    rw [a1, integral_sub (a2.const_mul 2) (a9.const_mul I), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sub a3 a4, integral_sub a5 a6, a8, a7,
      (integral_mul_wirtinger hO hEs hX hc hsO).1, (integral_mul_wirtinger hO hEc hX hc hsO).2]
    ring
  rw [h5, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (.of_forall fun z => ?_)
  · exact ((h2.1.continuous.integrable_of_hasCompactSupport h3.1).norm.add
      (h2.2.continuous.integrable_of_hasCompactSupport h3.2).norm).const_mul _
  · by_cases hz : z ∈ tsupport X
    · have b1 : ‖E z‖ ≤ δ / m := by
        have b2 := lineForm_eq (A := A) ((hw.contDiffAt
          (hU.mem_nhds (hs z hz))).differentiableAt (by simp)) (h0 z (hsO hz))
        have b3 : |cutInverse (‖v z‖ ^ 2) * ‖v z‖ ^ 2 - 1| ≤ 1 := by
          rw [mul_comm, mul_cutInverse, abs_le]
          constructor <;> linarith [Real.smoothTransition.nonneg (8 * ‖v z‖ ^ 2 - 5),
            Real.smoothTransition.le_one (8 * ‖v z‖ ^ 2 - 5)]
        have b4 : E z = ((cutInverse (‖v z‖ ^ 2) * ‖v z‖ ^ 2 - 1 : ℝ) : ℂ) * (v z)⁻¹ *
            (covariantDeriv A w (l * z, z) (l * I, I) -
              I * covariantDeriv A w (l * z, z) (l, 1)) := by
          simp only [hE, b2, hk, hg, hvdef]
          push_cast
          exact add_sub_cancel_left _ _
        rw [b4, norm_mul, norm_mul, norm_real, norm_inv, div_eq_mul_inv, mul_comm δ]
        refine mul_le_mul ((mul_le_of_le_one_left (by positivity) b3).trans
          (inv_anti₀ hm (hv z hz))) (he z hz) (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_I, one_mul, mul_add]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right b1 (norm_nonneg _)
      · rw [norm_mul, norm_conj]
        exact mul_le_mul_of_nonneg_right b1 (norm_nonneg _)
    · rw [(wirtinger_of_notMem_tsupport hz).1, (wirtinger_of_notMem_tsupport hz).2]
      simp

end SeibergWitten.VortexPosition
