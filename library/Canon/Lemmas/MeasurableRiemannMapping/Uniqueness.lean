/-
Uniqueness of the normalised homeomorphic weak solution of the Beltrami equation.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Distortion
import Canon.Lemmas.MeasurableRiemannMapping.Weak
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Uniqueness of normalised weak solutions

Let the smooth normalised maps `e n` solve the Beltrami equations of coefficients tending almost
everywhere to `μ`, and let their inverses tend to that of a homeomorphism `h`.  Pairing a weak
solution `G` with test functions pulled back by `e n` shows that `G ∘ h⁻¹` is weakly holomorphic,
so it is the identity.  No derivative of `h` is used.

## Main statements

* `MeasurableRiemann.homeomorph_eq_id_of_differentiable`: an entire homeomorphism fixing `0` and
  `1` is the identity.
* `MeasurableRiemann.integral_comp_limit_mul_wirtingerBar_eq_zero`: the pairing vanishes.
* `MeasurableRiemann.eq_of_tendsto_symm`: the solution `G` is `h`.
-/

open Complex Filter MeasureTheory Metric Set Topology Function
open scoped ComplexConjugate ContDiff ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

/-- An entire homeomorphism of the plane fixing `0` and `1` is the identity. -/
theorem homeomorph_eq_id_of_differentiable {K : ℂ ≃ₜ ℂ} (hK : Differentiable ℂ K)
    (h0 : K 0 = 0) (h1 : K 1 = 1) (z : ℂ) : K z = z := by
  have hKne : ∀ w : ℂ, w ≠ 0 → K w ≠ 0 := fun w hw h => hw (K.injective (h.trans h0.symm))
  set f : ℂ → ℂ := fun w => (K w⁻¹)⁻¹ with hf
  have hf0 : f 0 = 0 := by simp [hf, h0]
  have hcoc : Tendsto K (cocompact ℂ) (cocompact ℂ) := K.isClosedEmbedding.tendsto_cocompact
  have hcont : ContinuousAt f 0 := by
    rw [continuousAt_iff_punctured_nhds, hf0]
    exact tendsto_inv₀_cobounded.comp ((Metric.cobounded_eq_cocompact (α := ℂ)).symm ▸ hcoc.comp
      ((Metric.cobounded_eq_cocompact (α := ℂ)) ▸ tendsto_inv₀_nhdsNE_zero))
  have hdiff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ f w := fun w hw =>
    ((hK _).comp w (differentiableAt_inv hw)).inv (hKne _ (inv_ne_zero hw))
  have han : AnalyticAt ℂ f 0 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_nhdsWithin_of_forall fun w hw => hdiff w hw) hcont
  have hfd : DifferentiableOn ℂ f univ := fun w _ => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact han.differentiableAt.differentiableWithinAt
    · exact (hdiff w hw).differentiableWithinAt
  have hinj : InjOn f univ := fun a _ b _ hab => inv_injective (K.injective (inv_injective hab))
  have hne : deriv f 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_univ hfd hinj (mem_univ _)
  have hlim : Tendsto (dslope K 0) (cocompact ℂ) (𝓝 (deriv f 0)⁻¹) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 han.differentiableAt.hasDerivAt).inv₀ hne
    have hinv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(Metric.cobounded_eq_cocompact (α := ℂ)) ▸ tendsto_inv₀_cobounded, ?_⟩
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
      exact inv_ne_zero (by simpa using hw)
    refine (h.comp hinv).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    have hw' : w ≠ 0 := by simpa using hw
    rw [dslope_of_ne _ hw', Function.comp_apply, slope_def_field, slope_def_field, hf0, h0,
      sub_zero, sub_zero, sub_zero, sub_zero]
    simp only [hf, inv_inv]
    field_simp
  have hd : Differentiable ℂ (dslope K 0) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hK.differentiableOn)
  have hconst := hd.eq_const_of_tendsto_cocompact hlim
  have hv : ∀ w : ℂ, w ≠ 0 → K w = w * (deriv f 0)⁻¹ := fun w hw => by
    have := congrFun hconst w
    rw [dslope_of_ne _ hw, slope_def_field, h0, sub_zero, sub_zero, Function.const_apply,
      div_eq_iff hw] at this
    rw [this, mul_comm]
  have hc : (deriv f 0)⁻¹ = 1 := by have := hv 1 one_ne_zero; rwa [h1, one_mul, eq_comm] at this
  rcases eq_or_ne z 0 with rfl | hz
  · exact h0
  · rw [hv z hz, hc, mul_one]

/-- The two mixed Wirtinger derivatives of a smooth function agree. -/
theorem wirtingerBar_wirtinger_comm {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    wirtingerBar (wirtinger f) z = wirtinger (wirtingerBar f) z := by
  have hd : ∀ v : ℂ, DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z := fun v =>
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z).clm_apply
      (differentiableAt_const v)
  have hsym : ∀ v w : ℂ, fderiv ℝ (fun y => fderiv ℝ f y v) z w =
      fderiv ℝ (fun y => fderiv ℝ f y w) z v := fun v w => by
    rw [fderiv_clm_apply (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z)
        (differentiableAt_const v),
      fderiv_clm_apply (((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z)
        (differentiableAt_const w)]
    simpa using (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v
  have e1 : ∀ v, fderiv ℝ (wirtinger f) z v = (fderiv ℝ (fun w => fderiv ℝ f w 1) z v -
      I * fderiv ℝ (fun w => fderiv ℝ f w I) z v) / 2 := fun v => by
    have h := (((hd 1).hasFDerivAt.sub ((hd I).hasFDerivAt.const_mul I)).const_smul (2⁻¹ : ℂ))
    rw [show wirtinger f = (2⁻¹ : ℂ) • ((fun w => fderiv ℝ f w 1) - fun w => I * fderiv ℝ f w I) from
      funext fun w => by simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, wirtinger]; ring,
      h.fderiv]
    simp [div_eq_inv_mul]
  have e2 : ∀ v, fderiv ℝ (wirtingerBar f) z v = (fderiv ℝ (fun w => fderiv ℝ f w 1) z v +
      I * fderiv ℝ (fun w => fderiv ℝ f w I) z v) / 2 := fun v => by
    have h := (((hd 1).hasFDerivAt.add ((hd I).hasFDerivAt.const_mul I)).const_smul (2⁻¹ : ℂ))
    rw [show wirtingerBar f = (2⁻¹ : ℂ) • ((fun w => fderiv ℝ f w 1) + fun w => I * fderiv ℝ f w I) from
      funext fun w => by simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, wirtingerBar]; ring,
      h.fderiv]
    simp [div_eq_inv_mul, mul_add]
  rw [wirtingerBar, wirtinger, e1, e1, e2, e2, hsym I 1]
  ring

/-- The chain rule which carries `∂̄φ` times the Jacobian to the source. -/
theorem wirtinger_mul_wirtingerBar_comp_sub {φ f : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ (f z)) (hf : DifferentiableAt ℝ f z) :
    wirtinger f z * wirtingerBar (φ ∘ f) z - wirtingerBar f z * wirtinger (φ ∘ f) z =
      wirtingerBar φ (f z) * ((fderiv ℝ f z).det : ℂ) := by
  obtain ⟨h1, h2⟩ := wirtinger_comp hφ hf
  rw [h1, h2, det_fderiv, ofReal_sub, ← mul_conj, ← mul_conj]
  ring

/-- Pairing a function with weak derivatives with a test function pulled back by a smooth map. -/
theorem integral_comp_symm_mul_wirtingerBar {k : ℝ} (hk : k < 1) {e : ℂ ≃ₜ ℂ}
    (he : IsNormalised k e) (hs : ContDiff ℝ ∞ e) {G p q : ℂ → ℂ} (hGc : Continuous G)
    (hG : HasWeakWirtinger G p q) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ w, G (e.symm w) * wirtingerBar φ w =
      ∫ z, (p z * wirtingerBar e z - q z * wirtinger e z) * φ (e z) := by
  set ψ : ℂ → ℂ := φ ∘ e with hψ
  have hψs : ContDiff ℝ ∞ ψ := hφ.comp hs
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph e
  obtain ⟨hds, hbs⟩ := contDiff_wirtinger hs
  set a : ℂ → ℂ := fun z => wirtinger e z * ψ z with ha
  set b : ℂ → ℂ := fun z => wirtingerBar e z * ψ z with hb
  have has : ContDiff ℝ ∞ a := hds.mul hψs
  have hbss : ContDiff ℝ ∞ b := hbs.mul hψs
  have hac : HasCompactSupport a := hψc.mul_left
  have hbc : HasCompactSupport b := hψc.mul_left
  have hd : ∀ {f : ℂ → ℂ}, ContDiff ℝ ∞ f → ∀ z, DifferentiableAt ℝ f z := fun h z =>
    h.differentiable (by simp) z
  have hpt : ∀ z, G z * wirtingerBar φ (e z) * ((fderiv ℝ e z).det : ℂ) =
      G z * wirtingerBar a z - G z * wirtinger b z := fun z => by
    rw [mul_assoc, ← wirtinger_mul_wirtingerBar_comp_sub (hd hφ _) (hd hs _),
      (wirtinger_mul (hd hds z) (hd hψs z)).2, (wirtinger_mul (hd hbs z) (hd hψs z)).1,
      wirtingerBar_wirtinger_comm (hs.of_le (WithTop.coe_le_coe.2 le_top)) z]
    ring
  have hint : ∀ {r : ℂ → ℂ}, Continuous r → HasCompactSupport r →
      Integrable fun z => G z * r z := fun hr hrc =>
    (hGc.mul hr).integrable_of_hasCompactSupport hrc.mul_left
  have hloc : ∀ {r g : ℂ → ℂ}, (∀ K, IsCompact K → MemLp g 2 (volume.restrict K)) →
      Continuous r → HasCompactSupport r → Integrable fun z => g z * r z := by
    intro r g hg hr hrc
    have : IsFiniteMeasure (volume.restrict (tsupport r)) :=
      isFiniteMeasure_restrict.2 hrc.isCompact.measure_ne_top
    refine (integrableOn_iff_integrable_of_support_subset fun z hz =>
      subset_tsupport r fun hn => hz (by simp [hn])).1 ?_
    exact IntegrableOn.mul_continuousOn ((hg _ hrc.isCompact).integrable one_le_two) hr.continuousOn
      hrc.isCompact
  calc ∫ w, G (e.symm w) * wirtingerBar φ w
      = ∫ z, |(fderiv ℝ e z).det| • (G (e.symm (e z)) * wirtingerBar φ (e z)) := by
        have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
          (fun z _ => (hd hs z).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
          (fun w => G (e.symm w) * wirtingerBar φ w)
        simpa [image_univ, e.surjective.range_eq] using h
    _ = ∫ z, (G z * wirtingerBar a z - G z * wirtinger b z) :=
        integral_congr_ae (Eventually.of_forall fun z => by
          simp only [e.symm_apply_apply, abs_of_pos (he.det_pos hk z), Complex.real_smul, ← hpt]
          ring)
    _ = (∫ z, G z * wirtingerBar a z) - ∫ z, G z * wirtinger b z :=
        integral_sub (hint (contDiff_wirtinger has).2.continuous (hasCompactSupport_wirtinger hac).2)
          (hint (contDiff_wirtinger hbss).1.continuous (hasCompactSupport_wirtinger hbc).1)
    _ = (∫ z, p z * b z) - ∫ z, q z * a z := by
        rw [hG.integral_right a has hac, hG.integral_left b hbss hbc]; ring
    _ = _ := by
        rw [← integral_sub (hloc hG.memLp_left hbss.continuous hbc)
          (hloc hG.memLp_right has.continuous hac)]
        exact integral_congr_ae (Eventually.of_forall fun z => by
          simp only [ha, hb, hψ, Function.comp_apply]; ring)

/-- A function with weak derivatives satisfying `∂̄G = μ ∂G` on `W`, read through the limit `f` of
the inverses of smooth solutions for coefficients tending to `μ`, pairs to zero with `∂̄φ` for test
functions whose support these inverses eventually carry into `W`. -/
theorem integral_comp_limit_mul_wirtingerBar_eq_zero {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ) {μn : ℕ → ℂ → ℂ}
    (hμn : ∀ n, Continuous (μn n)) (hb : ∀ n z, ‖μn n z‖ ≤ k) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hlim : ∀ᵐ z, Tendsto (μn · z) atTop (𝓝 (μ z))) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) (hs : ∀ n, ContDiff ℝ ∞ (e n))
    (hbel : ∀ n z, wirtingerBar (e n) z = μn n z * wirtinger (e n) z) {f : ℂ → ℂ}
    (hf : ∀ w, Tendsto (fun n => (e n).symm w) atTop (𝓝 (f w))) {G p q : ℂ → ℂ}
    (hGc : Continuous G) (hG : HasWeakWirtinger G p q) {W : Set ℂ}
    (hq : ∀ᵐ z, z ∈ W → q z = μ z * p z) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ)
    (hW : ∀ᶠ n in atTop, ∀ w ∈ tsupport φ, (e n).symm w ∈ W) :
    ∫ w, G (f w) * wirtingerBar φ w = 0 := by
  obtain ⟨T, hT⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le h₀ h₁ T
  obtain ⟨E, hE0, hE⟩ := exists_forall_setLIntegral_sq_le h₀ h₁ M
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    hGc.continuousOn
  have hbm : ∀ n w, w ∈ tsupport φ → (e n).symm w ∈ closedBall (0 : ℂ) M := fun n w hw =>
    mem_closedBall_zero_iff.2 (hM _ ((he n).symm h₁) w (mem_closedBall_zero_iff.1 (hT hw)))
  have hφd := contDiff_wirtinger hφ
  have hleft : Tendsto (fun n => ∫ w, G ((e n).symm w) * wirtingerBar φ w) atTop
      (𝓝 (∫ w, G (f w) * wirtingerBar φ w)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => A * ‖wirtingerBar φ w‖)
      (fun n => ((hGc.comp (e n).symm.continuous).mul
        hφd.2.continuous).aestronglyMeasurable)
      ((hφd.2.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_wirtinger hc).2).norm.const_mul A)
      (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [norm_mul]
      by_cases hw : w ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_right (hA _ (hbm n w hw)) (norm_nonneg _)
      · simp [(wirtinger_of_notMem_tsupport hw).2]
    · exact ((hGc.tendsto _).comp (hf w)).mul_const _
  set S : Set ℂ := closedBall 0 M
  have hp2 : IntegrableOn (fun z => ‖p z‖ ^ 2) S :=
    (memLp_two_iff_integrable_sq_norm (hG.memLp_left S (isCompact_closedBall _ _)).1).1
      (hG.memLp_left S (isCompact_closedBall _ _))
  set J : ℕ → ℝ := fun n => ∫ z in S, ‖μn n z - μ z‖ ^ 2 * ‖p z‖ ^ 2
  have hae : ∀ n, ∀ᵐ z ∂(volume.restrict S), ‖μn n z - μ z‖ ^ 2 * ‖p z‖ ^ 2 ≤ 4 * ‖p z‖ ^ 2 :=
    fun n => ae_restrict_of_ae (hμb.mono fun z hz => mul_le_mul_of_nonneg_right
      (by nlinarith [norm_sub_le (μn n z) (μ z), hb n z, norm_nonneg (μn n z - μ z)])
      (sq_nonneg _))
  have hmeas : ∀ n, AEStronglyMeasurable (fun z => ‖μn n z - μ z‖ ^ 2 * ‖p z‖ ^ 2)
      (volume.restrict S) := fun n =>
    (((hμn n).aestronglyMeasurable.sub hμ).norm.pow 2).restrict.mul
      hp2.aestronglyMeasurable
  have hJ : Tendsto J atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun z => 4 * ‖p z‖ ^ 2) hmeas
      (hp2.const_mul 4)
      (fun n => (hae n).mono fun z hz => by rwa [Real.norm_of_nonneg (by positivity)])
      (f := fun _ => (0 : ℝ)) (ae_restrict_of_ae (hlim.mono fun z hz => by
        simpa using ((hz.sub_const (μ z)).norm.pow 2).mul_const (‖p z‖ ^ 2)))
    simpa using this
  have hd2 : ∀ n, IntegrableOn (fun z => ‖wirtinger (e n) z‖ ^ 2) S := fun n =>
    ((he n).continuous_wirtinger.1.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hdE : ∀ n, ∫ z in S, ‖wirtinger (e n) z‖ ^ 2 ≤ E := fun n => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      (hd2 n).aestronglyMeasurable, ← ENNReal.toReal_ofReal hE0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((lintegral_mono fun z =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (le_add_of_nonneg_right (norm_nonneg _)) 2)).trans (hE _ (he n)))
  have hbound : ∀ n, (∀ w ∈ tsupport φ, (e n).symm w ∈ W) → ∀ c : ℝ, 0 < c →
      ‖∫ w, G ((e n).symm w) * wirtingerBar φ w‖ ≤ C * (c * J n + c⁻¹ * E) := by
    intro n hn c hc0
    rw [integral_comp_symm_mul_wirtingerBar h₁ (he n) (hs n) hGc hG hφ hc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) fun hw => hz (by simpa using hbm n _ hw),
          mul_zero]]
    refine (norm_integral_le_of_norm_le (g := fun z => C * (c * (‖μn n z - μ z‖ ^ 2 * ‖p z‖ ^ 2) +
      c⁻¹ * ‖wirtinger (e n) z‖ ^ 2)) ?_ ?_).trans ((integral_const_mul C _).trans_le ?_)
    · exact ((((hp2.const_mul 4).mono' (hmeas n) ((hae n).mono fun z hz => by
        rwa [Real.norm_of_nonneg (by positivity)])).const_mul c).add
          ((hd2 n).const_mul c⁻¹)).const_mul C
    · filter_upwards [ae_restrict_of_ae hq] with z hz
      by_cases hφz : φ (e n z) = 0
      · simp only [hφz, mul_zero, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (by positivity)
      rw [hz (by simpa using hn _ (subset_tsupport _ hφz)), hbel n z,
        show p z * (μn n z * wirtinger (e n) z) - μ z * p z * wirtinger (e n) z =
          (μn n z - μ z) * p z * wirtinger (e n) z by ring]
      rw [norm_mul, norm_mul, norm_mul, mul_comm C, ← mul_pow]
      refine mul_le_mul ?_ (hC _) (norm_nonneg _) (by positivity)
      have key : ∀ x y : ℝ, x * y ≤ c * x ^ 2 + c⁻¹ * y ^ 2 := fun x y => by
        have hid : c * x ^ 2 + c⁻¹ * y ^ 2 - x * y =
            (c * x - y / 2) ^ 2 * c⁻¹ + 3 / 4 * (y ^ 2 * c⁻¹) := by
          field_simp
          ring
        have hnn : 0 ≤ (c * x - y / 2) ^ 2 * c⁻¹ + 3 / 4 * (y ^ 2 * c⁻¹) := by positivity
        linarith
      exact key _ _
    · refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hC 0))
      rw [integral_add ((((hp2.const_mul 4).mono' (hmeas n) ((hae n).mono fun z hz => by
        rwa [Real.norm_of_nonneg (by positivity)]))).const_mul c) ((hd2 n).const_mul c⁻¹),
        integral_const_mul, integral_const_mul]
      gcongr
      exact hdE n
  have hsmall : ∀ c : ℝ, 0 < c →
      ‖∫ w, G (f w) * wirtingerBar φ w‖ ≤ C * (c⁻¹ * E) := fun c hc0 => by
    refine le_of_tendsto_of_tendsto hleft.norm ?_ (hW.mono fun n hn => hbound n hn c hc0)
    simpa using (((hJ.const_mul c).add_const (c⁻¹ * E)).const_mul C)
  refine norm_le_zero_iff.1 (ge_of_tendsto ?_ (eventually_gt_atTop 0 |>.mono hsmall))
  simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const E).const_mul C

/-- **Uniqueness**: a normalised homeomorphic weak solution is the limit of the normalised smooth
solutions for coefficients which converge almost everywhere. -/
theorem eq_of_tendsto_symm {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ) {μn : ℕ → ℂ → ℂ}
    (hμn : ∀ n, Continuous (μn n)) (hb : ∀ n z, ‖μn n z‖ ≤ k) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hlim : ∀ᵐ z, Tendsto (μn · z) atTop (𝓝 (μ z))) {e : ℕ → ℂ ≃ₜ ℂ}
    (he : ∀ n, IsNormalised k (e n)) (hs : ∀ n, ContDiff ℝ ∞ (e n))
    (hbel : ∀ n z, wirtingerBar (e n) z = μn n z * wirtinger (e n) z) {h : ℂ ≃ₜ ℂ}
    (hinv : ∀ w, Tendsto (fun n => (e n).symm w) atTop (𝓝 (h.symm w)))
    {G : ℂ ≃ₜ ℂ} (G0 : G 0 = 0) (G1 : G 1 = 1) {p q : ℂ → ℂ} (hG : HasWeakWirtinger G p q)
    (hq : ∀ᵐ z, q z = μ z * p z) : G = h := by
  have h0 : h.symm 0 = 0 := tendsto_nhds_unique (hinv 0)
    (tendsto_const_nhds.congr fun n => ((he n).symm h₁).map_zero.symm)
  have h1 : h.symm 1 = 1 := tendsto_nhds_unique (hinv 1)
    (tendsto_const_nhds.congr fun n => ((he n).symm h₁).map_one.symm)
  set K : ℂ ≃ₜ ℂ := h.symm.trans G with hK
  have hzero : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ w, K w * wirtingerBar φ w = 0 :=
    fun φ hφ hc => integral_comp_limit_mul_wirtingerBar_eq_zero h₀ h₁ hμ hμn hb hμb hlim he
      hs hbel hinv G.continuous hG (W := univ) (hq.mono fun z hz _ => hz) hφ hc
      (Eventually.of_forall fun n w _ => mem_univ _)
  obtain ⟨g, hg, hgK⟩ := exists_differentiableOn_ae_eq isOpen_univ
    (K.continuous.locallyIntegrable.locallyIntegrableOn _) fun φ hφ hc _ => hzero φ hφ hc
  rw [Measure.restrict_univ] at hgK
  have heq : ⇑K = g := Measure.eq_of_ae_eq hgK K.continuous (continuousOn_univ.1 hg.continuousOn)
  have hid := homeomorph_eq_id_of_differentiable (K := K) (heq ▸ differentiableOn_univ.1 hg)
    (by simp [hK, h0, G0]) (by simp [hK, h1, G1])
  ext z
  have := hid (h z)
  simpa [hK] using this

end MeasurableRiemann
