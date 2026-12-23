/-
The Cauchy transform of integrable functions on the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Cauchy transform

For an integrable `σ` the transform `π⁻¹ ∫ σ x / (z - x) dx` exists for almost every `z` and is
locally integrable, with a bound by the `L¹` norm of `σ` on each disc.  If `σ` vanishes off a disc
it is holomorphic outside and `O(1/|z|)` at infinity.

## Main definitions

* `MeasurableRiemann.cauchyTransform`: the transform.

## Main statements

* `MeasurableRiemann.setIntegral_norm_cauchyTransform_sub_le`: the bound on discs.
* `MeasurableRiemann.differentiableOn_cauchyTransform`: holomorphy outside the support.
* `MeasurableRiemann.integral_mul_cauchyTransform`: the transpose.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ContDiff

noncomputable section

namespace MeasurableRiemann

open StableMappingClass.Moduli

variable {σ τ : ℂ → ℂ} {R : ℝ}

/-- The Cauchy transform `z ↦ π⁻¹ ∫ σ x / (z - x) dx`. -/
def cauchyTransform (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ x, σ (z - x) / x

/-- The transform with the integral taken in the variable of `σ`. -/
theorem cauchyTransform_apply (σ : ℂ → ℂ) (z : ℂ) :
    cauchyTransform σ z = (π : ℂ)⁻¹ * ∫ x, σ x / (z - x) := by
  rw [cauchyTransform, ← integral_sub_left_eq_self (fun x => σ x / (z - x)) volume z]
  simp [sub_sub_cancel]

/-- The transform only depends on the class of the function almost everywhere. -/
theorem cauchyTransform_congr_ae (h : σ =ᵐ[volume] τ) :
    cauchyTransform σ = cauchyTransform τ := by
  funext z
  rw [cauchyTransform_apply, cauchyTransform_apply]
  congr 1
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The transform of a test function is smooth and has that function as `∂̄`. -/
theorem contDiff_cauchyTransform (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) :
    ContDiff ℝ ∞ (cauchyTransform σ) ∧ ∀ z, wirtingerBar (cauchyTransform σ) z = σ z := by
  obtain ⟨u, hu, hub, hue⟩ := exists_wirtingerBar_eq hσ hc
  obtain rfl : u = cauchyTransform σ := funext hue
  exact ⟨hu, hub⟩

/-- A bound, uniform in the centre, for the integral of `1/|z - x|` over a disc of radius `r`. -/
def kernelBound (r : ℝ) : ℝ :=
  (∫ x in closedBall (0 : ℂ) 1, ‖x⁻¹‖) + volume.real (closedBall (0 : ℂ) r)

/-- The bound on the kernel is nonnegative. -/
theorem kernelBound_nonneg (r : ℝ) : 0 ≤ kernelBound r :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) measureReal_nonneg

/-- The kernel `1/(z - x)` is integrable in `z` on discs, with a bound uniform in `x`. -/
theorem setIntegral_norm_inv_sub_le (r : ℝ) (x : ℂ) :
    IntegrableOn (fun z => ‖(z - x)⁻¹‖) (closedBall 0 r) ∧
      ∫ z in closedBall 0 r, ‖(z - x)⁻¹‖ ≤ kernelBound r := by
  set g : ℂ → ℝ := (closedBall (0 : ℂ) 1).indicator fun y => ‖y⁻¹‖
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).2
    (locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
  have hgx : Integrable fun z => g (z - x) := hg.comp_sub_right x
  have hone : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (closedBall 0 r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hg0 : ∀ y, 0 ≤ g y := fun y => indicator_nonneg (fun _ _ => norm_nonneg _) y
  have hle : ∀ z, ‖(z - x)⁻¹‖ ≤ g (z - x) + 1 := fun z => by
    by_cases h : z - x ∈ closedBall (0 : ℂ) 1
    · simp only [g, indicator_of_mem h]
      linarith [norm_nonneg (z - x)⁻¹]
    · simp only [g, indicator_of_notMem h, zero_add, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge fun h' => h (mem_closedBall_zero_iff.2 h'))
  have hsum := hgx.integrableOn (s := closedBall (0 : ℂ) r).add hone
  have hint : IntegrableOn (fun z => ‖(z - x)⁻¹‖) (closedBall 0 r) :=
    hsum.mono' ((measurable_id.sub_const x).inv.norm.aestronglyMeasurable)
      (ae_of_all _ fun z => by simpa using hle z)
  refine ⟨hint, (integral_mono hint hsum hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hgx.integrableOn hone, setIntegral_const, smul_eq_mul, mul_one, kernelBound]
  refine add_le_add ?_ le_rfl
  refine (setIntegral_le_integral hgx (ae_of_all _ fun z => hg0 _)).trans_eq ?_
  rw [integral_sub_right_eq_self g x, integral_indicator measurableSet_closedBall]

/-- The kernel against an integrable function is integrable on the product with a disc. -/
theorem integrable_prod_mul_inv_sub (hσ : Integrable σ) (r : ℝ) :
    Integrable (fun p : ℂ × ℂ => σ p.1 * (p.2 - p.1)⁻¹)
      (volume.prod (volume.restrict (closedBall 0 r))) := by
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => σ p.1 * (p.2 - p.1)⁻¹)
      (volume.prod (volume.restrict (closedBall 0 r))) :=
    hσ.aestronglyMeasurable.comp_fst.mul
      (measurable_snd.sub measurable_fst).inv.aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
  · refine (((setIntegral_norm_inv_sub_le r x).1.const_mul ‖σ x‖)).mono'
      ((measurable_id.sub_const x).inv.const_mul (σ x)).aestronglyMeasurable
      (ae_of_all _ fun z => by simp)
  · refine (hσ.norm.mul_const (kernelBound r)).mono' hm.norm.integral_prod_right'
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_norm_inv_sub_le r x).2 (norm_nonneg _)

/-- The transform of an integrable function is integrable on discs. -/
theorem integrableOn_cauchyTransform (hσ : Integrable σ) (r : ℝ) :
    IntegrableOn (cauchyTransform σ) (closedBall 0 r) := by
  rw [funext (cauchyTransform_apply σ)]
  simpa only [IntegrableOn, div_eq_mul_inv] using
    (integrable_prod_mul_inv_sub hσ r).integral_prod_right.const_mul (π : ℂ)⁻¹

/-- The transform of an integrable function is locally integrable. -/
theorem locallyIntegrable_cauchyTransform (hσ : Integrable σ) :
    LocallyIntegrable (cauchyTransform σ) := fun x =>
  ⟨closedBall 0 (‖x‖ + 1),
    mem_of_superset (ball_mem_nhds x one_pos) fun y hy => mem_closedBall_zero_iff.2 <| by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy
      linarith,
    integrableOn_cauchyTransform hσ _⟩

/-- The transform is linear where both integrals converge: the difference of two transforms is
bounded on a disc by the distance in `L¹`. -/
theorem setIntegral_norm_cauchyTransform_sub_le (hσ : Integrable σ) (hτ : Integrable τ) (r : ℝ) :
    ∫ z in closedBall 0 r, ‖cauchyTransform σ z - cauchyTransform τ z‖ ≤
      π⁻¹ * kernelBound r * ∫ x, ‖σ x - τ x‖ := by
  have hs := integrable_prod_mul_inv_sub hσ r
  have ht := integrable_prod_mul_inv_sub hτ r
  have hd : Integrable (fun p : ℂ × ℂ => (σ p.1 - τ p.1) * (p.2 - p.1)⁻¹)
      (volume.prod (volume.restrict (closedBall 0 r))) := integrable_prod_mul_inv_sub (hσ.sub hτ) r
  set v := (volume : Measure ℂ).restrict (closedBall 0 r)
  have hnorm : ‖(π : ℂ)⁻¹‖ = π⁻¹ := by simp [abs_of_pos Real.pi_pos]
  calc ∫ z, ‖cauchyTransform σ z - cauchyTransform τ z‖ ∂v
      ≤ ∫ z, (π⁻¹ * ∫ x, ‖(σ x - τ x) * (z - x)⁻¹‖) ∂v := by
        have hl : Integrable (fun z => ‖cauchyTransform σ z - cauchyTransform τ z‖) v :=
          ((integrableOn_cauchyTransform hσ r).sub (integrableOn_cauchyTransform hτ r)).norm
        have hr' : Integrable (fun z => π⁻¹ * ∫ x, ‖(σ x - τ x) * (z - x)⁻¹‖) v :=
          hd.norm.integral_prod_right.const_mul _
        refine integral_mono_ae hl hr' ?_
        filter_upwards [hs.prod_left_ae, ht.prod_left_ae] with z h1 h2
        rw [cauchyTransform_apply, cauchyTransform_apply, ← mul_sub, norm_mul, hnorm]
        simp only [div_eq_mul_inv]
        rw [← integral_sub h1 h2]
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
          (by positivity)
        simp [sub_mul]
    _ = π⁻¹ * ∫ x, ∫ z, ‖(σ x - τ x) * (z - x)⁻¹‖ ∂v := by
        rw [integral_const_mul, ← integral_integral_swap (f := fun x z =>
          ‖(σ x - τ x) * (z - x)⁻¹‖) hd.norm]
    _ ≤ π⁻¹ * ∫ x, ‖σ x - τ x‖ * kernelBound r := by
        refine mul_le_mul_of_nonneg_left (integral_mono hd.norm.integral_prod_left
          ((hσ.sub hτ).norm.mul_const _) fun x => ?_) (by positivity)
        simp only [norm_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_norm_inv_sub_le r x).2 (norm_nonneg _)
    _ = π⁻¹ * kernelBound r * ∫ x, ‖σ x - τ x‖ := by
        rw [integral_mul_const]; ring

/-- A bound for the transform away from the support. -/
theorem norm_cauchyTransform_le (hσ : Integrable σ) (hs : ∀ᵐ x, R < ‖x‖ → σ x = 0) {z : ℂ}
    (hz : R < ‖z‖) : ‖cauchyTransform σ z‖ ≤ π⁻¹ * (∫ x, ‖σ x‖) / (‖z‖ - R) := by
  rw [cauchyTransform_apply, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_div]
  refine norm_integral_le_of_norm_le (hσ.norm.div_const _) (hs.mono fun x hx => ?_)
  rw [norm_div]
  rcases le_or_gt ‖x‖ R with h | h
  · exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.2 hz)
      (by linarith [norm_sub_norm_le z x])
  · simp [hx h]

/-- The transform is holomorphic outside a disc which carries the function. -/
theorem differentiableOn_cauchyTransform (hσ : Integrable σ)
    (hs : ∀ᵐ x, R < ‖x‖ → σ x = 0) :
    DifferentiableOn ℂ (cauchyTransform σ) {z | R < ‖z‖} := by
  intro z₀ hz₀
  rw [funext (cauchyTransform_apply σ)]
  refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
  set d := (‖z₀‖ - R) / 2 with hd
  have hdp : 0 < d := by simp only [hd]; linarith [show R < ‖z₀‖ from hz₀]
  have hsep : ∀ z ∈ ball z₀ d, ∀ x : ℂ, ‖x‖ ≤ R → d ≤ ‖z - x‖ := fun z hz x hx => by
    rw [mem_ball, dist_eq_norm] at hz
    have h := norm_le_norm_add_norm_sub' z₀ z
    rw [norm_sub_rev] at hz
    linarith [norm_sub_norm_le z x, show d + d = ‖z₀‖ - R by rw [hd]; ring]
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun x => σ x / (z - x)) volume := fun z =>
    hσ.aestronglyMeasurable.div₀ (measurable_id.const_sub z).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z x => σ x / (z - x))
    (F' := fun z x => -σ x / (z - x) ^ 2) (bound := fun x => d⁻¹ ^ 2 * ‖σ x‖)
    (ball_mem_nhds z₀ hdp) (Eventually.of_forall hm) ?_ ?_ ?_
    (hσ.norm.const_mul _) ?_).2.differentiableAt
  · refine (hσ.norm.const_mul d⁻¹).mono' (hm z₀) (hs.mono fun x hx => ?_)
    rcases le_or_gt ‖x‖ R with h | h
    · rw [norm_div, div_eq_inv_mul]
      gcongr
      exact hsep z₀ (mem_ball_self hdp) x h
    · simp [hx h]
  · exact hσ.aestronglyMeasurable.neg.div₀
      ((measurable_id.const_sub z₀).pow_const 2).aestronglyMeasurable
  · refine hs.mono fun x hx z hz => ?_
    rcases le_or_gt ‖x‖ R with h | h
    · rw [norm_div, norm_pow, norm_neg, div_eq_inv_mul, inv_pow]
      gcongr
      exact hsep z hz x h
    · simp [hx h]
  · refine hs.mono fun x hx z hz => ?_
    rcases le_or_gt ‖x‖ R with h | h
    · have hne : z - x ≠ 0 := norm_pos_iff.1 (hdp.trans_le (hsep z hz x h))
      simpa [div_eq_mul_inv, neg_mul] using
        (((hasDerivAt_id z).sub_const x).inv hne).const_mul (σ x)
    · simpa [hx h] using hasDerivAt_const z (0 : ℂ)

/-- The transform tends to zero at infinity. -/
theorem tendsto_cauchyTransform_cocompact (hσ : Integrable σ)
    (hs : ∀ᵐ x, R < ‖x‖ → σ x = 0) :
    Tendsto (cauchyTransform σ) (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => π⁻¹ * (∫ x, ‖σ x‖) / (‖z‖ - R)) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cocompact_atTop (E := ℂ)))
  exact squeeze_zero_norm' (((tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R).mono
    fun z hz => norm_cauchyTransform_le hσ hs hz) h

/-- The transpose of the Cauchy transform on bounded functions with bounded support. -/
def cauchyTranspose (h : ℂ → ℂ) (x : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ z, h z * (z - x)⁻¹

/-- The transpose of a bounded function with bounded support is bounded and measurable. -/
theorem norm_cauchyTranspose_le {h : ℂ → ℂ} {C r : ℝ} (hm : AEStronglyMeasurable h volume)
    (hC : ∀ z, ‖h z‖ ≤ C) (hr : ∀ z, r < ‖z‖ → h z = 0) :
    AEStronglyMeasurable (cauchyTranspose h) volume ∧
      ∀ x, ‖cauchyTranspose h x‖ ≤ π⁻¹ * (C * kernelBound r) := by
  have hrest : ∀ x, ∫ z, h z * (z - x)⁻¹ = ∫ z in closedBall 0 r, h z * (z - x)⁻¹ := fun x =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [hr z (not_le.1 fun h' => hz (mem_closedBall_zero_iff.2 h'))]).symm
  refine ⟨AEStronglyMeasurable.const_mul ?_ _, fun x => ?_⟩
  · exact (hm.comp_snd.mul
      (measurable_snd.sub measurable_fst).inv.aestronglyMeasurable).integral_prod_right'
  · rw [cauchyTranspose, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le, hrest]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨hi, hb⟩ := setIntegral_norm_inv_sub_le r x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans (hC 0)))
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

/-- The transform paired with a bounded function of bounded support. -/
theorem integral_mul_cauchyTransform (hσ : Integrable σ) {h : ℂ → ℂ} {C r : ℝ}
    (hm : AEStronglyMeasurable h volume) (hC : ∀ z, ‖h z‖ ≤ C) (hr : ∀ z, r < ‖z‖ → h z = 0) :
    ∫ z, h z * cauchyTransform σ z = ∫ x, σ x * cauchyTranspose h x := by
  have hout : ∀ z ∉ closedBall (0 : ℂ) r, h z = 0 := fun z hz =>
    hr z (not_le.1 fun h' => hz (mem_closedBall_zero_iff.2 h'))
  have hi : Integrable (fun p : ℂ × ℂ => h p.2 * (σ p.1 * (p.2 - p.1)⁻¹))
      (volume.prod (volume.restrict (closedBall 0 r))) :=
    (integrable_prod_mul_inv_sub hσ r).bdd_mul hm.restrict.comp_snd (ae_of_all _ fun p => hC _)
  have hL : ∫ z, h z * cauchyTransform σ z =
      (π : ℂ)⁻¹ * ∫ z in closedBall 0 r, ∫ x, h z * (σ x * (z - x)⁻¹) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : ℂ) r)
      fun z hz => by simp [hout z hz], ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [cauchyTransform_apply, div_eq_mul_inv, integral_const_mul]
    ring
  have hT : ∀ x, σ x * cauchyTranspose h x =
      (π : ℂ)⁻¹ * ∫ z in closedBall 0 r, h z * (σ x * (z - x)⁻¹) := fun x => by
    rw [cauchyTranspose, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := closedBall (0 : ℂ) r) fun z hz => by simp [hout z hz]]
    simp only [mul_left_comm (h _) (σ x), integral_const_mul]
    ring
  rw [hL, ← integral_integral_swap (f := fun x z => h z * (σ x * (z - x)⁻¹)) hi,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => (hT x).symm)

end MeasurableRiemann
