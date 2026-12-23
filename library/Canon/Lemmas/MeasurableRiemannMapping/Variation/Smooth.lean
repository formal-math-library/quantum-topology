/-
The first variation of normalised solutions for a smooth coefficient.
-/
import Canon.Lemmas.MeasurableRiemannMapping.NormalisedSolution
import Canon.Lemmas.MeasurableRiemannMapping.ParameterSolution
import Canon.Lemmas.MeasurableRiemannMapping.ParameterValue
import Canon.Lemmas.MeasurableRiemannMapping.PrincipalParameter

/-!
# The first variation for smooth coefficients

For a smooth `σ` of compact support the normalised solution `e t` of coefficient `t σ` has at each
point a derivative at `t = 0`, the integral of `σ` against a kernel which vanishes at `0` and `1`:
the density of `t σ` is `t σ` up to `O(t²)` in `L²`, so the derivatives of the averages of the
principal solution are averages of the Cauchy transform of `σ`.

## Main definitions

* `MeasurableRiemann.variationKernel`: the kernel of the first variation.

## Main statements

* `MeasurableRiemann.hasDerivAt_of_tendsto_of_bounded`: derivatives of bounded limits.
* `MeasurableRiemann.exists_hasDerivAt_normalised_smooth`: the first variation.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Real ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

/-- The kernel of the first variation of the solution normalised at `0`, `1` and `∞`. -/
def variationKernel (z x : ℂ) : ℂ :=
  -(π : ℂ)⁻¹ * (z * (z - 1) / (x * (x - 1) * (x - z)))

/-- Off its poles the kernel is the normalised combination of three Cauchy kernels. -/
theorem variationKernel_eq (z : ℂ) {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ 1) (hz : x ≠ z) :
    variationKernel z x =
      (π : ℂ)⁻¹ * ((z - x)⁻¹ - (1 - z) * (0 - x)⁻¹ - z * (1 - x)⁻¹) := by
  have e0 : (0 : ℂ) - x ≠ 0 := sub_ne_zero.2 h0.symm
  have e1 : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 h1.symm
  have e2 : z - x ≠ 0 := sub_ne_zero.2 hz.symm
  have e3 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have e4 : x - z ≠ 0 := sub_ne_zero.2 hz
  rw [variationKernel]
  field_simp
  ring

/-- If uniformly bounded holomorphic functions converge on a disc and their derivatives at the
centre converge, the limit has that derivative there. -/
theorem hasDerivAt_of_tendsto_of_bounded {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {c : ℕ → ℂ} {a : ℂ}
    {r M : ℝ} (hr : 0 < r) (hg : ∀ n, DifferentiableOn ℂ (g n) (ball 0 r))
    (hb : ∀ n, ∀ t ∈ ball (0 : ℂ) r, ‖g n t‖ ≤ M) (hd : ∀ n, HasDerivAt (g n) (c n) 0)
    (hlim : ∀ t ∈ ball (0 : ℂ) r, Tendsto (g · t) atTop (𝓝 (f t)))
    (hc : Tendsto c atTop (𝓝 a)) : HasDerivAt f a 0 := by
  have hbound : ∀ t ∈ ball (0 : ℂ) r, ‖f t - f 0 - t * a‖ ≤ 4 * M / r ^ 2 * ‖t‖ ^ 2 := by
    intro t ht
    refine le_of_tendsto (((hlim t ht).sub (hlim 0 (mem_ball_self hr))).sub (hc.const_mul t)).norm
      (Eventually.of_forall fun n => ?_)
    simpa [(hd n).deriv] using (norm_sub_sub_mul_deriv_le hr (hg n) (hb n)).2 t ht
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsLittleO.of_bound fun ε hε => ?_)
  have hev : ∀ᶠ t : ℂ in 𝓝 0, 4 * M / r ^ 2 * ‖t‖ ≤ ε :=
    ((continuous_const.mul continuous_norm).tendsto' (0 : ℂ) 0 (by simp)).eventually
      (Iic_mem_nhds hε)
  filter_upwards [hev, ball_mem_nhds (0 : ℂ) hr] with t ht ht'
  rw [sub_zero, smul_eq_mul]
  refine (hbound t ht').trans ?_
  rw [pow_two ‖t‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

section Smooth

variable {σ : ℂ → ℂ} {B R : ℝ}

/-- The density of `t σ` differs from `t σ` by `O(t²)` in `L²`. -/
theorem norm_beltramiDensity_sub_le (hm : AEStronglyMeasurable σ volume) (hb : ∀ z, ‖σ z‖ ≤ B)
    (hs : ∀ z, R < ‖z‖ → σ z = 0) {t : ℂ} (ht : ‖t‖ * B ≤ 1 / 2) :
    ‖beltramiDensity (fun z => t * σ z) - t • (memLp_two_of_bound hm hb hs).toLp σ‖ ≤
      2 * B * ‖(memLp_two_of_bound hm hb hs).toLp σ‖ * ‖t‖ ^ 2 := by
  set σ₂ := (memLp_two_of_bound hm hb hs).toLp σ
  have hm' : AEStronglyMeasurable (fun z => t * σ z) volume := hm.const_mul t
  have hb' : ∀ z, ‖t * σ z‖ ≤ ‖t‖ * B := fun z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  have hk : ‖t‖ * B < 1 := by linarith
  have hs' : ∀ z, R < ‖z‖ → t * σ z = 0 := fun z hz => by simp [hs z hz]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have h2 := memLp_two_of_bound hm' hb' hs'
  have he : h2.toLp _ = t • σ₂ := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => rfl)
  have heq := beltramiDensity_eq hm' hb' hk h2
  rw [he] at heq
  have hn := norm_beltramiDensity_le hm' hb' hk h2
  rw [he, norm_smul, le_div_iff₀ (by linarith)] at hn
  conv_lhs => rw [heq, add_sub_cancel_left]
  refine ((mulOperator _).le_of_opNorm_le (norm_mulOperator_le hm' hb') _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_beurlingTransform_le _) (by positivity)).trans ?_
  have h3 : ‖beltramiDensity (fun z => t * σ z)‖ ≤ 2 * (‖t‖ * ‖σ₂‖) := by
    nlinarith [norm_nonneg (beltramiDensity fun z => t * σ z)]
  calc ‖t‖ * B * ‖beltramiDensity (fun z => t * σ z)‖ ≤ ‖t‖ * B * (2 * (‖t‖ * ‖σ₂‖)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * B * ‖σ₂‖ * ‖t‖ ^ 2 := by ring

/-- The derivative at zero of an integral of the remainder of `t σ`. -/
theorem hasDerivAt_integral_principalRemainder (hm : AEStronglyMeasurable σ volume)
    (hb : ∀ z, ‖σ z‖ ≤ B) (hs : ∀ z, R < ‖z‖ → σ z = 0) {h : ℂ → ℂ} {C r : ℝ}
    (hh : AEStronglyMeasurable h volume) (hC : ∀ z, ‖h z‖ ≤ C) (hr : ∀ z, r < ‖z‖ → h z = 0) :
    HasDerivAt (fun t => ∫ z, h z * principalRemainder (fun x => t * σ x) z)
      (∫ z, h z * cauchyTransform σ z) 0 := by
  set S := closedBall (0 : ℂ) R
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  set σ₂ := (memLp_two_of_bound hm hb hs).toLp σ
  obtain ⟨hTm, hT⟩ := norm_cauchyTranspose_le hh hC hr
  set A := π⁻¹ * (C * kernelBound r)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hT 0)
  have hσ2 : MemLp σ 2 volume := memLp_two_of_bound hm hb hs
  have hσi : Integrable σ := integrable_of_ae_zero (R := R) hσ2 (Eventually.of_forall hs)
  have hbound : ∀ t : ℂ, ‖t‖ * B ≤ 1 / 2 →
      ‖(∫ z, h z * principalRemainder (fun x => t * σ x) z) -
          t * ∫ z, h z * cauchyTransform σ z‖ ≤
        A * Real.sqrt (volume.real S) * (2 * B * ‖σ₂‖) * ‖t‖ ^ 2 := by
    intro t ht
    have hm' : AEStronglyMeasurable (fun z => t * σ z) volume := hm.const_mul t
    have hb' : ∀ z, ‖t * σ z‖ ≤ ‖t‖ * B := fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
    have hk : ‖t‖ * B < 1 := by linarith
    have hs' : ∀ z, R < ‖z‖ → t * σ z = 0 := fun z hz => by simp [hs z hz]
    set dens := beltramiDensity (fun z => t * σ z)
    have hwi : Integrable (dens : ℂ → ℂ) := integrable_beltramiDensity hm' hb' hk hs'
    have hwT : Integrable fun x => dens x * cauchyTranspose h x := hwi.mul_bdd hTm (ae_of_all _ hT)
    have hσT : Integrable fun x => t * (σ x * cauchyTranspose h x) :=
      (hσi.mul_bdd hTm (ae_of_all _ hT)).const_mul t
    rw [show (∫ z, h z * principalRemainder (fun x => t * σ x) z) = ∫ x, dens x * cauchyTranspose h x
        from integral_mul_cauchyTransform hwi hh hC hr,
      integral_mul_cauchyTransform hσi hh hC hr, ← integral_const_mul, ← integral_sub hwT hσT]
    set d := dens - t • σ₂
    have hd : ∀ᵐ x, dens x * cauchyTranspose h x - t * (σ x * cauchyTranspose h x) =
        d x * cauchyTranspose h x := by
      filter_upwards [Lp.coeFn_sub dens (t • σ₂), Lp.coeFn_smul t σ₂, hσ2.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
      ring
    have hd0 : ∀ᵐ x, x ∉ S → d x = 0 := by
      filter_upwards [Lp.coeFn_sub dens (t • σ₂), Lp.coeFn_smul t σ₂, hσ2.coeFn_toLp,
        beltramiDensity_ae_zero hm' hb' hk hs'] with x h1 h2 h3 h4 hx
      have hx' : R < ‖x‖ := not_le.1 fun h' => hx (mem_closedBall_zero_iff.2 h')
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4 hx', hs x hx', smul_zero, sub_zero]
    rw [integral_congr_ae hd, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := S)
      (hd0.mono fun x hx hxS => by rw [hx hxS, zero_mul])]
    refine (norm_integral_le_of_norm_le (g := fun x => A * ‖d x‖) ?_ (ae_of_all _ fun x => ?_)).trans ?_
    · exact ((integrable_of_ae_zero (R := R) (Lp.memLp d) (hd0.mono fun x hx h' => hx fun h'' =>
        not_lt.2 (mem_closedBall_zero_iff.1 h'') h')).norm.const_mul A).integrableOn
    · rw [norm_mul, mul_comm A]
      exact mul_le_mul_of_nonneg_left (hT x) (norm_nonneg _)
    · rw [integral_const_mul, mul_assoc A, mul_assoc A]
      refine mul_le_mul_of_nonneg_left ?_ hA
      rw [mul_assoc]
      exact (setIntegral_norm_coe_le d measure_closedBall_lt_top.ne).trans
        (mul_le_mul_of_nonneg_left (norm_beltramiDensity_sub_le hm hb hs ht) (Real.sqrt_nonneg _))
  have h0 : (∫ z, h z * principalRemainder (fun x => (0 : ℂ) * σ x) z) = 0 := by
    have := hbound 0 (by simp)
    simpa only [zero_mul, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      norm_le_zero_iff] using this
  set Cst := A * Real.sqrt (volume.real S) * (2 * B * ‖σ₂‖)
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsLittleO.of_bound fun ε hε => ?_)
  have hev : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ * B ≤ 1 / 2 ∧ Cst * ‖t‖ ≤ ε :=
    (((continuous_norm.mul continuous_const).tendsto' (0 : ℂ) 0 (by simp)).eventually
      (Iic_mem_nhds (by norm_num))).and
    (((continuous_const.mul continuous_norm).tendsto' (0 : ℂ) 0 (by simp)).eventually
      (Iic_mem_nhds hε))
  filter_upwards [hev] with t ht
  rw [h0, sub_zero, sub_zero, smul_eq_mul]
  refine (hbound t ht.1).trans ?_
  rw [pow_two ‖t‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

/-- The Cauchy transform of a test function, normalised at `0` and `1`, is the integral against
the kernel of the first variation. -/
theorem integral_variationKernel (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) (z : ℂ) :
    ∫ x, σ x * variationKernel z x =
      cauchyTransform σ z - (1 - z) * cauchyTransform σ 0 - z * cauchyTransform σ 1 := by
  have hi : ∀ a : ℂ, Integrable fun x => σ x / (a - x) := fun a => by
    have h := (locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport
      (hσ.continuous.comp (continuous_const.sub continuous_id))
      (hc.comp_homeomorph (Homeomorph.subLeft a))).comp_sub_left a
    simpa [smul_eq_mul, div_eq_mul_inv, Function.comp_def] using h
  simp only [cauchyTransform_apply]
  have e : (fun x => σ x * variationKernel z x) =ᵐ[volume] fun x => (π : ℂ)⁻¹ *
      (σ x / (z - x) - (1 - z) * (σ x / (0 - x)) - z * (σ x / (1 - x))) := by
    filter_upwards [(countable_singleton (0 : ℂ)).ae_notMem volume,
      (countable_singleton (1 : ℂ)).ae_notMem volume,
      (countable_singleton z).ae_notMem volume] with x h0 h1 hz
    rw [variationKernel_eq z h0 h1 hz]
    simp only [div_eq_mul_inv]
    ring
  rw [integral_congr_ae e, integral_const_mul]
  have h01 : Integrable fun x => σ x / (z - x) - (1 - z) * (σ x / (0 - x)) :=
    (hi z).sub ((hi 0).const_mul _)
  rw [integral_sub h01 ((hi 1).const_mul _), integral_sub (hi z) ((hi 0).const_mul _),
    integral_const_mul, integral_const_mul]
  ring

/-- **The first variation for a smooth coefficient**: the normalised solutions of the coefficients
`t σ` are differentiable in `t` at zero, with derivative the integral against the kernel. -/
theorem exists_hasDerivAt_normalised_smooth (hσ : ContDiff ℝ ∞ σ) (hb : ∀ z, ‖σ z‖ ≤ B)
    (hs : ∀ z, R < ‖z‖ → σ z = 0) :
    ∃ e : ℂ → ℂ ≃ₜ ℂ,
      (∀ t : ℂ, ‖t‖ < 1 / (2 * (B + 1)) → IsNormalised (‖t‖ * B) (e t) ∧ ContDiff ℝ ∞ (e t) ∧
        ∀ z, wirtingerBar (e t) z = t * σ z * wirtinger (e t) z) ∧
      ∀ z, DifferentiableOn ℂ (fun t => e t z) (ball 0 (1 / (2 * (B + 1)))) ∧
        HasDerivAt (fun t => e t z) (∫ x, σ x * variationKernel z x) 0 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  set r₀ := 1 / (2 * (B + 1)) with hr₀
  have hr₀p : 0 < r₀ := by positivity
  set U := ball (0 : ℂ) r₀
  have hUk : ∀ t ∈ U, ‖t‖ * B ≤ 1 / 2 := fun t ht => by
    have h1 : ‖t‖ * (B + 1) ≤ r₀ * (B + 1) :=
      mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le (by positivity)
    have h2 : r₀ * (B + 1) = 1 / 2 := by rw [hr₀]; field_simp
    nlinarith [norm_nonneg t]
  set μ : ℂ → ℂ → ℂ := fun t z => t * σ z
  have hμc : ∀ t, ContDiff ℝ ∞ (μ t) := fun t => contDiff_const.mul hσ
  have hμm : ∀ t, AEStronglyMeasurable (μ t) volume := fun t =>
    (hμc t).continuous.aestronglyMeasurable
  have hμb : ∀ t z, ‖μ t z‖ ≤ ‖t‖ * B := fun t z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
  have hμh : ∀ t ∈ U, ∀ z, ‖μ t z‖ ≤ 1 / 2 := fun t ht z => (hμb t z).trans (hUk t ht)
  have hμs : ∀ t z, R < ‖z‖ → μ t z = 0 := fun t z hz => by simp [μ, hs z hz]
  choose! F hF hbij hbel hae hfar using fun t (ht : t ∈ U) =>
    exists_smooth_principal_solution (hμc t) (hμh t ht) (by norm_num) (hμs t)
  choose! e he heN heB using fun t (ht : t ∈ U) =>
    exists_isNormalised ((hF t ht).of_le (by simp)) (hbij t ht) (fun z => (hbel t ht z).2)
      (fun z => (hbel t ht z).1) (hμb t)
  have hes : ∀ t ∈ U, ContDiff ℝ ∞ (e t) := fun t ht => by
    rw [show ⇑(e t) = fun z => (F t z - F t 0) / (F t 1 - F t 0) from funext (he t ht)]
    exact ((hF t ht).sub contDiff_const).div_const _
  refine ⟨e, fun t ht => ⟨heN t (mem_ball_zero_iff.2 ht), hes t (mem_ball_zero_iff.2 ht),
    heB t (mem_ball_zero_iff.2 ht)⟩, fun z => ?_⟩
  -- the displacement, its bound, and its averages
  set D : ℂ → ℂ → ℂ := fun t x => F t x - x
  set R' := max R 0 + 1
  set C₀ := π⁻¹ * (volume.real (closedBall (0 : ℂ) (max R 0)) * ((1 / 2) / (1 - 1 / 2)))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbd : ∀ t ∈ U, ∀ x, ‖D t x‖ ≤ R' + C₀ + R' := by
    intro t ht x
    have hC : ∀ w : ℂ, R' ≤ ‖w‖ → ‖F t w - w‖ ≤ C₀ := fun w hw => by
      rw [hfar t ht w (by linarith [le_max_left R 0])]
      exact norm_principalRemainder_le (hμm t) (hμh t ht) (by norm_num)
        (fun y hy => hμs t y ((le_max_left R 0).trans_lt hy)) hw
    have hR' : 0 ≤ R' := by positivity
    rcases le_total R' ‖x‖ with h | h
    · exact (hC x h).trans (by linarith)
    · refine (norm_sub_le _ _).trans (add_le_add ?_ h)
      exact norm_le_of_isOpenMap (hF t ht).continuous
        (isOpenMap_of_normSq_lt ((hF t ht).of_le (by simp)) fun w => (hbel t ht w).2)
        (fun w hw => (norm_le_norm_add_norm_sub' _ w).trans
          (add_le_add hw.le (hC w hw.ge))) h
  have hint : ∀ h : ℂ → ℂ, Measurable h → (∃ c : ℝ, ∀ x, ‖h x‖ ≤ c) → HasCompactSupport h →
      DifferentiableOn ℂ (fun t => ∫ x, h x * D t x) U := fun h hm hc hh => by
    refine (differentiableOn_integral_principalRemainder (k := 1 / 2) isOpen_ball
      (fun t _ => hμm t) hμh (by norm_num) (fun t _ => hμs t)
      (fun w => (differentiable_id.mul_const (σ w)).differentiableOn) hm hc hh).congr fun t ht => ?_
    exact integral_congr_ae ((hae t ht).mono fun x hx => by simp only [D] at hx ⊢; rw [hx])
  have hDd : ∀ w, DifferentiableOn ℂ (fun t => D t w) U := fun w =>
    differentiableOn_value_of_integral isOpen_ball
      (fun t ht => (hF t ht).continuous.sub continuous_id)
      (fun t _ => ⟨1, one_pos, R' + C₀ + R', fun s hs' x => hbd s hs'.2 x⟩) hint w
  have hcs : HasCompactSupport σ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) R) fun x hx =>
      mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (hs x h))
  -- the derivative of the displacement is the Cauchy transform
  have hD0 : ∀ w, HasDerivAt (fun t => D t w) (cauchyTransform σ w) 0 := by
    intro w
    let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
      { rIn := 1 / (2 * ((n : ℝ) + 1))
        rOut := 1 / ((n : ℝ) + 1)
        rIn_pos := by positivity
        rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity)
          (by linarith [n.cast_nonneg (α := ℝ)]) }
    let hn : ℕ → ℂ → ℂ := fun n x => (((φ n).normed volume (w - x) : ℝ) : ℂ)
    have hhc : ∀ n, Continuous (hn n) := fun n =>
      continuous_ofReal.comp ((φ n).continuous_normed.comp (continuous_const.sub continuous_id))
    have hhs : ∀ n, HasCompactSupport (hn n) := fun n =>
      ((φ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft w)).comp_left
        (g := ((↑) : ℝ → ℂ)) ofReal_zero
    have hlim : ∀ u : ℂ → ℂ, Continuous u →
        Tendsto (fun n => ∫ x, hn n x * u x) atTop (𝓝 (u w)) := fun u hu => by
      have heq : ∀ n, ∫ x, hn n x * u x = MeasureTheory.convolution ((φ n).normed volume) u
          (ContinuousLinearMap.lsmul ℝ ℝ) volume w := fun n => by
        rw [convolution_eq_swap]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp [hn, real_smul]
      simp only [heq]
      exact ContDiffBump.convolution_tendsto_right_of_continuous
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop
          (𝓝 0)) hu w
    refine hasDerivAt_of_tendsto_of_bounded (M := R' + C₀ + R') (g := fun n t => ∫ x, hn n x * D t x)
      (c := fun n => ∫ x, hn n x * cauchyTransform σ x) hr₀p (fun n => ?_) (fun n t ht => ?_)
      (fun n => ?_) (fun t ht => hlim _ ((hF t ht).continuous.sub continuous_id))
      (hlim _ (contDiff_cauchyTransform hσ hcs).1.continuous)
    · obtain ⟨c, hc⟩ := (hhc n).bounded_above_of_compact_support (hhs n)
      exact hint _ (hhc n).measurable ⟨c, hc⟩ (hhs n)
    · refine (norm_integral_le_of_norm_le ((((φ n).integrable_normed (μ := volume)).comp_sub_left
        w).mul_const (R' + C₀ + R')) (ae_of_all _ fun x => ?_)).trans_eq ?_
      · rw [norm_mul, norm_real, Real.norm_of_nonneg ((φ n).nonneg_normed _)]
        exact mul_le_mul_of_nonneg_left (hbd t ht x) ((φ n).nonneg_normed _)
      · rw [integral_mul_const, integral_sub_left_eq_self (fun x => (φ n).normed volume x),
          (φ n).integral_normed, one_mul]
    · obtain ⟨c, hc⟩ := (hhc n).bounded_above_of_compact_support (hhs n)
      obtain ⟨ρ, hρ⟩ := (hhs n).isBounded.subset_closedBall (0 : ℂ)
      refine (hasDerivAt_integral_principalRemainder hσ.continuous.aestronglyMeasurable hb hs
        (hhc n).aestronglyMeasurable hc fun x hx => image_eq_zero_of_notMem_tsupport fun hx' =>
          not_lt.2 (mem_closedBall_zero_iff.1 (hρ hx')) hx).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hr₀p] with t ht
      exact integral_congr_ae ((hae t ht).mono fun x hx => by simp only [D] at hx ⊢; rw [hx])
  -- the displacement vanishes at zero
  have hU0 : (0 : ℂ) ∈ U := mem_ball_self hr₀p
  have hD00 : ∀ w, D 0 w = 0 := by
    have h0 : principalRemainder (fun x => (0 : ℂ) * σ x) = 0 := by
      have h := norm_beltramiDensity_sub_le hσ.continuous.aestronglyMeasurable hb hs (t := 0)
        (by simp)
      rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_smul, sub_zero, norm_le_zero_iff] at h
      rw [principalRemainder, h, cauchyTransform_congr_ae (Lp.coeFn_zero ℂ 2 volume)]
      funext x
      simp [cauchyTransform]
    have hzero : (fun x => D 0 x) =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [hae 0 hU0] with x hx
      simp only [D]
      rw [hx, h0, Pi.zero_apply]
    exact fun w => congrFun
      (Measure.eq_of_ae_eq hzero ((hF 0 hU0).continuous.sub continuous_id) continuous_const) w
  have hne : ∀ t ∈ U, 1 + D t 1 - D t 0 ≠ 0 := fun t ht h => by
    refine one_ne_zero ((hbij t ht).1 (sub_eq_zero.1 ?_) : (1 : ℂ) = 0)
    simp only [D] at h
    linear_combination h
  have hrep : ∀ t ∈ U, e t z = (z + D t z - D t 0) / (1 + D t 1 - D t 0) := fun t ht => by
    rw [he t ht]
    simp only [D]
    ring_nf
  refine ⟨?_, ?_⟩
  · exact ((((hDd z).const_add z).sub (hDd 0)).div (((hDd 1).const_add 1).sub (hDd 0)) hne).congr
      hrep
  · have h := (((hD0 z).const_add z).sub (hD0 0)).div (((hD0 1).const_add 1).sub (hD0 0))
      (by simpa using hne 0 hU0)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.sub_apply, hD00, add_zero, sub_zero]
      rw [integral_variationKernel hσ hcs]
      ring
    · filter_upwards [ball_mem_nhds (0 : ℂ) hr₀p] with t ht using hrep t ht

end Smooth

end MeasurableRiemann
