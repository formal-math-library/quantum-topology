import Canon.Lemmas.StateIntegral.Kernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The inversion formula of Faddeev's quantum dilogarithm

The difference of the line integrals of the kernel above and below the origin is computed by the
residue there, giving `Φ_b(z) Φ_b(-z)` and `Φ_b(0)`.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped Real

noncomputable section

namespace StateIntegral

/-- The principal part at the origin of the kernel. -/
def phiPrincipalPart (b : ℝ) (z w : ℂ) : ℂ :=
  1 / (4 * w ^ 3) + -Complex.I * z / 2 / w ^ 2 +
    (-z ^ 2 / 2 - ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24) / w

/-- The exponential agrees with its quadratic Taylor polynomial to third order at zero. -/
theorem exp_sub_quadratic_isBigO :
    (fun x : ℂ => Complex.exp x - (1 + x + x ^ 2 / 2)) =O[𝓝 0] fun x => x ^ 3 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with x hx
  have h := Complex.exp_bound (mem_closedBall_zero_iff.1 hx) (by norm_num : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, pow_zero, pow_one] at h
  norm_num at h ⊢
  refine le_trans ?_ (le_trans h ?_)
  · exact le_of_eq (by ring_nf)
  · nlinarith [pow_nonneg (norm_nonneg x) 3]

/-- The hyperbolic sine agrees with its cubic Taylor polynomial to fourth order at zero. -/
theorem sinh_sub_cubic_isBigO :
    (fun x : ℂ => Complex.sinh x - (x + x ^ 3 / 6)) =O[𝓝 0] fun x => x ^ 4 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with x hx
  have h1 := Complex.exp_bound (mem_closedBall_zero_iff.1 hx) (by norm_num : 0 < 4)
  have h2 := Complex.exp_bound (x := -x) (by simpa using mem_closedBall_zero_iff.1 hx)
    (by norm_num : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, pow_zero, pow_one, norm_neg] at h1 h2
  norm_num at h1 h2 ⊢
  have e : Complex.sinh x - (x + x ^ 3 / 6) =
      ((Complex.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) -
        (Complex.exp (-x) - (1 + -x + x ^ 2 / 2 + (-x) ^ 3 / 6))) / 2 := by
    rw [Complex.sinh]; ring
  rw [e, norm_div, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans ?_
  nlinarith [pow_nonneg (norm_nonneg x) 4]

/-- `sinh (a w)` is bounded by a multiple of `w` near zero. -/
theorem isBigO_sinh_mul_id (a : ℂ) :
    (fun w : ℂ => Complex.sinh (a * w)) =O[𝓝 0] fun w => w := by
  have h : HasDerivAt (fun w : ℂ => Complex.sinh (a * w)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).csinh
  simpa using h.isBigO_sub

/-- For non-zero `a`, `w` is bounded by a multiple of `sinh (a w)` near zero. -/
theorem isBigO_id_sinh_mul {a : ℂ} (ha : a ≠ 0) :
    (fun w : ℂ => w) =O[𝓝 0] fun w => Complex.sinh (a * w) := by
  have h : HasDerivAt (fun w : ℂ => Complex.sinh (a * w)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).csinh
  have hl : (fun w : ℂ => Complex.sinh (a * w) - a * w) =o[𝓝 0] fun w => a * w := by
    refine IsLittleO.trans_isBigO ?_ ((isBigO_refl _ _).const_mul_right ha)
    simpa [mul_comm] using h.isLittleO
  refine ((isBigO_refl (fun w : ℂ => w) _).const_mul_right ha).trans ?_
  simpa using hl.right_isBigO_add

/-- The kernel minus its principal part is bounded near zero. -/
theorem phiKernel_sub_principalPart_isBigO_one {b : ℝ} (hb : 0 < b) (z : ℂ) :
    (fun w => phiKernel b z w - phiPrincipalPart b z w) =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hi : (b : ℂ)⁻¹ ≠ 0 := inv_ne_zero hb'
  set q : ℂ → ℂ := fun w => 1 + -2 * Complex.I * z * w +
    (-2 * z ^ 2 - ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 6) * w ^ 2 with hq
  set u : ℂ → ℂ := fun w => -2 * Complex.I * z * w with hu
  set S : ℂ → ℂ := fun w => Complex.sinh ((b : ℂ) * w) with hS
  set T : ℂ → ℂ := fun w => Complex.sinh ((b : ℂ)⁻¹ * w) with hT
  have hmul : ∀ a : ℂ, (fun w : ℂ => a * w) =O[𝓝 0] fun w => w := fun a =>
    (isBigO_refl _ _).const_mul_left a
  have tends : ∀ a : ℂ, Tendsto (fun w : ℂ => a * w) (𝓝 0) (𝓝 0) := fun a =>
    (by fun_prop : Continuous fun w : ℂ => a * w).tendsto' 0 0 (mul_zero a)
  have he : ∀ a : ℂ, (fun w : ℂ => Complex.sinh (a * w) - (a * w + (a * w) ^ 3 / 6))
      =O[𝓝 0] fun w => w ^ 4 := fun a =>
    (sinh_sub_cubic_isBigO.comp_tendsto (tends a)).trans ((hmul a).pow 4)
  have hexp : (fun w : ℂ => Complex.exp (u w) - (1 + u w + u w ^ 2 / 2))
      =O[𝓝 0] fun w => w ^ 3 :=
    (exp_sub_quadratic_isBigO.comp_tendsto (tends _)).trans ((hmul _).pow 3)
  have hbdd : ∀ f : ℂ → ℂ, Continuous f → f =O[𝓝 0] fun _ => (1 : ℂ) := fun f hf =>
    (hf.tendsto 0).isBigO_one ℂ
  have hN : (fun w => Complex.exp (u w) * w ^ 2 - S w * T w * q w) =O[𝓝 0] fun w => w ^ 5 := by
    set R : ℂ → ℂ := fun w => ((b : ℂ) * w + ((b : ℂ) * w) ^ 3 / 6)
    set R' : ℂ → ℂ := fun w => ((b : ℂ)⁻¹ * w + ((b : ℂ)⁻¹ * w) ^ 3 / 6)
    have h1 : (fun w => (Complex.exp (u w) - (1 + u w + u w ^ 2 / 2)) * w ^ 2)
        =O[𝓝 0] fun w => w ^ 5 := by
      exact (hexp.mul (isBigO_refl (fun w : ℂ => w ^ 2) _)).congr_right fun w => by ring
    have h2 : (fun w => (1 + u w + u w ^ 2 / 2) * w ^ 2 - R w * R' w * q w)
        =O[𝓝 0] fun w => w ^ 5 := by
      set s : ℂ := (b : ℂ) ^ 2 / 6 + ((b : ℂ)⁻¹) ^ 2 / 6
      refine IsBigO.congr_left (f₁ := fun w => w ^ 5 *
        (-((s + w ^ 2 / 36) * (-2 * Complex.I * z)) -
          w * (1 / 36 + (s + w ^ 2 / 36) * (-2 * z ^ 2 - ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 6))))
        ?_ fun w => ?_
      · simpa using (isBigO_refl (fun w : ℂ => w ^ 5) _).mul (hbdd _ (by fun_prop))
      · simp only [R, R', hq, hu, s]
        field_simp
        ring_nf
        simp only [Complex.I_sq]
        ring
    have h3 : (fun w => (S w - R w) * T w * q w) =O[𝓝 0] fun w => w ^ 5 := by
      simpa [← pow_succ] using
        ((he (b : ℂ)).mul (isBigO_sinh_mul_id (b : ℂ)⁻¹)).mul (hbdd q (by fun_prop))
    have h4 : (fun w => R w * (T w - R' w) * q w) =O[𝓝 0] fun w => w ^ 5 := by
      have hR : R =O[𝓝 0] fun w => w := by
        have := (isBigO_refl (fun w : ℂ => w) (𝓝 0)).mul
          (hbdd (fun w => (b : ℂ) + (b : ℂ) ^ 3 * w ^ 2 / 6) (by fun_prop))
        simp only [mul_one] at this
        exact this.congr_left fun w => by simp only [R]; ring
      simpa [← pow_succ'] using (hR.mul (he (b : ℂ)⁻¹)).mul (hbdd q (by fun_prop))
    exact (((h1.add h2).sub h3).sub h4).congr_left fun w => by ring
  have hD : (fun w : ℂ => w ^ 5) =O[𝓝 0] fun w => 4 * S w * T w * w ^ 3 := by
    have := (((isBigO_id_sinh_mul hb').mul (isBigO_id_sinh_mul hi)).mul
      (isBigO_refl (fun w : ℂ => w ^ 3) (𝓝 0))).const_mul_right (c := (4 : ℂ)) (by norm_num)
    refine this.congr (fun w => by ring) (fun w => by simp only [hS, hT]; ring)
  have hH : ∀ᶠ w in 𝓝[≠] (0 : ℂ), phiKernel b z w - phiPrincipalPart b z w =
      (Complex.exp (u w) * w ^ 2 - S w * T w * q w) * (4 * S w * T w * w ^ 3)⁻¹ := by
    have hz : ∀ᶠ w in 𝓝[≠] (0 : ℂ), S w ≠ 0 ∧ T w ≠ 0 := by
      have aux : ∀ a : ℂ, a ≠ 0 → ∀ᶠ w in 𝓝[≠] (0 : ℂ), Complex.sinh (a * w) ≠ 0 := fun a ha => by
        filter_upwards [(isBigO_id_sinh_mul ha).eq_zero_imp.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with w h hw h0
        exact hw (h h0)
      exact (aux (b : ℂ) hb').and (aux (b : ℂ)⁻¹ hi)
    filter_upwards [hz, self_mem_nhdsWithin] with w ⟨hs, ht⟩ hw
    have hw' : w ≠ 0 := hw
    have e : w / (b : ℂ) = (b : ℂ)⁻¹ * w := div_eq_inv_mul _ _
    simp only [phiKernel, phiPrincipalPart, hS, hT, hq, hu] at hs ht ⊢
    rw [e]
    generalize Complex.sinh ((b : ℂ) * w) = σ at hs ⊢
    generalize Complex.sinh ((b : ℂ)⁻¹ * w) = τ at ht ⊢
    field_simp
    ring
  refine IsBigO.congr' ?_ (hH.mono fun _ h => h.symm) .rfl
  have h5 : (fun w : ℂ => (4 * S w * T w * w ^ 3)⁻¹) =O[𝓝[≠] 0] fun w => (w ^ 5)⁻¹ :=
    (hD.mono nhdsWithin_le_nhds).inv_rev
      (eventually_nhdsWithin_of_forall fun w hw h => absurd h (pow_ne_zero 5 hw))
  refine ((hN.mono nhdsWithin_le_nhds).mul h5).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact mul_inv_cancel₀ (pow_ne_zero 5 hw)

/-- The inverse cube is integrable on a line missing zero, with integral zero. -/
theorem integral_line_inv_pow_three {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun t : ℝ => 1 / (4 * ((t : ℂ) + c * Complex.I) ^ 3)) ∧
      ∫ t : ℝ, 1 / (4 * ((t : ℂ) + c * Complex.I) ^ 3) = 0 := by
  have hn : ∀ t : ℝ, (t : ℂ) + c * Complex.I ≠ 0 := fun t h =>
    hc (by simpa using congrArg Complex.im h)
  have hint : Integrable fun t : ℝ => 1 / (4 * ((t : ℂ) + c * Complex.I) ^ 3) := by
    refine ((integrable_inv_one_add_sq.comp_div hc).const_mul (1 / (4 * |c| ^ 3))).mono'
      (Continuous.div (by fun_prop) (by fun_prop) fun t => by simp [hn t]).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    set r : ℝ := ‖(t : ℂ) + c * Complex.I‖
    have hcr : |c| ≤ r := by simpa [r] using Complex.abs_im_le_norm ((t : ℂ) + c * Complex.I)
    have hr2 : r ^ 2 = c ^ 2 + t ^ 2 := by
      simp [r, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hr0 : 0 < r := norm_pos_iff.2 (hn t)
    have e : 1 / (4 * |c| ^ 3) * (1 + (t / c) ^ 2)⁻¹ = 1 / (4 * |c| * r ^ 2) := by
      rw [hr2]
      have : 0 < |c| := abs_pos.2 hc
      field_simp
      rw [sq_abs]
    rw [e]
    simp only [norm_div, norm_one, norm_mul, norm_pow, RCLike.norm_ofNat]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 4 * |c| * r ^ 2 ≤ 4 * r * r ^ 2 := by gcongr
      _ = 4 * r ^ 3 := by ring
  refine ⟨hint, ?_⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(1 / (8 * ((t : ℂ) + c * Complex.I) ^ 2)))
      (1 / (4 * ((t : ℂ) + c * Complex.I) ^ 3)) t := fun t => by
    have h := ((((hasDerivAt_id (t : ℂ)).add_const (c * Complex.I)).fun_pow 2).const_mul
      (8 : ℂ)).inv (by simp [hn t]) |>.neg |>.comp_ofReal
    refine (h.congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · have := hn t
      simp only [id_eq]
      field_simp
      ring
  have hlim : Tendsto (fun t : ℝ => -(1 / (8 * ((t : ℂ) + c * Complex.I) ^ 2)))
      (Bornology.cobounded ℝ) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => (t : ℂ) + c * Complex.I) (Bornology.cobounded ℝ)
        (Bornology.cobounded ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1
        (tendsto_atTop_mono (fun t => ?_) tendsto_norm_cobounded_atTop)
      simpa using Complex.abs_re_le_norm ((t : ℂ) + c * Complex.I)
    simpa [div_eq_mul_inv, mul_comm] using
      (((Filter.tendsto_inv₀_cobounded.comp h).pow 2).const_mul (-(1 / 8 : ℂ)))
  rw [IsOrderBornology.cobounded_eq, tendsto_sup] at hlim
  rw [integral_of_hasDerivAt_of_tendsto hd hint hlim.1 hlim.2, sub_zero]

/-- The residue computation: the kernel integrated above minus below the origin. -/
theorem integral_phiKernel_sub_neg_height {b c : ℝ} (hb : 0 < b) (hc : IsPhiHeight b c)
    (hc0 : 0 < c) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    (∫ t : ℝ, phiKernel b z (t + c * Complex.I)) -
        ∫ t : ℝ, phiKernel b z (t + (-c : ℝ) * Complex.I) =
      π * Complex.I * z ^ 2 + π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12 := by
  set f : ℂ → ℂ := fun w => phiKernel b z w - 1 / (4 * w ^ 3) with hf
  set a₁ : ℂ := -z ^ 2 / 2 - ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24 with ha₁
  have hd : ∀ w : ℂ, w ≠ 0 → |w.im| ≤ c → DifferentiableAt ℂ f w := fun w hw hy => by
    obtain ⟨-, h1, h2⟩ := hc
    rw [abs_of_pos hc0] at h1 h2
    exact (differentiableAt_phiKernel hb z hw (lt_of_le_of_lt (by gcongr) h1)
      (lt_of_le_of_lt (by gcongr) h2)).sub (by fun_prop (disch := simp [hw]))
  have hH : ∀ w : ℂ, phiKernel b z w - phiPrincipalPart b z w =
      f w - a₁ / (w - 0) - -Complex.I * z / 2 / (w - 0) ^ 2 := fun w => by
    simp only [hf, phiPrincipalPart, ← ha₁, sub_zero]
    ring
  have hpun : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ
      (fun w => phiKernel b z w - phiPrincipalPart b z w) w := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hc0)] with w hw hwc
    have hw0 : w ≠ 0 := hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hH)
    exact ((hd w hw0 ((Complex.abs_im_le_norm w).trans (mem_ball_zero_iff.1 hwc).le)).sub
      (by fun_prop (disch := simp [hw0]))).sub (by fun_prop (disch := simp [hw0]))
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hpun
    (((phiKernel_sub_principalPart_isBigO_one hb z).sub
      (isBigO_const_one ℂ _ _)).isBoundedUnder_le)
  obtain ⟨B, hB, hbd⟩ := exists_tendsto_bound_phiKernel hb hz c
  have hI : ∀ d : ℝ, IsPhiHeight b d → Integrable fun t : ℝ => f (t + d * Complex.I) := fun d hd' =>
    (integrable_phiKernel hb hd' hz).sub (integral_line_inv_pow_three hd'.1).1
  have key := Complex.integral_lineDiff_eq_sum_residues (f := f) (a := -c) (b := c)
    (S := {0}) (c := fun _ => a₁) (d := fun _ => -Complex.I * z / 2)
    (by linarith) (fun p hp => by simp [Finset.mem_singleton.1 hp, hc0])
    (fun w hw hw0 => hd w (by simpa using hw0) (abs_le.2 hw))
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      exact ⟨_, hlim.congr hH⟩)
    (hI (-c) hc.neg) (hI c hc) (B := fun R => B R + 1 / (4 * R))
    (by simpa using hB.add (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)) :
        Tendsto (fun R : ℝ => (1 : ℝ) / (4 * R)) atTop (𝓝 0)))
    (by
      filter_upwards [hbd, eventually_ge_atTop 1] with R hR hR1 y hy
      obtain ⟨p1, p2⟩ := hR y (abs_le.2 hy)
      have hR0 : 0 < R := by linarith
      have h3 : ∀ w : ℂ, |w.re| = R → ‖1 / (4 * w ^ 3)‖ ≤ 1 / (4 * R) := fun w hw => by
        have hRw : R ≤ ‖w‖ := hw ▸ Complex.abs_re_le_norm w
        simp only [norm_div, norm_one, norm_mul, norm_pow, RCLike.norm_ofNat]
        refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact hRw.trans (le_self_pow₀ (hR1.trans hRw) (by norm_num))
      exact ⟨(norm_sub_le _ _).trans (add_le_add p1 (h3 _ (by simp [abs_of_pos hR0]))),
        (norm_sub_le _ _).trans (add_le_add p2 (h3 _ (by simp [abs_of_pos hR0])))⟩)
  simp only [hf, Finset.sum_singleton,
    integral_sub (integrable_phiKernel hb hc hz) (integral_line_inv_pow_three hc.1).1,
    integral_sub (integrable_phiKernel hb hc.neg hz) (integral_line_inv_pow_three hc.neg.1).1,
    (integral_line_inv_pow_three hc.1).2, (integral_line_inv_pow_three hc.neg.1).2, sub_zero]
    at key
  rw [ha₁] at key
  linear_combination -key

/-- Reflecting the line of integration negates the argument of the kernel and the integral. -/
theorem integral_phiKernel_neg_height (b c : ℝ) (z : ℂ) :
    ∫ t : ℝ, phiKernel b z (t + (-c : ℝ) * Complex.I) =
      -∫ t : ℝ, phiKernel b (-z) (t + c * Complex.I) := by
  rw [← integral_neg_eq_self (fun t : ℝ => phiKernel b z (t + (-c : ℝ) * Complex.I)),
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : ((-t : ℝ) : ℂ) + (-c : ℝ) * Complex.I = -((t : ℂ) + c * Complex.I) := by
    push_cast; ring
  simp only [phiKernel, e, mul_neg, neg_mul, neg_div, Complex.sinh_neg, neg_neg,
    div_neg]

/-- The integrals of the kernel at opposite arguments add up to the quadratic exponent of inversion.
-/
theorem integral_phiKernel_add_neg {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : |z.im| < (b + b⁻¹) / 2) :
    (∫ t : ℝ, phiKernel b z (t + (π * min b b⁻¹ / 2 : ℝ) * Complex.I)) +
        ∫ t : ℝ, phiKernel b (-z) (t + (π * min b b⁻¹ / 2 : ℝ) * Complex.I) =
      π * Complex.I * z ^ 2 + π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12 := by
  have hm : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
  have h := integral_phiKernel_sub_neg_height hb (isPhiHeight_default hb) (by positivity) hz
  rw [integral_phiKernel_neg_height, sub_neg_eq_add] at h
  exact h

/-- The inversion formula. -/
theorem faddeevPhi_mul_neg {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    Complex.faddeevPhi b z * Complex.faddeevPhi b (-z) =
      Complex.exp (π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) *
        Complex.exp (π * Complex.I * z ^ 2) := by
  rw [faddeevPhi_eq hb hz, faddeevPhi_eq hb (by simpa using hz), ← Complex.exp_add,
    ← Complex.exp_add, integral_phiKernel_add_neg hb hz, add_comm]

/-- The value at the origin. -/
theorem faddeevPhi_zero {b : ℝ} (hb : 0 < b) :
    Complex.faddeevPhi b 0 =
      Complex.exp (π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24) := by
  have hz : |(0 : ℂ).im| < (b + b⁻¹) / 2 := by
    simp only [Complex.zero_im, abs_zero]; positivity
  have h := integral_phiKernel_add_neg hb hz
  rw [neg_zero] at h
  rw [faddeevPhi_eq hb hz]
  congr 1
  linear_combination h / 2

/-- The inversion formula with the value at the origin. -/
theorem faddeevPhi_mul_neg' {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    Complex.faddeevPhi b z * Complex.faddeevPhi b (-z) =
      Complex.faddeevPhi b 0 ^ 2 * Complex.exp (π * Complex.I * z ^ 2) := by
  rw [faddeevPhi_mul_neg hb hz, faddeevPhi_zero hb, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

end StateIntegral
