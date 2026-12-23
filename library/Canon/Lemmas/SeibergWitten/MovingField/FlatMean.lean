/-
The value of a nearly subharmonic function on flat space is bounded by its mean.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.SeibergWitten.MovingField.Basic

/-!
# Values and means on flat space

Let `u ≥ 0` be a function on `ℂ × ℂ` whose Laplacian is bounded below. The mean of `u (p + σ x)` in
`x` for a fixed radial weight nearly increases with `σ`, because its derivative is the integral of
the Laplacian for another weight. So the value at `p` is bounded by the mean over a ball.

## Main results

* `SeibergWitten.MovingField.exists_mean_value`: the bound.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.MovingField

/-- The square of the Euclidean length of a vector. -/
private def lengthSq (x : ℂ × ℂ) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

private theorem contDiff_lengthSq : ContDiff ℝ ∞ lengthSq :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

private theorem one_le_lengthSq {x : ℂ × ℂ} (hx : x ∉ closedBall (0 : ℂ × ℂ) 1) :
    1 ≤ lengthSq x := by
  rw [mem_closedBall_zero_iff, not_le, Prod.norm_def, lt_max_iff] at hx
  rw [lengthSq]
  rcases hx with hx | hx <;> nlinarith [norm_nonneg x.1, norm_nonneg x.2]

private theorem fderiv_lengthSq (x v : ℂ × ℂ) :
    fderiv ℝ lengthSq x v = 2 * (⟪x.1, v.1⟫ + ⟪x.2, v.2⟫) := by
  have h : HasFDerivAt lengthSq _ x := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).norm_sq).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).norm_sq)
  rw [h.fderiv]
  simp
  ring

/-- A vector in the basis. -/
private theorem sum_inner_mul (L : ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ) :
    ∑ i, (⟪x.1, (axis i).1⟫ + ⟪x.2, (axis i).2⟫) * L (axis i) = L x := by
  have h : x = x.1.re • axis 0 + x.1.im • axis 1 + x.2.re • axis 2 + x.2.im • axis 3 := by
    ext <;> simp [axis]
  conv_rhs => rw [h, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp [Fin.sum_univ_four, axis, Complex.inner]

/-- A weight that vanishes for `t ≥ 1`. -/
private def weight (t : ℝ) : ℝ := expNegInvGlue (1 - t)

/-- The derivative of the weight, times `-2`. -/
private def weightDeriv (t : ℝ) : ℝ := 2 * ((1 - t)⁻¹ ^ 2 * expNegInvGlue (1 - t))

private theorem hasDerivAt_weight (t : ℝ) : HasDerivAt weight (-(weightDeriv t / 2)) t := by
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - t)).comp t
    ((hasDerivAt_id t).const_sub 1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp [weightDeriv]
  · simp [weight]

private theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem contDiff_weightDeriv : ContDiff ℝ ∞ weightDeriv := by
  have h : weightDeriv = fun t => -2 * deriv weight t := funext fun t => by
    rw [(hasDerivAt_weight t).deriv]
    ring
  rw [h]
  exact contDiff_const.mul (contDiff_infty_iff_deriv.1 contDiff_weight).2

private theorem weight_eq_zero {x : ℂ × ℂ} (hx : x ∉ closedBall (0 : ℂ × ℂ) 1) :
    weight (lengthSq x) = 0 ∧ weightDeriv (lengthSq x) = 0 := by
  have h := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (one_le_lengthSq hx))
  exact ⟨h, by rw [weightDeriv, h, mul_zero, mul_zero]⟩

private theorem fderiv_weight (x v : ℂ × ℂ) : fderiv ℝ (fun x => weight (lengthSq x)) x v =
    -(weightDeriv (lengthSq x) * (⟪x.1, v.1⟫ + ⟪x.2, v.2⟫)) := by
  have h := (hasDerivAt_weight (lengthSq x)).comp_hasFDerivAt x
    (contDiff_lengthSq.differentiable (by simp) x).hasFDerivAt
  have h' : HasFDerivAt (fun x => weight (lengthSq x)) _ x := h
  rw [h'.fderiv, smul_apply, fderiv_lengthSq, smul_eq_mul]
  ring

/-- Continuous functions that vanish outside of the ball are integrable. -/
private theorem integrable_of_eq_zero {f : ℂ × ℂ → ℝ} (hf : Continuous f)
    (h : ∀ x ∉ closedBall (0 : ℂ × ℂ) 1, f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 1) h)

private theorem add_smul_mem_closedBall (p : ℂ × ℂ) {x : ℂ × ℂ} {σ s : ℝ} (hσ : 0 ≤ σ) (hs : σ ≤ s)
    (hx : x ∈ closedBall (0 : ℂ × ℂ) 1) : p + σ • x ∈ closedBall p s := by
  rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hσ]
  exact (mul_le_of_le_one_right hσ (mem_closedBall_zero_iff.1 hx)).trans hs

variable {u : ℂ × ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (p : ℂ × ℂ) (σ : ℝ)

include hu

/-- The derivative of the mean in the scale. -/
private theorem hasDerivAt_mean :
    HasDerivAt (fun σ : ℝ => ∫ x, weightDeriv (lengthSq x) * u (p + σ • x))
      (σ * ∫ x, weight (lengthSq x) * flatLaplacian u (p + σ • x)) σ := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hw := contDiff_weight.comp contDiff_lengthSq
  have hw' := contDiff_weightDeriv.comp contDiff_lengthSq
  have h1 := PlaneIntegral.hasDerivAt_integral volume
    (F := fun q : ℝ × (ℂ × ℂ) => weightDeriv (lengthSq q.2) * u (p + q.1 • q.2))
    ((hw'.comp contDiff_snd).mul (hu.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))))
    (isCompact_closedBall 0 1) (fun s x hx => by simp [(weight_eq_zero hx).2]) σ
  refine h1.congr_deriv ?_
  have hd (x : ℂ × ℂ) : HasFDerivAt (fun x : ℂ × ℂ => p + σ • x)
      (σ • ContinuousLinearMap.id ℝ (ℂ × ℂ)) x := ((hasFDerivAt_id x).const_smul σ).const_add p
  have h2 (x : ℂ × ℂ) : deriv (fun r : ℝ => weightDeriv (lengthSq x) * u (p + r • x)) σ =
      ∑ i, -(fderiv ℝ (fun x => weight (lengthSq x)) x (axis i) *
        fderiv ℝ u (p + σ • x) (axis i)) := by
    have h3 : HasDerivAt (fun r : ℝ => p + r • x) x σ := by
      simpa using ((hasDerivAt_id σ).smul_const x).const_add p
    refine (((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt σ h3).const_mul
      (weightDeriv (lengthSq x))).deriv.trans ?_
    rw [← sum_inner_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [fderiv_weight]; ring
  have h4 := (hu.fderiv_right (m := ∞) (by simp)).comp
    (by fun_prop : ContDiff ℝ ∞ fun x : ℂ × ℂ => p + σ • x)
  have h5 (i : Fin 4) (x : ℂ × ℂ) : HasFDerivAt (fun x => fderiv ℝ u (p + σ • x) (axis i)) _ x :=
    (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp x
      (hd x)).clm_apply (hasFDerivAt_const (axis i) x)
  have h6 (i : Fin 4) : Continuous fun x => fderiv ℝ u (p + σ • x) (axis i) :=
    (h4.clm_apply contDiff_const).continuous
  have h7 : ContDiff ℝ ∞ fun x => weight (lengthSq x) := hw
  have h8 (i : Fin 4) : Continuous fun x => fderiv ℝ (fun x => weight (lengthSq x)) x (axis i) :=
    ((h7.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have h9 (i : Fin 4) : ∫ x, -(fderiv ℝ (fun x => weight (lengthSq x)) x (axis i) *
      fderiv ℝ u (p + σ • x) (axis i)) = ∫ x, weight (lengthSq x) *
        (σ * fderiv ℝ (fderiv ℝ u) (p + σ • x) (axis i) (axis i)) := by
    have h10 (x : ℂ × ℂ) : fderiv ℝ (fun x => fderiv ℝ u (p + σ • x) (axis i)) x (axis i) =
        σ * fderiv ℝ (fderiv ℝ u) (p + σ • x) (axis i) (axis i) := by
      rw [(h5 i x).fderiv]
      simp
    have h11 : Continuous fun x => fderiv ℝ (fun x => fderiv ℝ u (p + σ • x) (axis i)) x (axis i) :=
      (((h4.clm_apply contDiff_const).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const).continuous
    simp only [← h10]
    rw [integral_neg, ← integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable]
    · exact integrable_of_eq_zero ((h8 i).mul (h6 i)) fun x hx => by
        rw [fderiv_weight, (weight_eq_zero hx).2, zero_mul, neg_zero, zero_mul]
    · exact integrable_of_eq_zero (h7.continuous.mul h11) fun x hx => by
        rw [(weight_eq_zero hx).1, zero_mul]
    · exact integrable_of_eq_zero (h7.continuous.mul (h6 i)) fun x hx => by
        rw [(weight_eq_zero hx).1, zero_mul]
    · exact fun x _ => h7.differentiable (by simp) x
    · exact fun x _ => (h5 i x).differentiableAt
  have h10 (i : Fin 4) : Continuous fun x =>
      weight (lengthSq x) * (σ * fderiv ℝ (fderiv ℝ u) (p + σ • x) (axis i) (axis i)) := by
    have h := ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    fun_prop
  refine (integral_congr_ae (.of_forall h2)).trans ?_
  rw [integral_finsetSum _ fun i _ => ?_, Finset.sum_congr rfl fun i _ => h9 i,
    ← integral_finsetSum _ fun i _ => ?_, ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [flatLaplacian, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact integrable_of_eq_zero (h10 i) fun x hx => by rw [(weight_eq_zero hx).1, zero_mul]
  · exact integrable_of_eq_zero ((h8 i).mul (h6 i)).neg fun x hx => by
      rw [fderiv_weight, (weight_eq_zero hx).2, zero_mul, neg_zero, zero_mul, neg_zero]

omit σ in
/-- The mean nearly increases with the scale. -/
private theorem mul_integral_le {s N : ℝ} (hs : 0 ≤ s)
    (h : ∀ q ∈ closedBall p s, -N ≤ flatLaplacian u q) :
    u p * ∫ x, weightDeriv (lengthSq x) ≤ (∫ x, weightDeriv (lengthSq x) * u (p + s • x)) +
      N * s ^ 2 / 2 * ∫ x, weight (lengthSq x) := by
  have hd (σ : ℝ) := (hasDerivAt_mean hu p σ).add
    ((((hasDerivAt_id σ).pow 2).const_mul (N / 2)).mul_const (∫ x, weight (lengthSq x)))
  have h1 : MonotoneOn (fun σ : ℝ => (∫ x, weightDeriv (lengthSq x) * u (p + σ • x)) +
      N / 2 * σ ^ 2 * ∫ x, weight (lengthSq x)) (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun σ _ => (hd σ).continuousAt.continuousWithinAt)
      (fun σ _ => (hd σ).differentiableAt.differentiableWithinAt) fun σ hσ => ?_
    rw [interior_Icc] at hσ
    have h2 : -N * ∫ x, weight (lengthSq x) ≤
        ∫ x, weight (lengthSq x) * flatLaplacian u (p + σ • x) := by
      have h3 : Continuous fun x => weight (lengthSq x) :=
        (contDiff_weight.comp contDiff_lengthSq).continuous
      have h4 : Continuous (flatLaplacian u) := by
        have := ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
        unfold flatLaplacian
        fun_prop
      rw [← integral_const_mul]
      refine integral_mono
        ((integrable_of_eq_zero h3 fun x hx => (weight_eq_zero hx).1).const_mul _)
        (integrable_of_eq_zero (h3.mul (h4.comp (by fun_prop))) fun x hx => by
          rw [(weight_eq_zero hx).1, zero_mul]) fun x => ?_
      by_cases hx : x ∈ closedBall (0 : ℂ × ℂ) 1
      · refine (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (h _ ?_) (expNegInvGlue.nonneg _))
        exact add_smul_mem_closedBall p hσ.1.le hσ.2.le hx
      · simp only [(weight_eq_zero hx).1, zero_mul, mul_zero, le_refl]
    refine le_of_le_of_eq ?_ (hd σ).deriv.symm
    have h3 := mul_le_mul_of_nonneg_left h2 hσ.1.le
    simp only [id_eq]
    linarith
  have h2 := h1 (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
  simp only [zero_smul, add_zero, integral_mul_const] at h2
  linarith

omit hu p σ

/-- A function near a compact set comes from a smooth function. -/
private theorem exists_contDiff_eventuallyEq {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ v : ℂ × ℂ → ℝ, ContDiff ℝ ∞ v ∧ ∀ q ∈ A, v =ᶠ[𝓝 q] u := by
  obtain ⟨χ, hχ, -, h1, C, hC, hCU, h0⟩ := Manifold.exists_contDiff_eq_one_near hA hU hAU
  refine ⟨fun x => χ x * u x, contDiff_iff_contDiffAt.2 fun x => ?_, fun q hq => ?_⟩
  · by_cases hx : x ∈ C
    · exact hχ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds (hCU hx)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [h0 y hy, zero_mul]
  · filter_upwards [mem_nhdsSet_iff_forall.1 h1 q hq] with y hy
    rw [show χ y = 1 from hy, one_mul]

/-- **The value at the centre** of a function that is nearly subharmonic. -/
theorem exists_mean_value : ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (ℂ × ℂ)} {u : ℂ × ℂ → ℝ} {p : ℂ × ℂ}
    {s N : ℝ}, IsOpen U → ContDiffOn ℝ ∞ u U → 0 < s → closedBall p s ⊆ U → 0 ≤ N →
      (∀ q ∈ closedBall p s, 0 ≤ u q ∧ -N ≤ flatLaplacian u q) →
        u p ≤ C * ((s ^ 4)⁻¹ * ∫ q in closedBall p s, u q) + C * N * s ^ 2 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hw : Continuous fun x => weightDeriv (lengthSq x) :=
    (contDiff_weightDeriv.comp contDiff_lengthSq).continuous
  have hw0 (x : ℂ × ℂ) : 0 ≤ weightDeriv (lengthSq x) :=
    mul_nonneg two_pos.le (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  have hwc : HasCompactSupport fun x => weightDeriv (lengthSq x) :=
    .intro (isCompact_closedBall 0 1) fun x hx => (weight_eq_zero hx).2
  have ha : 0 < ∫ x, weightDeriv (lengthSq x) :=
    hw.integral_pos_of_hasCompactSupport_nonneg_nonzero hwc hw0 (x := 0)
      (by simp [weightDeriv, lengthSq])
  have hb : 0 ≤ ∫ x, weight (lengthSq x) := integral_nonneg fun x => expNegInvGlue.nonneg _
  obtain ⟨B, hB⟩ := hw.bounded_above_of_compact_support hwc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set a := ∫ x, weightDeriv (lengthSq x)
  set b := ∫ x, weight (lengthSq x)
  refine ⟨(B + b + 1) / a, by positivity, fun {U u p s N} hU hu hs hp hN h => ?_⟩
  obtain ⟨v, hv, hvu⟩ := exists_contDiff_eventuallyEq hU hu (isCompact_closedBall p s) hp
  have h1 (q) (hq : q ∈ closedBall p s) : v q = u q ∧ flatLaplacian v q = flatLaplacian u q :=
    ⟨(hvu q hq).eq_of_nhds, by simp only [flatLaplacian, (hvu q hq).fderiv.fderiv_eq]⟩
  have h2 := mul_integral_le hv p hs.le (N := N) fun q hq => by
    rw [(h1 q hq).2]
    exact (h q hq).2
  have h3 : ∫ x, weightDeriv (lengthSq x) * v (p + s • x) ≤
      B * ((s ^ 4)⁻¹ * ∫ q in closedBall p s, u q) := by
    let g := (closedBall p s).indicator u
    have hg : Integrable g := ((hu.continuousOn.mono hp).integrableOn_compact
      (isCompact_closedBall p s)).integrable_indicator measurableSet_closedBall
    have h4 : ∫ x, g (p + s • x) = (s ^ 4)⁻¹ * ∫ q in closedBall p s, u q := by
      rw [Measure.integral_comp_smul_of_nonneg volume (fun x => g (p + x)) s (hR := hs.le),
        integral_add_left_eq_self, integral_indicator measurableSet_closedBall, smul_eq_mul]
      simp
    rw [← h4, ← integral_const_mul]
    refine integral_mono (integrable_of_eq_zero (hw.mul (hv.continuous.comp (by fun_prop)))
      fun x hx => by rw [(weight_eq_zero hx).2, zero_mul])
      (((hg.comp_add_left p).comp_smul hs.ne').const_mul B) fun x => ?_
    by_cases hx : x ∈ closedBall (0 : ℂ × ℂ) 1
    · have h5 := add_smul_mem_closedBall p hs.le le_rfl hx
      simp only [g, indicator_of_mem h5, (h1 _ h5).1]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB x)) (h _ h5).1
    · simp only [(weight_eq_zero hx).2, zero_mul]
      exact mul_nonneg hB0 (indicator_nonneg (fun q hq => (h q hq).1) _)
  rw [(h1 p (mem_closedBall_self hs.le)).1] at h2
  have h4 : 0 ≤ (s ^ 4)⁻¹ * ∫ q in closedBall p s, u q := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_closedBall fun q hq => (h q hq).1)
  set X := (s ^ 4)⁻¹ * ∫ q in closedBall p s, u q
  have h5 : (B + b + 1) / a * X + (B + b + 1) / a * N * s ^ 2 =
      ((B + b + 1) * X + (B + b + 1) * (N * s ^ 2)) / a := by ring
  rw [h5, le_div_iff₀ ha]
  have h6 : 0 ≤ N * s ^ 2 := by positivity
  nlinarith [mul_nonneg hb h4, mul_nonneg hb h6, mul_nonneg hB0 h6]

end SeibergWitten.MovingField
