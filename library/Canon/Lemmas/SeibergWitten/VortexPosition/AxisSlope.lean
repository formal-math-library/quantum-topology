/-
The two-form of the zeros of a thin sheet along complex lines.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisTorsion
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetSlope

/-!
# The change of the almost complex structure

Near the axis the almost complex structure differs from the standard one by a linear function of
the distance. Against a thin sheet of zeros, this difference is a linear function of the first
moment of the zeros.

## Main definitions

* `SeibergWitten.VortexPosition.axisSlope`: the linear part of the almost complex structure.

## Main results

* `SeibergWitten.VortexPosition.exists_abs_integral_windingForm_change_le`: the two-form of the
  zeros.
* `SeibergWitten.VortexPosition.exists_abs_integral_connectionCurvature_le`: the curvature.
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace EmbeddedContact.IsStripForm

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ}

/-- **Linear functions of the first moment** are integrals against the form. -/
theorem integral_clm_mul_eq (hτ : IsStripForm τ r δ) {L : ℂ → ℂ →L[ℝ] ℝ} (hL : Continuous L)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (h0 : ∀ ζ, ζ ∉ K → L ζ = 0) :
    ∫ p : ℂ × ℂ, L p.1 p.2 * τ p ![(0, 1), (0, I)] = ∫ ζ, L ζ (fibreMoment τ ζ) := by
  have h1 := hτ.integrable_mul_apply (g := fun p => L p.1 p.2) (by fun_prop) hK hKr
    (fun p hp => by rw [h0 _ hp]; rfl) (0, 1) (0, I)
  rw [Measure.volume_eq_prod] at h1 ⊢
  rw [integral_prod _ h1]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  beta_reduce
  by_cases hζ : ζ ∈ K
  swap
  · simp [h0 _ hζ]
  have h2 : Integrable fun z => (τ (ζ, z) ![(0, 1), (0, I)] : ℂ) * z := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro
      (isCompact_closedBall (0 : ℂ) δ) fun z hz => by rw [hτ.eq_zero (by simpa using hz)]; simp)
    refine (continuous_ofReal.comp ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
      ![(0, 1), (0, I)]).continuous.comp (hτ.contDiffOn.continuousOn.comp_continuous (by fun_prop)
        fun z => ⟨hKr hζ, mem_univ z⟩))).mul continuous_id
  rw [fibreMoment, ← (L ζ).integral_comp_comm h2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [← real_smul, map_smul, smul_eq_mul, mul_comm]

end EmbeddedContact.IsStripForm

namespace SeibergWitten.VortexPosition

/-- The linear part of the slope of `J`-holomorphic curves near the axis. -/
def axisSlope (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((ContinuousLinearMap.apply ℝ (ℂ × ℂ)
    ((1, 0) : ℂ × ℂ)).comp ((fderiv ℝ J (ζ, 0)).comp (.inr ℝ ℂ ℂ)))

theorem axisSlope_apply (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (ζ v : ℂ) :
    axisSlope J ζ v = (fderiv ℝ J (ζ, 0) (0, v) (1, 0)).2 := rfl

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}

theorem IsAlongAxis.continuousOn_axisSlope (h : IsAlongAxis J K) :
    ContinuousOn (axisSlope J) (ball 0 2) := by
  have h1 : ContinuousOn (fun ζ : ℂ => fderiv ℝ J (ζ, 0)) (ball 0 2) :=
    (h.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp (by fun_prop)
      fun ζ hζ => mem_ball_zero_iff.2 (by simpa using hζ)
  exact continuousOn_const.clm_comp (continuousOn_const.clm_comp (h1.clm_comp continuousOn_const))

/-- The slope near the axis. -/
theorem IsAlongAxis.norm_sub_axisSlope_le (h : IsAlongAxis J K) {p : ℂ × ℂ} (hp : p ∈ ball 0 2) :
    ‖(J p (1, 0)).2 - axisSlope J p.1 p.2‖ ≤ |K| * ‖p.2‖ ^ 2 := by
  have hp1 : ‖p.1‖ < 2 := (norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp)
  have hq : ((p.1, 0) : ℂ × ℂ) ∈ ball 0 2 := mem_ball_zero_iff.2 (by simpa using hp1)
  have h2 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  have h3 : ‖p - (p.1, 0)‖ = ‖p.2‖ := by simp [h2]
  have hJ {z : ℂ × ℂ} (hz : z ∈ ball 0 2) := h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)
  have h4 {z : ℂ × ℂ} (hz : z ∈ ball 0 2) :
      ‖fderiv ℝ J z - fderiv ℝ J (p.1, 0)‖ ≤ |K| * ‖z - (p.1, 0)‖ :=
    (convex_ball (0 : ℂ × ℂ) 2).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ J) (𝕜 := ℝ)
      (fun q hq => ((hJ hq).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        one_ne_zero) (fun q hq => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (h.norm_iteratedFDeriv_le q hq).trans (le_abs_self K)) hq hz
  have h5 := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := J) (φ := fderiv ℝ J (p.1, 0))
    (C := |K| * ‖p.2‖) (𝕜 := ℝ) (fun q hq => (hJ hq.1).differentiableAt (by simp))
    (fun q hq => (h4 hq.1).trans (by
      gcongr
      exact mem_closedBall_iff_norm.1 hq.2))
    ((convex_ball (0 : ℂ × ℂ) 2).inter (convex_closedBall (p.1, 0) ‖p.2‖))
    ⟨hq, mem_closedBall_self (norm_nonneg _)⟩ ⟨hp, mem_closedBall_iff_norm.2 h3.le⟩
  rw [h3, h2] at h5
  have h6 := (ContinuousLinearMap.le_of_opNorm_le _ h5 ((1, 0) : ℂ × ℂ))
  have h7 := (norm_snd_le _).trans h6
  rw [sub_apply, sub_apply, h.apply_eq p.1 hp1] at h7
  simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero] at h7
  rw [axisSlope_apply]
  refine h7.trans_eq ?_
  simp
  ring

/-- A two-form on vertical vectors. -/
private theorem twoForm_vertical (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (u v : ℂ) :
    T ![(0, u), (0, v)] = (conj u * v).im * T ![(0, 1), (0, I)] := by
  have e (c : ℂ) : ((0, c) : ℂ × ℂ) = c.re • (0, 1) + c.im • (0, I) := by ext <;> simp
  rw [e u, e v]
  simp only [← twoForm_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, twoForm_self, twoForm_swap T (0, I) (0, 1), mul_im, conj_re, conj_im]
  ring

/-- The change of a two-form with small slope. -/
private theorem abs_slope_change_le {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {Q : ℝ}
    (hQ : ∀ x y, |T ![x, y] - T ![(0, x.2), (0, y.2)]| ≤ Q * (‖x‖ * ‖y‖)) {m m' : ℝ}
    (hm : m ≤ 1) {e e' : ℂ × ℂ} {N c : ℂ} (he : ‖e‖ ≤ m) (he' : ‖e'‖ ≤ m) (hN : ‖e.2 - N‖ ≤ m')
    (hc : ‖c‖ ≤ 1) : |T ![(I, 0) + e, (0, c) + e'] - T ![(I, 0), (0, c)] -
      (conj N * c).im * T ![(0, 1), (0, I)]| ≤ 3 * m * Q + (m ^ 2 + m') * ‖T‖ := by
  have hQ0 : 0 ≤ Q := by simpa using (abs_nonneg _).trans (hQ (1, 0) (1, 0))
  have hm0 := (norm_nonneg _).trans he
  have hm0' := (norm_nonneg _).trans hN
  have h1 := hQ e ((0, c) + e')
  have h2 := hQ (I, 0) e'
  have h3 := abs_twoForm_le T (0, e.2) (0, e'.2)
  have h4 := abs_twoForm_le T (0, e.2 - N) (0, c)
  rw [← twoForm_vertical]
  have h5 : ((0, e.2 - N) : ℂ × ℂ) = (0, e.2) - (0, N) := by ext <;> simp
  have h6 : ((0, ((0, c) + e').2) : ℂ × ℂ) = (0, c) + (0, e'.2) := by ext <;> simp
  have h7 : ((0 : ℂ), (0 : ℂ)) = 0 := rfl
  have h8 : ‖((0 : ℂ), e.2)‖ ≤ m := by simpa using (norm_snd_le e).trans he
  have h9 : ‖((0 : ℂ), e'.2)‖ ≤ m := by simpa using (norm_snd_le e').trans he'
  have h10 : ‖((0 : ℂ), c)‖ ≤ 1 := by simpa using hc
  have h11 : ‖((0 : ℂ), e.2 - N)‖ ≤ m' := by simpa using hN
  have h12 : ‖(0, c) + e'‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have h13 : ‖((I, 0) : ℂ × ℂ)‖ = 1 := by simp
  replace h1 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul he h12 (norm_nonneg _) hm0) hQ0)
  replace h2 := h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul h13.le he' (norm_nonneg _)
    zero_le_one) hQ0)
  replace h3 := h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left h8 (norm_nonneg T)) h9
    (norm_nonneg _) (by positivity))
  replace h4 := h4.trans (mul_le_mul (mul_le_mul_of_nonneg_left h11 (norm_nonneg T)) h10
    (norm_nonneg _) (by positivity))
  rw [h5] at h4
  rw [h6] at h1
  simp only [← twoForm_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h7,
    map_zero, LinearMap.zero_apply, sub_zero] at *
  set B := twoForm T
  have h14 : B (I, 0) (0, c) + B e (0, c) + (B (I, 0) e' + B e e') - B (I, 0) (0, c) -
      B (0, N) (0, c) = (B e (0, c) + B e e' - (B (0, e.2) (0, c) + B (0, e.2) (0, e'.2))) +
        B (I, 0) e' + B (0, e.2) (0, e'.2) + (B (0, e.2) (0, c) - B (0, N) (0, c)) := by ring
  rw [h14]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq (by ring))

variable {k : ℂ → ℝ}

/-- **The change of the two-form of the zeros** under the almost complex structure. -/
theorem exists_abs_integral_windingForm_change_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 < C ∧ ∀ {J r σ w A},
      IsThinSheet J K r σ w A → C * σ ≤ 1 → ∀ c : ℂ, ‖c‖ ≤ 1 →
        |(∫ p, axisCutoff k (σ ^ 3) p * (windingForm w A p ![J p (1, 0), J p (0, c)] -
          windingForm w A p ![I • (1, 0), I • (0, c)])) -
            ∫ ζ, k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * c)).im| ≤ C * σ ^ 6 := by
  obtain ⟨C, hC, hslope⟩ := exists_slope K
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hk.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨C + |K| + M * (3 * |K| * C + (K ^ 2 + |K|) * C), by positivity,
    fun {J r σ w A} h hCσ c hc1 => ?_⟩
  have hσ := h.pos
  have hσ1 : σ ≤ 1 := by linarith [h.lt_one]
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have hσ4 : σ ^ 4 < σ ^ 3 / 4 := by nlinarith [pow_pos hσ 3, h.lt_one]
  have hsup := tsupport_axisCutoff_subset_ball hk1 hs hs1
  have h0 : 0 ≤ M * (3 * |K| * C + (K ^ 2 + |K|) * C) * σ := by positivity
  have h0' : 0 ≤ |K| * σ := by positivity
  have h0'' : 0 ≤ C * σ := by positivity
  obtain ⟨hT, hTi, hTn, Q, hQi, hQn, hQ⟩ := hslope h (by linarith)
  set T := (ball 0 2).indicator (windingForm w A) with hTdef
  have hTin {p : ℂ × ℂ} (hp : p ∈ ball 0 2) : T p = windingForm w A p := indicator_of_mem hp _
  -- the linear function of the first moment
  let Λ : ℂ →L[ℝ] ℝ := imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ).flip (I * c)).comp
    conjCLE.toContinuousLinearMap)
  let L (ζ : ℂ) : ℂ →L[ℝ] ℝ := k ζ • Λ.comp (axisSlope J ζ)
  have hL1 (ζ z : ℂ) : L ζ z = k ζ * (conj (axisSlope J ζ z) * (I * c)).im := rfl
  have hLs : tsupport L ⊆ tsupport k := tsupport_smul_subset_left k _
  have hL : Continuous L := (hk.continuous.continuousOn.smul (continuousOn_const.clm_comp
    h.isAlongAxis.continuousOn_axisSlope)).continuous_of_tsupport_subset isOpen_ball
      ((hLs.trans hk1).trans (ball_subset_ball one_le_two))
  have hk2 := hk1.trans (ball_subset_ball (one_le_two (α := ℝ)))
  have h1 : ∫ ζ, k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * c)).im =
      ∫ p : ℂ × ℂ, L p.1 p.2 * T p ![(0, 1), (0, I)] := by
    rw [hT.integral_clm_mul_eq hL hc.isCompact hk2 fun ζ hζ =>
      image_eq_zero_of_notMem_tsupport fun h => hζ (hLs h)]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    beta_reduce
    rw [hL1]
    by_cases hζ : ζ ∈ tsupport k
    · rw [zeroMoment_eq (by linarith) hT (hk2 hζ)]
    · rw [image_eq_zero_of_notMem_tsupport hζ, zero_mul, zero_mul]
  have hi1 : Integrable fun p : ℂ × ℂ => L p.1 p.2 * T p ![(0, 1), (0, I)] :=
    hT.integrable_mul_apply (g := fun p => L p.1 p.2) (by fun_prop) hc.isCompact hk2 (fun p hp => by
      rw [hL1, image_eq_zero_of_notMem_tsupport hp, zero_mul]) _ _
  have hi2 : Integrable fun p => axisCutoff k (σ ^ 3) p *
      (windingForm w A p ![J p (1, 0), J p (0, c)] -
        windingForm w A p ![I • (1, 0), I • (0, c)]) := by
    have hτ := (contDiffOn_windingForm isOpen_ball h.isNearAxis.isVortexSection.contDiffOn
      h.isNearAxis.isVortexSection.contDiffOn_form).continuousOn
    have hJ (x : ℂ × ℂ) : ContinuousOn (fun p => J p x) (ball 0 2) :=
      h.isAlongAxis.contDiffOn.continuousOn.clm_apply continuousOn_const
    refine integrable_mul_of_tsupport_subset (contDiff_axisCutoff hk).continuous
      (hasCompactSupport_axisCutoff hs hc) hsup ((hτ.eval (continuousOn_pi.2 fun i => ?_)).sub
        (hτ.eval continuousOn_const))
    fin_cases i
    exacts [hJ _, hJ _]
  have hQ0 (p) : 0 ≤ Q p := by simpa using (abs_nonneg _).trans (hQ p (1, 0) (1, 0))
  have hm : |K| * σ ^ 4 ≤ 1 := by
    have : |K| * σ ^ 4 ≤ |K| * σ := by
      gcongr
      exact pow_le_of_le_one hσ.le hσ1 (by norm_num)
    linarith
  -- the difference
  have h2 (p : ℂ × ℂ) : |axisCutoff k (σ ^ 3) p *
      (windingForm w A p ![J p (1, 0), J p (0, c)] -
        windingForm w A p ![I • (1, 0), I • (0, c)]) - L p.1 p.2 * T p ![(0, 1), (0, I)]| ≤
      |k p.1| * (3 * (|K| * σ ^ 4) * Q p + ((|K| * σ ^ 4) ^ 2 + |K| * (σ ^ 4) ^ 2) * ‖T p‖) := by
    have h3 : 0 ≤ |k p.1| * (3 * (|K| * σ ^ 4) * Q p +
        ((|K| * σ ^ 4) ^ 2 + |K| * (σ ^ 4) ^ 2) * ‖T p‖) := by
      have := hQ0 p
      positivity
    by_cases hp : p ∈ ball 0 2
    swap
    · have h4 : T p = 0 := indicator_of_notMem hp _
      rw [h4] at h3 ⊢
      rw [image_eq_zero_of_notMem_tsupport fun h => hp (hsup h)]
      simpa using h3
    rcases lt_or_ge (σ ^ 4) ‖p.2‖ with h4 | h4
    · rw [hT.eq_zero h4] at h3
      rw [← hTin hp, hT.eq_zero h4]
      simpa using h3
    have h5 := h.isAlongAxis.norm_sub_smul_le hp (1, 0)
    have h6 := h.isAlongAxis.norm_sub_smul_le hp (0, c)
    have h7 := h.isAlongAxis.norm_sub_axisSlope_le hp
    have h8 := abs_slope_change_le (hQ p) hm (e := J p (1, 0) - I • (1, 0))
      (e' := J p (0, c) - I • (0, c)) (N := axisSlope J p.1 p.2) (c := I * c)
      (m' := |K| * (σ ^ 4) ^ 2) (h5.trans (by simp; gcongr)) (h6.trans (by
        simp only [Prod.norm_mk, norm_zero]
        rw [max_eq_right (norm_nonneg _)]
        exact (mul_le_of_le_one_right (by positivity) hc1).trans (by gcongr)))
      (by simpa using h7.trans (by gcongr)) (by simpa using hc1)
    have e1 : ((I, 0) : ℂ × ℂ) = I • (1, 0) := by ext <;> simp
    have e2 : ((0, I * c) : ℂ × ℂ) = I • (0, c) := by ext <;> simp
    rw [e1, e2, add_sub_cancel, add_sub_cancel] at h8
    rw [axisCutoff_eq hs (by linarith), ← hTin hp, hL1, mul_assoc, ← mul_sub, abs_mul]
    gcongr
  set D := ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)
  have hi3 : IntegrableOn (fun p => M * (3 * (|K| * σ ^ 4) * Q p +
      ((|K| * σ ^ 4) ^ 2 + |K| * (σ ^ 4) ^ 2) * ‖T p‖)) D :=
    ((hQi.const_mul _).add (hTi.norm.integrableOn.const_mul _)).const_mul _
  rw [h1, ← integral_sub hi2 hi1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
    fun p hp => abs_nonpos_iff.1 ((h2 p).trans_eq (by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨hk1 h, mem_univ _⟩, abs_zero, zero_mul])),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi3 (.of_forall fun p => (h2 p).trans ?_)).trans ?_
  · have := hQ0 p
    gcongr
    exact hM _
  rw [integral_const_mul, integral_add (hQi.const_mul _) (hTi.norm.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul]
  have h3 : ∫ p in D, ‖T p‖ ≤ C :=
    (setIntegral_le_integral hTi.norm (.of_forall fun _ => norm_nonneg _)).trans hTn
  calc _ ≤ M * (3 * (|K| * σ ^ 4) * (C * σ ^ 2) +
        ((|K| * σ ^ 4) ^ 2 + |K| * (σ ^ 4) ^ 2) * C) := by gcongr
    _ = M * (3 * |K| * C + (K ^ 2 + |K|) * C * σ ^ 2) * σ ^ 6 := by
      rw [← sq_abs K]
      ring
    _ ≤ _ := by
      gcongr
      have h4 : M * (3 * |K| * C + (K ^ 2 + |K|) * C * σ ^ 2) ≤
          M * (3 * |K| * C + (K ^ 2 + |K|) * C) := by
        gcongr M * (_ + ?_)
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hσ.le hσ1)
      linarith [abs_nonneg K]

/-- **The part of type `(0, 2)`** of the curvature for the standard structure. -/
theorem exists_abs_integral_connectionCurvature_le (K : ℝ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) (hk1 : tsupport k ⊆ ball 0 1) : ∃ C, 0 < C ∧ ∀ {J r σ w A},
      IsThinSheet J K r σ w A → C * σ ≤ 1 → ∀ c : ℂ, ‖c‖ ≤ 1 →
        |(∫ p, axisCutoff k (σ ^ 3) p * (connectionCurvature A p (I • (1, 0)) (I • (0, c)) -
          connectionCurvature A p (1, 0) (0, c))) -
            2 * π * ∫ ζ, k ζ * (conj (axisSlope J ζ (zeroMoment w A ζ)) * (I * c)).im| ≤
              C * σ ^ 6 := by
  obtain ⟨C₁, hC₁, htorsion⟩ := exists_abs_integral_axisCutoff_torsion_le K hk hc hk1
  obtain ⟨C₂, hC₂, hpullback⟩ := exists_abs_integral_axisCutoff_pullback_le K hk hc hk1
  obtain ⟨C₃, hC₃, hchange⟩ := exists_abs_integral_windingForm_change_le K hk hc hk1
  refine ⟨C₁ + C₂ + 7 * C₃, by positivity, fun {J r σ w A} h hCσ c hc1 => ?_⟩
  have hσ := h.pos
  have hs : 0 < σ ^ 3 := by positivity
  have hs1 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le (by linarith [h.lt_one])
  have hsup := tsupport_axisCutoff_subset_ball hk1 hs hs1
  have h1 := htorsion h (1, 0) (0, c)
  have h2 := hpullback h (1, 0) (0, c)
  have h3 := hchange h (by nlinarith) c hc1
  have hw := h.isNearAxis.isVortexSection.contDiffOn
  have hA := h.isNearAxis.isVortexSection.contDiffOn_form
  have hJ (x : ℂ × ℂ) : ContinuousOn (fun p => J p x) (ball 0 2) :=
    h.isAlongAxis.contDiffOn.continuousOn.clm_apply continuousOn_const
  have hi {F : ℂ × ℂ → ℝ} (hF : ContinuousOn F (ball 0 2)) :
      Integrable fun p => axisCutoff k (σ ^ 3) p * F p :=
    integrable_mul_of_tsupport_subset (contDiff_axisCutoff hk).continuous
      (hasCompactSupport_axisCutoff hs hc) hsup hF
  have hΩ := hA.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hΩJ : ContinuousOn (fun p => connectionCurvature A p (J p (1, 0)) (J p (0, c)))
      (ball 0 2) := ((hΩ.clm_apply (hJ _)).clm_apply (hJ _)).sub
        ((hΩ.clm_apply (hJ _)).clm_apply (hJ _))
  have hτ := (contDiffOn_windingForm isOpen_ball hw hA).continuousOn
  have hτJ : ContinuousOn (fun p => windingForm w A p ![J p (1, 0), J p (0, c)]) (ball 0 2) :=
    hτ.eval (continuousOn_pi.2 fun i => by
      fin_cases i
      exacts [hJ _, hJ _])
  have h4 := hi (hΩJ.sub (contDiffOn_connectionCurvature isOpen_ball hA (1, 0) (0, c)).continuousOn)
  have h5 := hi (hτJ.sub (continuousOn_windingForm isOpen_ball hw hA (I • (1, 0)) (I • (0, c))))
  have h6 := hi (((continuousOn_const (c := 2 * π)).mul hτJ |>.add hΩJ).sub ((continuousOn_const
    (c := 2 * π)).mul (continuousOn_windingForm isOpen_ball hw hA (I • (1, 0)) (I • (0, c))) |>.add
      (contDiffOn_connectionCurvature isOpen_ball hA (I • (1, 0)) (I • (0, c))).continuousOn))
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at h4 h5 h6
  simp only [defect_apply] at h2
  have h7 : ∫ p, axisCutoff k (σ ^ 3) p * (connectionCurvature A p (I • (1, 0)) (I • (0, c)) -
      connectionCurvature A p (1, 0) (0, c)) = (∫ p, axisCutoff k (σ ^ 3) p *
        (connectionCurvature A p (J p (1, 0)) (J p (0, c)) -
          connectionCurvature A p (1, 0) (0, c))) - (∫ p, axisCutoff k (σ ^ 3) p *
        (2 * π * windingForm w A p ![J p (1, 0), J p (0, c)] +
          connectionCurvature A p (J p (1, 0)) (J p (0, c)) -
            (2 * π * windingForm w A p ![I • (1, 0), I • (0, c)] +
              connectionCurvature A p (I • (1, 0)) (I • (0, c))))) + 2 * π *
        ∫ p, axisCutoff k (σ ^ 3) p * (windingForm w A p ![J p (1, 0), J p (0, c)] -
          windingForm w A p ![I • (1, 0), I • (0, c)]) := by
    rw [← integral_const_mul, ← integral_sub h4 h6]
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans
      (integral_add (h4.sub h6) (h5.const_mul (2 * π)))
    ring
  have h8 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp
  have h9 : ‖((0, c) : ℂ × ℂ)‖ ≤ 1 := by simpa using hc1
  rw [h8, mul_one] at h1 h2
  replace h1 := h1.trans (mul_le_of_le_one_right (by positivity) h9)
  replace h2 := h2.trans (mul_le_of_le_one_right (by positivity) h9)
  rw [h7, add_sub_assoc, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  have h10 := mul_le_mul_of_nonneg_left h3 Real.two_pi_pos.le
  have h11 : 2 * π * (C₃ * σ ^ 6) ≤ 7 * (C₃ * σ ^ 6) := by
    gcongr
    linarith [Real.pi_lt_d2]
  linarith [(abs_sub _ _).trans (add_le_add h1 h2)]

end SeibergWitten.VortexPosition
