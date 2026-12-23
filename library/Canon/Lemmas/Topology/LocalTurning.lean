/-
The number of turns of an injective planar map about a point.
-/
import Canon.Lemmas.Topology.LogChange
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Complex

/-!
# Turning of a planar map about a point

The change of the logarithm of `t ↦ F (z + r * exp (2 π i t)) - F z` for all small `r` measures the
sense of an injective continuous map `F` near `z`.  It does not change when `F` is composed on
either side with maps whose derivative has positive determinant, nor when the point moves.

## Main definitions and results

* `Complex.HasTurning F z d`: the change of the logarithm is `d` on all small circles.
* `Complex.exists_hasTurning`: injective continuous maps have a turning, locally constant.
* `Complex.HasTurning.comp_left`, `Complex.HasTurning.comp_right`: positive changes of coordinates.
-/

open Set Filter Topology
open scoped Real unitInterval

noncomputable section

namespace Complex

/-- The point at time `t` of the circle of radius `r` around `z`. -/
def smallCircle (z : ℂ) (r : ℝ) (t : I) : ℂ :=
  z + r * Complex.exp (2 * π * Complex.I * t)

/-- The change of the logarithm of `F - F z` along all small circles around `z` is `d`. -/
def HasTurning (F : ℂ → ℂ) (z d : ℂ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), logChange (fun t => F (smallCircle z r t) - F z) = d

/-- A family of closed curves without zeros has one change of the logarithm. -/
theorem logChange_eq_of_loops {G : I × I → ℂ} (hG : Continuous G) (h0 : ∀ p, G p ≠ 0)
    (hloop : ∀ u, G (u, 0) = G (u, 1)) :
    logChange (fun t => G (0, t)) = logChange (fun t => G (1, t)) := by
  have h := logChange_boundary hG h0
  simp only [hloop] at h
  linear_combination -h

/-- The circle is closed. -/
theorem smallCircle_zero_eq_one (z : ℂ) (r : ℝ) : smallCircle z r 0 = smallCircle z r 1 := by
  simp [smallCircle, Complex.exp_two_pi_mul_I]

/-- The circle has the radius `r`. -/
theorem norm_smallCircle_sub (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    ‖smallCircle z r t - z‖ = r := by
  simp [smallCircle, Complex.norm_exp, abs_of_nonneg hr]

/-- The circle depends continuously on its centre, its radius and the time. -/
theorem continuous_smallCircle :
    Continuous fun q : ℂ × ℝ × I => smallCircle q.1 q.2.1 q.2.2 := by
  unfold smallCircle
  fun_prop

/-- Circles in a domain of injectivity that move continuously carry one change of the
logarithm. -/
theorem logChange_circle_eq {F : ℂ → ℂ} {K : Set ℂ} (hF : ContinuousOn F K) (hinj : InjOn F K)
    {z : I → ℂ} {r : I → ℝ} (hz : Continuous z) (hr : Continuous r) (hr0 : ∀ u, 0 < r u)
    (hK : ∀ u t, smallCircle (z u) (r u) t ∈ K) (hzK : ∀ u, z u ∈ K) :
    logChange (fun t => F (smallCircle (z 0) (r 0) t) - F (z 0)) =
      logChange (fun t => F (smallCircle (z 1) (r 1) t) - F (z 1)) := by
  refine logChange_eq_of_loops
    (G := fun p => F (smallCircle (z p.1) (r p.1) p.2) - F (z p.1)) ?_ (fun p h => ?_) fun u => by
      simp only [smallCircle_zero_eq_one]
  · exact (hF.comp_continuous (continuous_smallCircle.comp ((hz.comp continuous_fst).prodMk
      ((hr.comp continuous_fst).prodMk continuous_snd))) fun p => hK p.1 p.2).sub
        (hF.comp_continuous (hz.comp continuous_fst) fun p => hzK p.1)
  · have h1 := congrArg (‖· - z p.1‖) (hinj (hK p.1 p.2) (hzK p.1) (sub_eq_zero.1 h))
    simp only [norm_smallCircle_sub _ (hr0 p.1).le, sub_self, norm_zero] at h1
    exact (hr0 p.1).ne' h1

/-- Two circles in a closed ball of injectivity have one change of the logarithm. -/
theorem logChange_circle_eq_of_ball {F : ℂ → ℂ} {a : ℂ} {ρ : ℝ}
    (hF : ContinuousOn F (Metric.closedBall a ρ)) (hinj : InjOn F (Metric.closedBall a ρ))
    {z z' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : ‖z - a‖ + r ≤ ρ)
    (h' : ‖z' - a‖ + r' ≤ ρ) :
    logChange (fun t => F (smallCircle z r t) - F z) =
      logChange (fun t => F (smallCircle z' r' t) - F z') := by
  let zu : I → ℂ := fun u => (1 - (u : ℝ)) • z + (u : ℝ) • z'
  let ru : I → ℝ := fun u => (1 - (u : ℝ)) * r + (u : ℝ) * r'
  have hu : ∀ u : I, 0 ≤ (u : ℝ) ∧ 0 ≤ 1 - (u : ℝ) := fun u => ⟨u.2.1, by linarith [u.2.2]⟩
  have hr0 : ∀ u, 0 < ru u := fun u => by
    rcases (hu u).1.lt_or_eq with hpos | hzero
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hu u).2 hr.le) (mul_pos hpos hr')
    · simp [ru, ← hzero, hr]
  have hbound : ∀ u, ‖zu u - a‖ + ru u ≤ ρ := fun u => by
    have e : zu u - a = (1 - (u : ℝ)) • (z - a) + (u : ℝ) • (z' - a) := by
      simp [zu]; ring
    have := norm_add_le ((1 - (u : ℝ)) • (z - a)) ((u : ℝ) • (z' - a))
    rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg (hu u).1,
      Real.norm_of_nonneg (hu u).2] at this
    nlinarith [mul_le_mul_of_nonneg_left h (hu u).2, mul_le_mul_of_nonneg_left h' (hu u).1]
  have e0 : zu 0 = z ∧ ru 0 = r := by simp [zu, ru]
  have e1 : zu 1 = z' ∧ ru 1 = r' := by simp [zu, ru]
  have := logChange_circle_eq hF hinj (z := zu) (r := ru) (by fun_prop) (by fun_prop) hr0
    (fun u t => ?_) fun u => ?_
  · simpa only [e0.1, e0.2, e1.1, e1.2] using this
  · rw [mem_closedBall_iff_norm]
    calc ‖smallCircle (zu u) (ru u) t - a‖
        = ‖(smallCircle (zu u) (ru u) t - zu u) + (zu u - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ρ := (norm_add_le _ _).trans (by
        rw [norm_smallCircle_sub _ (hr0 u).le]; linarith [hbound u])
  · rw [mem_closedBall_iff_norm]
    linarith [hbound u, hr0 u]

/-- **The turning.**  An injective continuous map has, near a point, one turning. -/
theorem exists_hasTurning {F : ℂ → ℂ} {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.closedBall a ρ)) (hinj : InjOn F (Metric.closedBall a ρ)) :
    ∃ d, ∀ z, ‖z - a‖ < ρ → HasTurning F z d := by
  refine ⟨logChange (fun t => F (smallCircle a ρ t) - F a), fun z hz => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hz)] with r hr
  exact logChange_circle_eq_of_ball hF hinj hr.1 hρ (by linarith [hr.2]) (by simp)

/-- The turning is unique. -/
theorem HasTurning.unique {F : ℂ → ℂ} {z d d' : ℂ} (h : HasTurning F z d)
    (h' : HasTurning F z d') : d = d' := by
  obtain ⟨r, hr, hr'⟩ := (h.and h').exists
  exact hr.symm.trans hr'

/-- The turning depends only on the germ. -/
theorem HasTurning.congr {F G : ℂ → ℂ} {z d : ℂ} (h : HasTurning F z d) (e : F =ᶠ[𝓝 z] G) :
    HasTurning G z d := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 e
  filter_upwards [h, Ioo_mem_nhdsGT hδ] with r hr hrδ
  rw [← hr]
  congr 1
  funext t
  rw [hball (y := z) (by simpa using hδ),
    hball (y := smallCircle z r t)
      (by rw [dist_eq_norm, norm_smallCircle_sub _ hrδ.1.le]; exact hrδ.2)]

/-- A real-linear map of the plane with positive determinant is a complex multiplication plus a
shorter conjugate one. -/
theorem exists_eq_mul_add_mul_conj (A : ℂ →L[ℝ] ℂ) (hA : 0 < LinearMap.det A.toLinearMap) :
    ∃ α β : ℂ, ‖β‖ < ‖α‖ ∧ ∀ v, A v = α * v + β * starRingEnd ℂ v := by
  refine ⟨(A 1 - Complex.I * A Complex.I) / 2, (A 1 + Complex.I * A Complex.I) / 2, ?_, fun v => ?_⟩
  · have hdet : LinearMap.det A.toLinearMap =
        (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    rw [hdet] at hA
    rw [norm_div, norm_div, div_lt_div_iff_of_pos_right (by norm_num), ← sq_lt_sq₀ (norm_nonneg _)
      (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  · have hv : A v = (v.re : ℂ) * A 1 + (v.im : ℂ) * A Complex.I := by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
        simp [Complex.real_smul, Complex.re_add_im]]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [hv, show starRingEnd ℂ v = (v.re : ℂ) - (v.im : ℂ) * Complex.I from
      Complex.ext (by simp) (by simp)]
    conv_rhs => rw [← Complex.re_add_im v]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add]
    linear_combination (v.im : ℂ) * A Complex.I * Complex.I_mul_I

/-- Near a point a map with positive derivative moves small vectors to nonzero combinations of
its derivative. -/
theorem exists_linearisation {G : ℂ → ℂ} {b : ℂ} {A : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt G A b)
    (hA : 0 < LinearMap.det A.toLinearMap) :
    ∃ α β : ℂ, ∃ δ : ℝ, α ≠ 0 ∧ 0 < δ ∧ (∀ v, A v = α * v + β * starRingEnd ℂ v) ∧
      (∀ s : I, ∀ v, v ≠ 0 → α * v + (s : ℝ) * β * starRingEnd ℂ v ≠ 0) ∧
      ∀ (s : I) v, v ≠ 0 → ‖v‖ < δ → (1 - (s : ℝ)) • (G (b + v) - G b) + (s : ℝ) • A v ≠ 0 := by
  obtain ⟨α, β, hαβ, hAv⟩ := exists_eq_mul_add_mul_conj A hA
  have hlow : ∀ v, (‖α‖ - ‖β‖) * ‖v‖ ≤ ‖A v‖ := fun v => by
    rw [hAv]
    have h := norm_sub_norm_le (α * v) (-(β * starRingEnd ℂ v))
    rw [norm_neg, sub_neg_eq_add, norm_mul, norm_mul, Complex.norm_conj] at h
    linarith
  have hc : 0 < (‖α‖ - ‖β‖) / 2 := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hG.isLittleO.def hc))
  refine ⟨α, β, δ, fun h => ?_, hδ, hAv, fun s v hv h => ?_, fun s v hv hvδ h => ?_⟩
  · rw [h, norm_zero] at hαβ
    exact absurd hαβ (not_lt.2 (norm_nonneg β))
  · have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg s.2.1] at h1
    have h3 := mul_right_cancel₀ (norm_ne_zero_iff.2 hv) h1
    nlinarith [mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg β), s.2.1]
  · have h1 := hball (y := b + v) (by simpa [dist_eq_norm] using hvδ)
    rw [add_sub_cancel_left] at h1
    have e : A v = -((1 - (s : ℝ)) • (G (b + v) - G b - A v)) := by
      rw [eq_neg_iff_add_eq_zero, ← h]
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have h2 := congrArg norm e
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2] : 0 ≤ 1 - (s : ℝ))] at h2
    have := hlow v
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith [s.2.2] : 0 ≤ 1 - (s : ℝ)),
      norm_pos_iff.2 hv, s.2.1, norm_nonneg (G (b + v) - G b - A v)]

/-- **Positive change of the target.** -/
theorem HasTurning.comp_left {F G : ℂ → ℂ} {z d : ℂ} {ρ : ℝ} (h : HasTurning F z d) (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.closedBall z ρ)) (hinj : InjOn F (Metric.closedBall z ρ))
    {A : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt G A (F z)) (hA : 0 < LinearMap.det A.toLinearMap)
    {U : Set ℂ} (hU : U ∈ 𝓝 (F z)) (hGc : ContinuousOn G U) :
    HasTurning (fun w => G (F w)) z d := by
  obtain ⟨α, β, δ, hα, hδ, hAv, hαv, hseg⟩ := exists_linearisation hG hA
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, hFη⟩ := Metric.continuousWithinAt_iff.1 (hF z (Metric.mem_closedBall_self hρ.le))
    (min δ ε) (lt_min hδ hε)
  filter_upwards [h, Ioo_mem_nhdsGT (lt_min hη hρ)] with r hr hrlt
  obtain ⟨hr0, hr1⟩ := hrlt
  have hK : ∀ t, smallCircle z r t ∈ Metric.closedBall z ρ := fun t => by
    rw [mem_closedBall_iff_norm, norm_smallCircle_sub _ hr0.le]
    exact (hr1.trans_le (min_le_right _ _)).le
  let v : I → ℂ := fun t => F (smallCircle z r t) - F z
  have hv0 : ∀ t, v t ≠ 0 := fun t e => by
    have := congrArg (‖· - z‖) (hinj (hK t) (Metric.mem_closedBall_self hρ.le) (sub_eq_zero.1 e))
    simp only [norm_smallCircle_sub _ hr0.le, sub_self, norm_zero] at this
    exact hr0.ne' this
  have hvs : ∀ t, ‖v t‖ < min δ ε := fun t => by
    rw [← dist_eq_norm]
    refine hFη (hK t) ?_
    rw [dist_eq_norm, norm_smallCircle_sub _ hr0.le]
    exact hr1.trans_le (min_le_left _ _)
  have hvc : Continuous v := (hF.comp_continuous
    (continuous_smallCircle.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      hK).sub continuous_const
  have hGv : Continuous fun p : I × I => G (F z + v p.2) :=
    hGc.comp_continuous (by fun_prop) fun p => hεU (by
      simpa [dist_eq_norm] using (hvs p.2).trans_le (min_le_right _ _))
  have hv1 : v 0 = v 1 := by simp [v, smallCircle_zero_eq_one]
  have hAv' : Continuous A := A.continuous
  have e1 := logChange_eq_of_loops (G := fun p : I × I =>
      (1 - (p.1 : ℝ)) • (G (F z + v p.2) - G (F z)) + (p.1 : ℝ) • A (v p.2))
    (((by fun_prop : Continuous fun p : I × I => 1 - (p.1 : ℝ)).smul (hGv.sub continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hAv'.comp (hvc.comp continuous_snd))))
    (fun p => hseg _ _ (hv0 _) ((hvs _).trans_le (min_le_left _ _)))
    fun u => by simp only [hv1]
  have e2 := logChange_eq_of_loops (G := fun p : I × I =>
      α * v p.2 + ((σ p.1 : I) : ℝ) * β * starRingEnd ℂ (v p.2))
    (by fun_prop) (fun p => hαv _ _ (hv0 _)) fun u => by simp only [hv1]
  simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, Icc.coe_one, sub_self,
    zero_add, unitInterval.symm_zero, unitInterval.symm_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, ← hAv] at e1 e2
  rw [← hr, ← logChange_const_mul hα hvc hv0, ← e2, ← e1]
  simp [v]

/-- **Positive change of the source.** -/
theorem HasTurning.comp_right {L ψ : ℂ → ℂ} {z d : ℂ} {ρ : ℝ} (h : HasTurning L (ψ z) d)
    (hρ : 0 < ρ) (hL : ContinuousOn L (Metric.closedBall (ψ z) ρ))
    (hinj : InjOn L (Metric.closedBall (ψ z) ρ))
    {A : ℂ →L[ℝ] ℂ} (hψ : HasFDerivAt ψ A z) (hA : 0 < LinearMap.det A.toLinearMap)
    {U : Set ℂ} (hU : U ∈ 𝓝 z) (hψc : ContinuousOn ψ U) :
    HasTurning (fun w => L (ψ w)) z d := by
  obtain ⟨α, β, δ, hα, hδ, hAv, hαv, hseg⟩ := exists_linearisation hψ hA
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, hψη⟩ := Metric.continuousAt_iff.1 hψ.continuousAt (ρ / 2) (by linarith)
  obtain ⟨c, hc, hAc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v, ‖A v‖ ≤ c * ‖v‖ :=
    ⟨‖A‖ + 1, by positivity, fun v => (A.le_opNorm v).trans (by gcongr; linarith)⟩
  obtain ⟨k, hk, hαk⟩ : ∃ k : ℝ, 0 < k ∧ ∀ (s : I) v, ‖α * v + (s : ℝ) * β * starRingEnd ℂ v‖ ≤
      k * ‖v‖ := by
    refine ⟨‖α‖ + ‖β‖ + 1, by positivity, fun s v => (norm_add_le _ _).trans ?_⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg s.2.1]
    nlinarith [mul_le_mul_of_nonneg_right s.2.2 (mul_nonneg (norm_nonneg β) (norm_nonneg v)),
      norm_nonneg v]
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      logChange (fun t => L (smallCircle (ψ z) (‖α‖ * r) t) - L (ψ z)) = d := by
    refine Filter.Tendsto.eventually ?_ h
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r hr =>
      mul_pos (norm_pos_iff.2 hα) hr⟩
    exact (continuous_const.mul continuous_id).tendsto' 0 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds
  filter_upwards [hsmall, Ioo_mem_nhdsGT (show (0 : ℝ) <
    min (min δ ε) (min η (ρ / 2 / (c + k + 1))) by positivity)] with r hr hrlt
  obtain ⟨hr0, hr1⟩ := hrlt
  simp only [lt_min_iff, lt_div_iff₀ (show 0 < c + k + 1 by positivity)] at hr1
  let v : I → ℂ := fun t => smallCircle z r t - z
  have hvn : ∀ t, ‖v t‖ = r := fun t => norm_smallCircle_sub z hr0.le t
  have hv0 : ∀ t, v t ≠ 0 := fun t => norm_ne_zero_iff.1 (by rw [hvn]; exact hr0.ne')
  have hvc : Continuous v := (continuous_smallCircle.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub continuous_const
  have hv1 : v 0 = v 1 := by simp [v, smallCircle_zero_eq_one]
  have hψv : ∀ t, ‖ψ (z + v t) - ψ z‖ < ρ / 2 := fun t => by
    rw [← dist_eq_norm]
    exact hψη (by simpa [dist_eq_norm, hvn] using hr1.2.1)
  have hrot : ∀ (u : I) t, ‖Complex.exp ((u : ℝ) * Complex.arg α * Complex.I) * (‖α‖ * v t)‖ =
      ‖α‖ * r := fun u t => by
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, hvn,
      Complex.norm_real, norm_norm]
  -- deform the displacement through vectors that are small and do not vanish
  have hhom : ∀ c' : I × I → ℂ, Continuous c' → (∀ u, c' (u, 0) = c' (u, 1)) →
      (∀ p, c' p ≠ 0) → (∀ p, ‖c' p‖ ≤ ρ) →
      logChange (fun t => L (ψ z + c' (0, t)) - L (ψ z)) =
        logChange (fun t => L (ψ z + c' (1, t)) - L (ψ z)) := fun c' hc' hl hne hle => by
    refine logChange_eq_of_loops (G := fun p => L (ψ z + c' p) - L (ψ z)) ?_ (fun p e => hne p ?_)
      fun u => by simp only [hl]
    · exact (hL.comp_continuous (continuous_const.add hc') fun p => by
        simpa [dist_eq_norm] using hle p).sub continuous_const
    · simpa using hinj (by simpa [dist_eq_norm] using hle p) (Metric.mem_closedBall_self hρ.le)
        (sub_eq_zero.1 e)
  have hψc' : Continuous fun p : I × I => ψ (z + v p.2) :=
    hψc.comp_continuous (by fun_prop) fun p => hεU (by simpa [dist_eq_norm, hvn] using hr1.1.2)
  have hAv' : Continuous A := A.continuous
  have e1 := hhom (fun p => (1 - (p.1 : ℝ)) • (ψ (z + v p.2) - ψ z) + (p.1 : ℝ) • A (v p.2))
    (((by fun_prop : Continuous fun p : I × I => 1 - (p.1 : ℝ)).smul
      (hψc'.sub continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hAv'.comp (hvc.comp continuous_snd))))
    (fun u => by simp only [hv1])
    (fun p => hseg _ _ (hv0 _) (by rw [hvn]; exact hr1.1.1)) fun p => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg p.1.2.1,
        Real.norm_of_nonneg (by linarith [p.1.2.2] : 0 ≤ 1 - (p.1 : ℝ))]
      have := hAc (v p.2)
      rw [hvn] at this
      nlinarith [hψv p.2, p.1.2.1, p.1.2.2, norm_nonneg (A (v p.2)),
        norm_nonneg (ψ (z + v p.2) - ψ z), hr1.2.2]
  have e2 := hhom (fun p => α * v p.2 + ((σ p.1 : I) : ℝ) * β * starRingEnd ℂ (v p.2))
    (by fun_prop) (fun u => by simp only [hv1]) (fun p => hαv _ _ (hv0 _)) fun p => by
      have := hαk (σ p.1) (v p.2)
      rw [hvn] at this
      nlinarith [hr1.2.2]
  have e3 := hhom (fun p => Complex.exp (((σ p.1 : I) : ℝ) * Complex.arg α * Complex.I) *
      (‖α‖ * v p.2)) (by fun_prop) (fun u => by simp only [hv1])
    (fun p => mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (by simpa using hα) (hv0 _))) fun p => by
      rw [hrot]
      have := hαk 0 (v p.2)
      simp [hvn] at this
      nlinarith [hr1.2.2, mul_le_mul_of_nonneg_left hr1.2.2.le (norm_nonneg α)]
  have hpolar : ∀ t, Complex.exp (Complex.arg α * Complex.I) * (‖α‖ * v t) = α * v t := fun t => by
    rw [← mul_assoc, mul_comm (Complex.exp _), Complex.norm_mul_exp_arg_mul_I]
  simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, Icc.coe_one, sub_self,
    zero_add, unitInterval.symm_zero, unitInterval.symm_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, ← hAv, Complex.exp_zero, hpolar] at e1 e2 e3
  rw [← hr]
  refine Eq.trans (Eq.trans ?_ (e1.trans (e2.trans e3))) ?_
  · simp [v]
  · simp [v, smallCircle, mul_assoc]

/-- Mirroring the source reverses the turning. -/
theorem HasTurning.of_comp_conj {F : ℂ → ℂ} {z d : ℂ} {ρ : ℝ}
    (h : HasTurning (fun w => F (starRingEnd ℂ w)) (starRingEnd ℂ z) d) (hρ : 0 < ρ)
    (hF : ContinuousOn F (Metric.closedBall z ρ)) (hinj : InjOn F (Metric.closedBall z ρ)) :
    HasTurning F z (-d) := by
  filter_upwards [h, Ioo_mem_nhdsGT hρ] with r hr hrρ
  have hK : ∀ t, smallCircle z r t ∈ Metric.closedBall z ρ := fun t => by
    rw [mem_closedBall_iff_norm, norm_smallCircle_sub _ hrρ.1.le]
    exact hrρ.2.le
  have hne : ∀ t, F (smallCircle z r t) - F z ≠ 0 := fun t e => by
    have := congrArg (‖· - z‖) (hinj (hK t) (Metric.mem_closedBall_self hρ.le) (sub_eq_zero.1 e))
    simp only [norm_smallCircle_sub _ hrρ.1.le, sub_self, norm_zero] at this
    exact hrρ.1.ne' this
  have hc : Continuous fun t => F (smallCircle z r t) - F z := (hF.comp_continuous
    (continuous_smallCircle.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      hK).sub continuous_const
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hc hne
  have hconj : ∀ t, starRingEnd ℂ (smallCircle (starRingEnd ℂ z) r t) =
      smallCircle z r (σ t) := fun t => by
    simp only [smallCircle, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, map_ofNat, unitInterval.coe_symm_eq, Complex.ofReal_sub,
      Complex.ofReal_one, mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I]
    rw [mul_neg, neg_mul, Complex.exp_neg, one_div]
  simp only [hconj, Complex.conj_conj] at hr
  rw [logChange_eq (ℓ := fun t => ℓ (σ t)) (by fun_prop) fun t => hexp _] at hr
  rw [logChange_eq hℓ hexp, ← hr, unitInterval.symm_one, unitInterval.symm_zero, neg_sub]

end Complex
