/-
The energy estimate behind the layer of a wall.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Walls
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The energy behind the layer of a wall

Behind its layer the coefficient `m` of a wall is positive, and the equation bounds the integral of
`m |w|²`. The estimate may be cut off where the equation is to be seen near a part of the wall only.

## Main result

* `SeibergWitten.DiscSurface.IsWalled.integral_mass_le`
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

section TestFunction

variable {U : Set ℂ} {w : ℂ → ℂ}

/-- A continuous function on `U` that vanishes where a test function does is integrable. -/
theorem IsPlaneTest.integrable (hw : IsPlaneTest U w) (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ContinuousOn f U) (h0 : ∀ z ∉ tsupport w, f z = 0) : Integrable f := by
  have h1 : tsupport f ⊆ tsupport w :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) (isClosed_tsupport w)
  exact (hf.continuous_of_tsupport_subset hU (h1.trans hw.tsupport_subset)
    ).integrable_of_hasCompactSupport (hw.hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport _) h1)

/-- Integration by parts for the square of a test function. -/
theorem IsPlaneTest.integral_fderiv_sq (hw : IsPlaneTest U w) (hU : IsOpen U) {Q : ℂ → ℂ}
    (hQ : ContDiffOn ℝ 1 Q U) (v : ℂ) :
    ∫ z, (fderiv ℝ Q z v * w z ^ 2 + 2 * (Q z * w z * fderiv ℝ w z v)).re = 0 := by
  have h1 : ContDiff ℝ 1 fun z => Q z * w z ^ 2 := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport w
    · exact (hQ.contDiffAt (hU.mem_nhds (hw.tsupport_subset hz))).mul
        ((hw.contDiff.of_le (by simp)).pow 2).contDiffAt
    · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
      simp [hx]
  have h2 := integral_inner_fderiv h1 (contDiff_const (c := 1))
    (hw.hasCompactSupport.mono fun z hz h => hz (by simp [h])) v
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, inner_zero_right, integral_zero] at h2
  rw [eq_comm, neg_eq_zero] at h2
  rw [← h2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport w
  · have h3 := (hQ.contDiffAt (hU.mem_nhds (hw.tsupport_subset hz))).differentiableAt (by simp)
    have h4 := hw.contDiff.differentiable (by simp) z
    beta_reduce
    rw [fderiv_fun_mul h3 (h4.fun_pow 2), fderiv_fun_pow 2 h4]
    simp [Complex.inner, sq]
    ring
  · have h3 : (fun z => Q z * w z ^ 2) =ᶠ[𝓝 z] 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun x hx => by simp [hx]
    simp [h3.fderiv_eq, image_eq_zero_of_notMem_tsupport hz]

end TestFunction

/-- The energy of a wall at a point: `a` is the value of a function, `b₁` and `b₂` are its
derivatives, `f` is the right side of the equation. -/
theorem le_re_of_wall {K m : ℝ} {p N a b₁ b₂ f s : ℂ} (hp : ‖p‖ = 1)
    (hs : ‖s + m * I * p * conj a‖ ≤ K * ‖a‖) (hf : f = N * b₂ + I * b₁ + s) :
    m * ‖a‖ ^ 2 - ‖a‖ * ‖f‖ - K * ‖a‖ ^ 2 ≤
      (conj p * a * b₁).re - (I * N * conj p * a * b₂).re := by
  have hpp : conj p * p = 1 := by rw [conj_mul', hp]; simp
  have haa : a * conj a = (‖a‖ ^ 2 : ℝ) := by rw [mul_conj']; push_cast; rfl
  have h1 : conj p * a * b₁ - I * N * conj p * a * b₂ =
      (m * ‖a‖ ^ 2 : ℝ) - I * conj p * a * f + I * conj p * a * (s + m * I * p * conj a) := by
    rw [hf, ofReal_mul, ← haa]
    linear_combination (conj p * a * b₁ - m * conj p * p * a * conj a) * I_sq +
      m * a * conj a * hpp
  have h2 : ‖I * conj p * a * f‖ = ‖a‖ * ‖f‖ := by simp [hp]
  have h3 : ‖I * conj p * a * (s + m * I * p * conj a)‖ ≤ K * ‖a‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, RCLike.norm_conj, hp]
    nlinarith [norm_nonneg a]
  have h4 := (abs_le.1 (abs_re_le_norm (I * conj p * a * f))).2
  have h5 := (abs_le.1 (abs_re_le_norm (I * conj p * a * (s + m * I * p * conj a)))).1
  rw [← sub_re, h1, add_re, sub_re, ofReal_re]
  linarith

variable {K κ ℓ r : ℝ} {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ} {S : ℂ → ℂ →L[ℝ] ℂ}

/-- **The energy behind the layer** of a wall, cut off by a function `ψ`. -/
theorem IsWalled.integral_mass_le (h : IsWalled K κ ℓ r p q U B m c S) (hU : IsOpen U)
    (hr : 0 < r) (hKr : 24 * K * r ≤ 1) {x₀ τ : ℝ} (hx₀ : x₀ ≤ 0)
    (hB : Disjoint B (Iio x₀)) (hτ : |τ| = 1) {N w : ℂ → ℂ} {ψ : ℂ → ℝ} (hN : ContDiffOn ℝ ∞ N U)
    (hNτ : ∀ z ∈ U, ‖N z - τ‖ ≤ 1 / 8) (hNK : ∀ z ∈ U, ‖fderiv ℝ N z I‖ ≤ K)
    (hw : IsPlaneTest U w) (hψ : ContDiffOn ℝ 1 ψ U) (hψ1 : ∀ z ∈ U, ψ z ∈ Icc 0 1)
    (hψ0 : ∀ z ∈ U, x₀ ≤ z.re → ψ z = 0) (hψd : ∀ z ∈ U, |fderiv ℝ ψ z I| ≤ |fderiv ℝ ψ z 1|) :
    ∫ z, ψ z * m z * ‖w z‖ ^ 2 ≤ 2 * (r * (∫ z in {z : ℂ | z.re < x₀},
      ‖N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)‖ ^ 2) +
        ∫ z, |fderiv ℝ ψ z 1| * ‖w z‖ ^ 2) := by
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd0 {z : ℂ} (hz : z ∉ tsupport w) (v : ℂ) : fderiv ℝ w z v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hz, zero_apply]
  have hw0 {z : ℂ} (hz : z ∉ tsupport w) : w z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hwc := hw.contDiff.continuous.continuousOn (s := U)
  let D (z : ℂ) : ℂ := N z * fderiv ℝ w z I + I * fderiv ℝ w z 1 + S z (w z)
  have hD : ContinuousOn D U := ((hN.continuousOn.mul (hd I).continuousOn).add
    (continuous_const.mul (hd 1)).continuousOn).add (h.continuousOn.clm_apply hwc)
  have hDi : Integrable fun z => ‖D z‖ ^ 2 :=
    hw.integrable hU (hD.norm.pow 2) fun z hz => by simp [D, hd0 hz, hw0 hz]
  have hH : MeasurableSet {z : ℂ | z.re < x₀} :=
    (isOpen_lt continuous_re continuous_const).measurableSet
  have hψ' (v : ℂ) : ContinuousOn (fun z => fderiv ℝ ψ z v) U :=
    (hψ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hψc : ContDiffOn ℝ 1 (fun z => (ψ z : ℂ)) U := ofRealCLM.contDiff.comp_contDiffOn hψ
  have hQ₁ : ContDiffOn ℝ 1 (fun z => ψ z * conj p) U := hψc.mul contDiffOn_const
  have hQ₂ : ContDiffOn ℝ 1 (fun z => ψ z * (I * N z * conj p)) U :=
    hψc.mul ((contDiffOn_const.mul (hN.of_le (by simp))).mul contDiffOn_const)
  have hT₁ := hw.integral_fderiv_sq hU hQ₁ 1
  have hT₂ := hw.integral_fderiv_sq hU hQ₂ I
  set T₁ : ℂ → ℝ := fun z => (fderiv ℝ (fun z => (ψ z : ℂ) * conj p) z 1 * w z ^ 2 +
    2 * (ψ z * conj p * w z * fderiv ℝ w z 1)).re
  set T₂ : ℂ → ℝ := fun z => (fderiv ℝ (fun z => (ψ z : ℂ) * (I * N z * conj p)) z I * w z ^ 2 +
    2 * (ψ z * (I * N z * conj p) * w z * fderiv ℝ w z I)).re
  have hpt (z : ℂ) : 11 / 16 * (ψ z * m z * ‖w z‖ ^ 2) ≤ 1 / 2 * (T₁ z - T₂ z) +
      (r * {z : ℂ | z.re < x₀}.indicator (fun z => ‖D z‖ ^ 2) z +
        17 / 16 * (|fderiv ℝ ψ z 1| * ‖w z‖ ^ 2)) := by
    have h0 : 0 ≤ {z : ℂ | z.re < x₀}.indicator (fun z => ‖D z‖ ^ 2) z :=
      indicator_nonneg (fun _ _ => sq_nonneg _) z
    by_cases hz : z ∈ tsupport w
    swap
    · simp only [T₁, T₂, hw0 hz, hd0 hz]
      simpa using mul_nonneg hr.le h0
    have hzU := hw.tsupport_subset hz
    have h1 := ((hψ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    have h1c : HasFDerivAt (fun z => (ψ z : ℂ)) (ofRealCLM ∘L fderiv ℝ ψ z) z :=
      ofRealCLM.hasFDerivAt.comp z h1
    have h2 := ((hN.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    have hF₁ : fderiv ℝ (fun z => (ψ z : ℂ) * conj p) z 1 = fderiv ℝ ψ z 1 * conj p := by
      rw [(h1c.mul_const (conj p)).fderiv]
      simp [mul_comm]
    have hF₂ : fderiv ℝ (fun z => (ψ z : ℂ) * (I * N z * conj p)) z I =
        fderiv ℝ ψ z I * (I * N z * conj p) + ψ z * (I * fderiv ℝ N z I * conj p) := by
      rw [(h1c.fun_mul ((h2.const_mul I).mul_const (conj p))).fderiv]
      simp
      ring
    simp only [T₁, T₂, hF₁, hF₂]
    rcases lt_or_ge z.re x₀ with hx | hx
    swap
    · have h3 : fderiv ℝ ψ z = 0 := by
        refine IsLocalMin.fderiv_eq_zero ?_
        filter_upwards [hU.mem_nhds hzU] with y hy
        rw [hψ0 z hzU hx]
        exact (hψ1 y hy).1
      simp [h3, hψ0 z hzU hx]
      positivity
    have hzB : z.re ∉ B := fun hz' => hB.le_bot ⟨hz', hx⟩
    obtain ⟨hm, hc, -⟩ := h.mass z hzU hzB fun hz' => (hx.trans_le hx₀).not_ge hz'.1
    have hs : ‖S z (w z) + m z * I * p * conj (w z)‖ ≤ K * ‖w z‖ := by
      simpa [hc] using h.left z hzU (hx.trans_le hx₀) (w z)
    have h3 := le_re_of_wall (f := D z) h.norm_left hs rfl
    have h4 : 1 / 2 * ((fderiv ℝ ψ z 1 * conj p * w z ^ 2 +
        2 * (ψ z * conj p * w z * fderiv ℝ w z 1)).re - ((fderiv ℝ ψ z I * (I * N z * conj p) +
          ψ z * (I * fderiv ℝ N z I * conj p)) * w z ^ 2 +
            2 * (ψ z * (I * N z * conj p) * w z * fderiv ℝ w z I)).re) =
        ψ z * ((conj p * w z * fderiv ℝ w z 1).re - (I * N z * conj p * w z * fderiv ℝ w z I).re) +
          1 / 2 * (fderiv ℝ ψ z 1 * (conj p * w z ^ 2).re) -
          1 / 2 * (fderiv ℝ ψ z I * (I * N z * conj p * w z ^ 2).re) -
          1 / 2 * (ψ z * (I * fderiv ℝ N z I * conj p * w z ^ 2).re) := by
      simp only [← re_ofReal_mul, ← sub_re, ← add_re]
      congr 1
      push_cast
      ring
    have h5 : |(conj p * w z ^ 2).re| ≤ ‖w z‖ ^ 2 :=
      (abs_re_le_norm _).trans_eq (by simp [h.norm_left])
    have h6 : |(I * N z * conj p * w z ^ 2).re| ≤ 9 / 8 * ‖w z‖ ^ 2 := by
      have h7 := norm_le_norm_add_norm_sub' (N z) τ
      rw [norm_real, Real.norm_eq_abs, hτ] at h7
      refine (abs_re_le_norm _).trans ?_
      simp only [norm_mul, norm_pow, norm_I, RCLike.norm_conj, h.norm_left, one_mul, mul_one]
      gcongr
      exact h7.trans (le_sub_iff_add_le'.1 ((hNτ z hzU).trans (by norm_num)))
    have h7 : |(I * fderiv ℝ N z I * conj p * w z ^ 2).re| ≤ K * ‖w z‖ ^ 2 := by
      refine (abs_re_le_norm _).trans ?_
      simp only [norm_mul, norm_pow, norm_I, RCLike.norm_conj, h.norm_left, one_mul, mul_one]
      gcongr
      exact hNK z hzU
    rw [h4, indicator_of_mem (show z ∈ {z : ℂ | z.re < x₀} from hx)]
    obtain ⟨h8, h9⟩ := hψ1 z hzU
    have h10 : ‖w z‖ * ‖D z‖ ≤ 1 / 4 * (m z * ‖w z‖ ^ 2) + r * ‖D z‖ ^ 2 := by
      have h11 : 0 ≤ r⁻¹ * (1 / 2 * ‖w z‖ - r * ‖D z‖) ^ 2 := by positivity
      have h12 : r⁻¹ * (1 / 2 * ‖w z‖ - r * ‖D z‖) ^ 2 =
          1 / 4 * (r⁻¹ * ‖w z‖ ^ 2) + r * ‖D z‖ ^ 2 - ‖w z‖ * ‖D z‖ := by
        field_simp
        ring
      have h13 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖w z‖)
      linarith
    have h11 : K * ‖w z‖ ^ 2 ≤ 1 / 24 * (m z * ‖w z‖ ^ 2) := by
      have h12 : K ≤ 1 / 24 * m z := by
        have h13 : K * r * r⁻¹ ≤ 1 / 24 * m z := by
          gcongr
          linarith
        rwa [mul_inv_cancel_right₀ hr.ne'] at h13
      nlinarith [sq_nonneg ‖w z‖]
    have h12 : ψ z * (11 / 16 * (m z * ‖w z‖ ^ 2) - r * ‖D z‖ ^ 2) ≤
        ψ z * ((conj p * w z * fderiv ℝ w z 1).re - (I * N z * conj p * w z * fderiv ℝ w z I).re -
          1 / 2 * (I * fderiv ℝ N z I * conj p * w z ^ 2).re) := by
      refine mul_le_mul_of_nonneg_left ?_ h8
      have := (abs_le.1 h7).2
      linarith
    have h13 : |fderiv ℝ ψ z 1 * (conj p * w z ^ 2).re| ≤ |fderiv ℝ ψ z 1| * ‖w z‖ ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    have h14 : |fderiv ℝ ψ z I * (I * N z * conj p * w z ^ 2).re| ≤
        |fderiv ℝ ψ z 1| * (9 / 8 * ‖w z‖ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (hψd z hzU) h6 (abs_nonneg _) (abs_nonneg _)
    have h15 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ r * ‖D z‖ ^ 2 by positivity)
    have h16 := (abs_le.1 h13).1
    have h17 := (abs_le.1 h14).2
    linarith
  have hT {Q : ℂ → ℂ} (hQ : ContDiffOn ℝ 1 Q U) (v : ℂ) : Integrable fun z =>
      (fderiv ℝ Q z v * w z ^ 2 + 2 * (Q z * w z * fderiv ℝ w z v)).re := by
    refine hw.integrable hU (continuous_re.comp_continuousOn ?_) fun z hz => by
      simp [hw0 hz]
    exact ((((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).mul
      (hwc.pow 2)).add (continuousOn_const.mul ((hQ.continuousOn.mul hwc).mul (hd v).continuousOn))
  have hi₁ : Integrable fun z => ψ z * m z * ‖w z‖ ^ 2 :=
    hw.integrable hU ((hψ.continuousOn.mul h.contDiffOn_mass.continuousOn).mul (hwc.norm.pow 2))
      fun z hz => by simp [hw0 hz]
  have hi₂ : Integrable fun z => |fderiv ℝ ψ z 1| * ‖w z‖ ^ 2 :=
    hw.integrable hU ((hψ' 1).abs.mul (hwc.norm.pow 2)) fun z hz => by simp [hw0 hz]
  have hi₃ : Integrable fun z => 1 / 2 * (T₁ z - T₂ z) :=
    ((hT hQ₁ 1).sub (hT hQ₂ I)).const_mul (1 / 2)
  have hi₄ := (hDi.indicator hH).const_mul r
  have h1 := integral_mono (hi₁.const_mul (11 / 16)) (hi₃.add (hi₄.add (hi₂.const_mul (17 / 16))))
    hpt
  rw [integral_const_mul, integral_add' hi₃ (hi₄.add (hi₂.const_mul _)), integral_const_mul,
    integral_sub (hT hQ₁ 1) (hT hQ₂ I), hT₁, hT₂, integral_add' hi₄ (hi₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hH] at h1
  have h2 : 0 ≤ r * ∫ z in {z : ℂ | z.re < x₀}, ‖D z‖ ^ 2 :=
    mul_nonneg hr.le (integral_nonneg fun _ => sq_nonneg _)
  have h3 : 0 ≤ ∫ z, |fderiv ℝ ψ z 1| * ‖w z‖ ^ 2 := integral_nonneg fun _ => by positivity
  linarith

end SeibergWitten.DiscSurface
