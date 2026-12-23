import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.GammaAsymptotic
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Phase

/-!
# The local asymptotics of the interpolated quantum factorial

Near a point of the strip off the axis or in its right half,
`1 / Γ_r (r v + δ) = exp (-r sinPotential v - (δ - 1/2) sinLog v) √(r / 2π²) (1 + o(1))`,
jointly as `r → ∞` and `v` tends to the point.
-/

noncomputable section

open Filter Topology Complex SixJ

namespace QuantumGroup.SixJAsymptotic

/-- Away from the real axis the remainder at `r v` is small, uniformly in `v`. -/
theorem eventually_norm_stirlingRem_mul_le {e B ε : ℝ} (he : 0 < e) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ v : ℂ, e ≤ |v.im| → ‖v‖ ≤ B → ‖stirlingRem (r * v)‖ ≤ ε := by
  classical
  by_contra hc
  simp only [not_eventually, not_forall, not_le] at hc
  obtain ⟨k, v₀, h1, h2, -⟩ := hc.exists
  let P (r : ℕ) (v : ℂ) : Prop := e ≤ |v.im| ∧ ‖v‖ ≤ B ∧ ε < ‖stirlingRem (r * v)‖
  let w : ℕ → ℂ := fun r => if h : ∃ v, P r v then h.choose else v₀
  have hw : ∀ r, e ≤ |(w r).im| ∧ ‖w r‖ ≤ B := fun r => by
    by_cases h : ∃ v, P r v
    · simp only [w, dif_pos h]
      exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp only [w, dif_neg h]
      exact ⟨h1, h2⟩
  obtain ⟨r, ⟨v, g1, g2, g3⟩, hr⟩ := (hc.and_eventually
    ((tendsto_stirlingRem he (Eventually.of_forall hw)).norm.eventually
      (eventually_le_nhds (by simpa using hε)))).exists
  have hex : ∃ v, P r v := ⟨v, g1, g2, g3⟩
  simp only [w, dif_pos hex] at hr
  exact absurd hr (not_le.2 hex.choose_spec.2.2)

/-- The remainder at `r u` tends to zero as `u` tends to a point off the axis or right of it. -/
theorem tendsto_stirlingRem_mul {ι : Type*} {l : Filter ι} {r : ι → ℕ} {u : ι → ℂ} {v₀ : ℂ}
    (hr : Tendsto r l atTop) (hu : Tendsto u l (𝓝 v₀)) (hv : v₀.im ≠ 0 ∨ 0 < v₀.re) :
    Tendsto (fun i => stirlingRem (r i * u i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases hv with h | h
  · have ha : 0 < |v₀.im| / 2 := by have := abs_pos.2 h; linarith
    filter_upwards [hr.eventually (eventually_norm_stirlingRem_mul_le (B := ‖v₀‖ + 1) ha
        (half_pos hε)), (continuous_im.abs.tendsto v₀ |>.comp hu).eventually_const_le
          (show |v₀.im| / 2 < |v₀.im| by linarith),
      hu.norm.eventually_le_const (show ‖v₀‖ < ‖v₀‖ + 1 by linarith)] with i h1 h2 h3
    rw [dist_zero_right]
    linarith [h1 (u i) h2 h3]
  · obtain ⟨C, hC, hJ⟩ := exists_norm_stirlingRem_le
    have ht : Tendsto (fun i => (r i : ℝ) * (u i).re) l atTop :=
      (tendsto_natCast_atTop_atTop.comp hr).atTop_mul_pos h ((continuous_re.tendsto _).comp hu)
    filter_upwards [ht.eventually_ge_atTop (1 / 2), ht.eventually_gt_atTop (C / ε)] with i h1 h2
    have hre : ((r i : ℂ) * u i).re = (r i : ℝ) * (u i).re := by simp
    rw [dist_zero_right]
    refine (hJ _ (hre ▸ h1)).trans_lt ?_
    rw [hre, div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at h2
    linarith

/-- **The local asymptotics.** -/
theorem tendsto_invGamma_mul_exp {ι : Type*} {l : Filter ι} {r : ι → ℕ} {v : ι → ℂ} {v₀ : ℂ}
    (hr : Tendsto r l atTop) (hv : Tendsto v l (𝓝 v₀)) (hv₀ : v₀ ∈ unitStrip)
    (h : v₀.im ≠ 0 ∨ 0 < v₀.re) (δ : ℝ) :
    Tendsto (fun i => invGamma (r i) (r i * v i + δ) * exp (r i * sinPotential (v i)) *
        (√(2 * Real.pi ^ 2 / r i) : ℝ)) l
      (𝓝 (exp (-(((δ : ℂ) - 1 / 2) * sinLog v₀)))) := by
  have hs : v₀ ∈ slitPlane := h.symm.imp id id
  set U := unitStrip ∩ slitPlane
  have hU : IsOpen U := isOpen_unitStrip.inter isOpen_slitPlane
  set u : ι → ℂ := fun i => v i + (δ : ℂ) / r i
  have hinv : Tendsto (fun i => ((r i : ℂ))⁻¹) l (𝓝 0) :=
    (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 (by
      simpa [Function.comp_def] using tendsto_natCast_atTop_atTop (R := ℝ)))).comp hr
  have hu : Tendsto u l (𝓝 v₀) := by
    simpa [u, div_eq_mul_inv] using hv.add (hinv.const_mul (δ : ℂ))
  have hr0 : ∀ᶠ i in l, 0 < r i := hr.eventually_gt_atTop 0
  have hP : Tendsto (fun i => (r i : ℂ) * (sinPotential (u i) - sinPotential (v i))) l
      (𝓝 ((δ : ℂ) * sinLog v₀)) := by
    have hst : HasStrictDerivAt sinPotential (sinLog v₀) v₀ :=
      (hasDerivAt_sinPotential hv₀ hs).deriv ▸ ((DifferentiableOn.analyticAt
        (fun z hz => (hasDerivAt_sinPotential hz.1 hz.2).differentiableAt.differentiableWithinAt)
        (hU.mem_nhds ⟨hv₀, hs⟩)).hasStrictDerivAt)
    have ho := hst.hasStrictFDerivAt.isLittleO.comp_tendsto
      (hu.prodMk_nhds hv)
    have hd : ∀ᶠ i in l, (r i : ℂ) * (u i - v i) = δ := by
      filter_upwards [hr0] with i hi
      have : (r i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
      simp only [u, add_sub_cancel_left]
      field_simp
    have hz : Tendsto (fun i => (r i : ℂ) * (sinPotential (u i) - sinPotential (v i) -
        (u i - v i) * sinLog v₀)) l (𝓝 0) := by
      have h2 := ((Asymptotics.isBigO_refl (fun i => (r i : ℂ)) l).mul_isLittleO ho).trans_isBigO
        (Asymptotics.IsBigO.of_bound |δ| (g := fun _ => (1 : ℂ)) (by
          filter_upwards [hd] with i hi
          simp [hi]))
      simpa [Function.comp_def] using (Asymptotics.isLittleO_one_iff ℂ).1 h2
    refine ((hz.add_const ((δ : ℂ) * sinLog v₀)).congr' ?_).mono_right (by rw [zero_add])
    filter_upwards [hd] with i hi
    linear_combination (-sinLog v₀) * hi
  have hS : Tendsto (fun i => sinLog (u i)) l (𝓝 (sinLog v₀)) :=
    (differentiableAt_sinLog hv₀ hs).continuousAt.tendsto.comp hu
  have hJ := tendsto_stirlingRem_mul hr hu h
  have hR : Tendsto (fun i => remainderSum (r i) ((r i : ℂ) * u i)) l (𝓝 0) := by
    obtain ⟨C, hC, hrem⟩ := exists_norm_remainderSum_le
    obtain ⟨m, hm, hmlt⟩ := exists_between (show |v₀.re| < 1 from hv₀)
    have hm0 : 0 ≤ |v₀.re| := abs_nonneg _
    refine squeeze_zero_norm' (a := fun i => C * (‖v₀‖ + 1) / (1 - m) ^ 2 * ‖((r i : ℂ))⁻¹‖) ?_
      (by simpa using hinv.norm.const_mul (C * (‖v₀‖ + 1) / (1 - m) ^ 2))
    filter_upwards [(continuous_re.abs.tendsto v₀ |>.comp hu).eventually_le_const hm,
      hu.norm.eventually_le_const (show ‖v₀‖ < ‖v₀‖ + 1 by linarith),
      (tendsto_natCast_atTop_atTop.comp hr).eventually_ge_atTop (1 / (1 - m)), hr0] with i h1 h2 h3 h4
    simp only [Function.comp_apply] at h1 h3
    have hrp : (0 : ℝ) < r i := by exact_mod_cast h4
    rw [div_le_iff₀ (by linarith)] at h3
    refine (hrem (r i) _ ((1 - m) * r i) (by linarith) ?_).trans ?_
    · simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, abs_mul, Nat.abs_cast]
      nlinarith
    · rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc C * ((r i : ℝ) * ‖u i‖) / ((1 - m) * r i) ^ 2
          = C * ‖u i‖ / (1 - m) ^ 2 * (r i : ℝ)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
  have hlim : Tendsto (fun i => -((r i : ℂ) * (sinPotential (u i) - sinPotential (v i))) +
      sinLog (u i) / 2 - (stirlingRem ((r i : ℂ) * u i) + remainderSum (r i) ((r i : ℂ) * u i))) l
      (𝓝 (-(((δ : ℂ) - 1 / 2) * sinLog v₀))) := by
    have := (hP.neg.add (hS.div_const 2)).sub (hJ.add hR)
    convert this using 2
    ring
  refine ((continuous_exp.tendsto _).comp hlim).congr' ?_
  filter_upwards [hr0, hu.eventually_mem (hU.mem_nhds ⟨hv₀, hs⟩)] with i hi hui
  have hrp : (0 : ℝ) < r i := by exact_mod_cast hi
  have hrc : (r i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
  set z := (r i : ℂ) * v i + δ
  have hz : z = (r i : ℂ) * u i := by simp only [z, u]; field_simp
  have hzl : z ∈ levelStrip (r i) := by
    show |z.re| < (r i : ℝ)
    rw [hz]
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, abs_mul, Nat.abs_cast]
    exact mul_lt_of_lt_one_right hrp hui.1
  have hzs : z ∈ slitPlane := by
    rw [hz, mem_slitPlane_iff]
    refine (mem_slitPlane_iff.1 hui.2).imp (fun h => ?_) fun h => ?_
    · simp; positivity
    · simp [hi.ne', h]
  have hzr : z / (r i : ℂ) = u i := by rw [hz]; field_simp
  have hsq : √(2 * Real.pi ^ 2 / r i) = Real.exp (Real.log (2 * Real.pi ^ 2 / r i) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_one_div]
  rw [Function.comp_apply, invGamma_eq_exp hzl hzs, gammaLog, hzr, hsq, ofReal_exp, ← exp_add,
    ← exp_add, hz]
  congr 1
  ring

end QuantumGroup.SixJAsymptotic
