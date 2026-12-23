/-
One-forms on a surface, cut off near a point.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Action
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# One-forms on a surface, cut off near a point

Let `μ` be a one-form on a Riemann surface that is smooth with positive differential away from the
point `z`. It is multiplied by a function of the distance from `z` that vanishes near `z`. The
differential of the product is positive but for one term, whose integral is at least
`-2 * π * k` if the integral of `μ` over small circles about `z` is at least `-2 * π * k`.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsNormSq z q m`: the function `q` on the surface is the square of the
  distance from `z` in the chart at `z` where it is smaller than `m`.
* `SeibergWitten.HeegaardPlug.cutForm q r μ`: the form, cut off.

## Main results

* `SeibergWitten.HeegaardPlug.le_chartArea_cutForm`: the integral near the point `z`.
-/

open FloerAnalysis hiding chartArea
open Complex Filter Manifold MeasureTheory FurtherProofs.TautFoliation Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The integral of the derivative of a function of the square of the distance. -/
theorem integral_deriv_norm_sq {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hm : Monotone h)
    (h0 : h 0 = 0) (h1 : Tendsto h atTop (𝓝 1)) (z : ℂ) : ∫ w : ℂ, deriv h (‖w - z‖ ^ 2) = π := by
  have h2 : ∫ y in Ioi (0 : ℝ), y * deriv h (y ^ 2) = 1 / 2 - h (0 ^ 2) / 2 := by
    have h3 (y : ℝ) : HasDerivAt (fun y => h (y ^ 2) / 2) (y * deriv h (y ^ 2)) y := by
      have h4 := ((hh (y ^ 2)).hasDerivAt.comp y (hasDerivAt_pow 2 y)).div_const 2
      refine h4.congr_deriv ?_
      push_cast
      ring
    refine integral_Ioi_of_hasDerivAt_of_nonneg (h3 0).continuousAt.continuousWithinAt
      (fun y _ => h3 y) (fun y hy => mul_nonneg (le_of_lt hy) hm.deriv_nonneg)
      ((h1.comp (tendsto_pow_atTop two_ne_zero)).div_const 2)
  rw [integral_sub_right_eq_self (fun w : ℂ => deriv h (‖w‖ ^ 2)) z,
    integral_fun_norm_addHaar volume fun y => deriv h (y ^ 2)]
  simp [h0, measureReal_def] at h2 ⊢
  rw [h2]
  ring

/-- The differential of a one-form on the plane, cut off with a function of the distance. -/
theorem extDeriv_smul_norm_sq {h : ℝ → ℝ} (hh : Differentiable ℝ h) {μ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    {w : ℂ} (hμ : DifferentiableAt ℝ μ w) (z : ℂ) :
    _root_.extDeriv (fun w => h (‖w - z‖ ^ 2) • μ w) w ![1, I] =
      h (‖w - z‖ ^ 2) * _root_.extDeriv μ w ![1, I] +
        2 * deriv h (‖w - z‖ ^ 2) * μ w ![I * (w - z)] := by
  have h1 : HasFDerivAt (fun w : ℂ => h (‖w - z‖ ^ 2)) _ w :=
    (hh (‖w - z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt w ((hasFDerivAt_id w).sub_const z).norm_sq
  have h2 (v : Fin 1 → ℂ) : DifferentiableAt ℝ (fun w => μ w v) w :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ v).differentiableAt.comp w hμ
  have h3 : μ w ![I * (w - z)] = (w - z).re * μ w ![I] - (w - z).im * μ w ![1] := by
    have h4 : I * (w - z) = (w - z).re • I + (-(w - z).im) • (1 : ℂ) := by
      apply Complex.ext <;> simp
    rw [h4, ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
      ContinuousAlternatingMap.vecCons_smul]
    simp only [smul_eq_mul]
    ring
  have h4 : (0 : Fin 2).removeNth ![(1 : ℂ), I] = ![I] := by ext i; fin_cases i; rfl
  have h5 : (1 : Fin 2).removeNth ![(1 : ℂ), I] = ![1] := by ext i; fin_cases i; rfl
  rw [_root_.extDeriv_apply (h1.differentiableAt.fun_smul hμ), _root_.extDeriv_apply hμ, h3,
    Fin.sum_univ_two, Fin.sum_univ_two, h4, h5]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [(h1.fun_mul (h2 _).hasFDerivAt).fderiv, (h1.fun_mul (h2 _).hasFDerivAt).fderiv]
  simp [Complex.inner]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The integral of a two-form with support in one chart, by a partition of unity. -/
theorem sum_chartArea_eq {N : Set S} (hN : IsClosed N) (hnull : IsChartNull N) {f : S → ℤ}
    (hf : ∀ z ∉ N, ∀ᶠ w in 𝓝 z, f w = f z) {C : ℝ} (hC : ∀ x ∉ N, |(f x : ℝ)| ≤ C)
    {ι : Type*} [Fintype ι] {c : ι → S} {ρ : ι → S → ℝ} (hρ : ∀ i, Continuous (ρ i))
    (hsum : ∀ x, ∑ i, ρ i x = 1) (hsub : ∀ i, tsupport (ρ i) ⊆ (chartAt ℂ (c i)).source)
    {κ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ} (hκ : IsSmoothForm 𝓘(ℝ, ℂ) κ)
    {K : Set S} (hK : IsCompact K) {z : S} (hKz : K ⊆ (chartAt ℂ z).source)
    (h0 : ∀ x ∉ K, κ x = 0) :
    ∑ i, chartArea (c i) (fun x => ρ i x * f x) κ = chartArea z (fun x => f x) κ := by
  have h1 (i : ι) : chartArea (c i) (fun x => ρ i x * f x) κ =
      chartArea z (fun x => ρ i x * f x) κ :=
    (chartArea_congr_chart (fun x hx => h0 x fun h => hx (hKz h)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsub i h), zero_mul]).symm
  simp only [h1]
  unfold chartArea
  rw [← integral_finsetSum _ fun i _ => integrableOn_chart hN hnull hf hC (hρ i) hκ hK hKz
    fun x hx => Or.inr (h0 x hx)]
  refine setIntegral_congr_fun (chartAt ℂ z).open_target.measurableSet fun w _ => ?_
  simp only [← Finset.sum_mul, hsum, one_mul]

/-- The integrals in a chart are additive. -/
theorem chartArea_add {N : Set S} (hN : IsClosed N) (hnull : IsChartNull N) {f : S → ℤ}
    (hf : ∀ z ∉ N, ∀ᶠ w in 𝓝 z, f w = f z) {C : ℝ} (hC : ∀ x ∉ N, |(f x : ℝ)| ≤ C) {c : S}
    {ρ : S → ℝ} (hρ : Continuous ρ) (hρc : IsCompact (tsupport ρ))
    (hsub : tsupport ρ ⊆ (chartAt ℂ c).source)
    {κ κ' : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ} (hκ : IsSmoothForm 𝓘(ℝ, ℂ) κ)
    (hκ' : IsSmoothForm 𝓘(ℝ, ℂ) κ') :
    chartArea c (fun x => ρ x * f x) (κ + κ') =
      chartArea c (fun x => ρ x * f x) κ + chartArea c (fun x => ρ x * f x) κ' := by
  unfold chartArea
  rw [← integral_add (integrableOn_chart hN hnull hf hC hρ hκ hρc hsub fun x hx =>
    Or.inl (image_eq_zero_of_notMem_tsupport hx)) (integrableOn_chart hN hnull hf hC hρ hκ' hρc hsub
      fun x hx => Or.inl (image_eq_zero_of_notMem_tsupport hx))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [formInChart_add]
  exact mul_add _ _ _

/-- The square of the distance from the point `z`, in the chart at this point, as a function on the
surface. It is smaller than `m` only near `z`. -/
structure IsNormSq (z : S) (q : S → ℝ) (m : ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ q
  pos : 0 < m
  mem_source (x : S) (hx : q x < m) : x ∈ (chartAt ℂ z).source
  apply_eq (x : S) (hx : q x < m) : q x = ‖chartAt ℂ z x - chartAt ℂ z z‖ ^ 2
  map_zero : q z = 0

/-- The square of the distance exists. -/
theorem exists_isNormSq (z : S) {U : Set S} (hU : U ∈ 𝓝 z) :
    ∃ (q : S → ℝ) (m : ℝ), IsNormSq z q m ∧ ∀ x, q x < m → x ∈ U := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) z).mem_iff.1 hU
  set φ := chartAt ℂ z
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun x => χ x * ‖φ x - φ z‖ ^ 2 + (1 - χ x) := by
    refine (χ.contMDiff_smul (g := fun x => ‖φ x - φ z‖ ^ 2) ?_).add
      (contMDiff_const.sub χ.contMDiff)
    have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source := contMDiffOn_extChartAt
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn h2
  have h2 (x : S) (hx : χ x * ‖φ x - φ z‖ ^ 2 + (1 - χ x) < min (χ.rIn ^ 2) 1) :
      x ∈ φ.source ∧ χ x = 1 := by
    by_cases hxs : x ∈ φ.source
    · refine ⟨hxs, χ.one_of_dist_le hxs ?_⟩
      by_contra h3
      have h4 : χ.rIn ^ 2 ≤ ‖φ x - φ z‖ ^ 2 :=
        pow_le_pow_left₀ χ.rIn_pos.le (by simpa [dist_eq_norm] using (not_le.1 h3).le) 2
      obtain ⟨h5, h6⟩ := χ.mem_Icc (x := x)
      obtain ⟨h7, h8⟩ := lt_min_iff.1 hx
      have h9 := mul_le_mul_of_nonneg_left h4 h5
      obtain h | h := le_total (χ.rIn ^ 2) 1 <;> nlinarith
    · rw [show χ x = 0 from indicator_of_notMem hxs _] at hx
      exact absurd (lt_min_iff.1 hx).2 (by norm_num)
  refine ⟨_, _, ⟨h1, lt_min (pow_pos χ.rIn_pos 2) one_pos, fun x hx => (h2 x hx).1,
    fun x hx => ?_, ?_⟩, fun x hx => hχ (subset_tsupport _ ?_)⟩
  · rw [(h2 x hx).2]
    ring
  · rw [χ.eq_one]
    simp
  · rw [Function.mem_support, (h2 x hx).2]
    exact one_ne_zero

/-- The function of the square of the distance with which forms are cut off. -/
def cutProfile (r s : ℝ) : ℝ := Real.smoothTransition (s / r ^ 2 - 1)

theorem contDiff_cutProfile (r : ℝ) : ContDiff ℝ ∞ (cutProfile r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

theorem monotone_cutProfile (r : ℝ) : Monotone (cutProfile r) := fun _ _ h =>
  Real.smoothTransition.monotone (by gcongr)

theorem cutProfile_eq_one {r s : ℝ} (hr : 0 < r) (hs : 2 * r ^ 2 ≤ s) : cutProfile r s = 1 := by
  have h1 : 2 ≤ s / r ^ 2 := (le_div_iff₀ (by positivity)).2 hs
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cutProfile_eq_zero {r s : ℝ} (hr : 0 < r) (hs : s ≤ r ^ 2) : cutProfile r s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one (by positivity)).2 hs))

/-- The one-form `μ`, cut off near the zero of `q`. -/
def cutForm (q : S → ℝ) (r : ℝ) (μ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x => cutProfile r (q x) • μ x

variable {q : S → ℝ} {r : ℝ} {μ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [RiemannSurface S] in
/-- Far from the zero the form is not changed. -/
theorem cutForm_eq (hr : 0 < r) {x : S} (hx : 2 * r ^ 2 ≤ q x) : cutForm q r μ x = μ x :=
  (congrArg (· • μ x) (cutProfile_eq_one hr hx)).trans (one_smul ℝ _)

theorem extDeriv_cutForm_eq (hr : 0 < r) (hq : Continuous q) {x : S} (hx : 2 * r ^ 2 < q x) :
    extDeriv 𝓘(ℝ, ℂ) (cutForm q r μ) x = extDeriv 𝓘(ℝ, ℂ) μ x :=
  extDeriv_congr_of_eventuallyEq ((hq.continuousAt.eventually_const_lt hx).mono fun _ hy =>
    cutForm_eq hr hy.le)

variable {z : S} {m : ℝ} (hq : IsNormSq z q m) (hr : 0 < r)
  (hμ : ∀ x ≠ z, ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, ℂ) x μ) (range 𝓘(ℝ, ℂ))
    (extChartAt 𝓘(ℝ, ℂ) x x))

include hq hr hμ in
/-- The form is smooth after the cut. -/
theorem isSmoothForm_cutForm : IsSmoothForm 𝓘(ℝ, ℂ) (cutForm q r μ) := by
  refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain rfl | hx := eq_or_ne x z
  · have h1 : ∀ᶠ y in 𝓝 ((extChartAt 𝓘(ℝ, ℂ) x).symm (extChartAt 𝓘(ℝ, ℂ) x x)),
        cutForm q r μ y = (0 : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) y := by
      rw [extChartAt_to_inv]
      have h2 : ∀ᶠ y in 𝓝 x, q y < r ^ 2 :=
        hq.contMDiff.continuous.continuousAt.eventually_lt_const (by rw [hq.map_zero]; positivity)
      filter_upwards [h2] with y hy
      exact (congrArg (· • μ y) (cutProfile_eq_zero hr hy.le)).trans (zero_smul ℝ _)
    have h2 := formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) h1
    exact (contDiffWithinAt_const (c := (0 : ℂ [⋀^Fin 1]→L[ℝ] ℝ))).congr_of_eventuallyEq h2
      (h2.self_of_nhdsWithin (mem_range_self _))
  · have h1 : ContDiffWithinAt ℝ ∞ (q ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) (range 𝓘(ℝ, ℂ))
        (extChartAt 𝓘(ℝ, ℂ) x x) := (contMDiffAt_iff.1 (hq.contMDiff x)).2
    exact ((contDiff_cutProfile r).comp_contDiffWithinAt h1).smul (hμ x hx)

include hq hr hμ in
/-- The differential after the cut, in the chart. -/
theorem formInChartB_extDeriv_cutForm {w : ℂ} (hw : w ∈ (chartAt ℂ z).target)
    (hw0 : w ≠ chartAt ℂ z z) (hx : q ((chartAt ℂ z).symm w) < m) :
    formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) (cutForm q r μ)) w ![1, I] =
      cutProfile r (‖w - chartAt ℂ z z‖ ^ 2) *
        formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) μ) w ![1, I] +
      2 * deriv (cutProfile r) (‖w - chartAt ℂ z z‖ ^ 2) *
        formInChartB 𝓘(ℝ, ℂ) z μ w ![I * (w - chartAt ℂ z z)] := by
  set φ := chartAt ℂ z
  have hwe : w ∈ (extChartAt 𝓘(ℝ, ℂ) z).target := by simpa only [mfld_simps] using hw
  have hxz : φ.symm w ≠ z := fun h => hw0 (by rw [← φ.right_inv hw, h])
  have h1 : ContDiffAt ℝ ∞ (formInChartB 𝓘(ℝ, ℂ) z μ) w := by
    have h1 := contDiffWithinAt_formInChart (η := μ) z hwe (hμ _ hxz)
    simpa only [mfld_simps, contDiffWithinAt_univ] using h1
  have h2 : formInChartB 𝓘(ℝ, ℂ) z (cutForm q r μ) =ᶠ[𝓝 w]
      fun w => cutProfile r (‖w - φ z‖ ^ 2) • formInChartB 𝓘(ℝ, ℂ) z μ w := by
    have h3 : ContinuousAt (fun w => q (φ.symm w)) w :=
      hq.contMDiff.continuous.continuousAt.comp (φ.continuousAt_symm hw)
    filter_upwards [h3.eventually_lt_const hx, φ.open_target.mem_nhds hw] with y hy hyt
    have h4 : q (φ.symm y) = ‖y - φ z‖ ^ 2 := by
      rw [hq.apply_eq _ hy, φ.right_inv hyt]
    change cutProfile r (q (φ.symm y)) • formInChartB 𝓘(ℝ, ℂ) z μ y = _
    rw [h4]
  have h3 : formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) (cutForm q r μ)) w =
      _root_.extDeriv (formInChartB 𝓘(ℝ, ℂ) z (cutForm q r μ)) w := by
    rw [formInChart_extDeriv (isSmoothForm_cutForm hq hr hμ) z hwe]
    simp only [mfld_simps, extDerivWithin_univ]
  have h4 : formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) μ) w =
      _root_.extDeriv (formInChartB 𝓘(ℝ, ℂ) z μ) w := by
    rw [formInChart_extDeriv_of_differentiableWithinAt z hwe
      ((hμ _ hxz).differentiableWithinAt (by simp))]
    simp only [mfld_simps, extDerivWithin_univ]
  rw [h3, h2.extDeriv_eq, h4, extDeriv_smul_norm_sq
    ((contDiff_cutProfile r).differentiable (by simp)) (h1.differentiableAt (by simp))]

variable (hμ0 : ∀ x ≠ z, 0 < extDeriv 𝓘(ℝ, ℂ) μ x ![(1 : ℂ), I]) (hrm : 2 * r ^ 2 < m) {k : ℝ}
  (hk0 : 0 ≤ k) (hk : ∀ w ≠ chartAt ℂ z z, ‖w - chartAt ℂ z z‖ ^ 2 < 2 * r ^ 2 →
    -k ≤ formInChartB 𝓘(ℝ, ℂ) z μ w ![I * (w - chartAt ℂ z z)])

include hq hr hμ hμ0 hrm hk0 hk in
/-- The negative part of the differential after the cut. -/
theorem le_extDeriv_cutForm {w : ℂ} (hw : w ∈ (chartAt ℂ z).target) (hw0 : w ≠ chartAt ℂ z z) :
    -(2 * k * deriv (cutProfile r) (‖w - chartAt ℂ z z‖ ^ 2)) ≤
      formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) (cutForm q r μ)) w ![1, I] := by
  set φ := chartAt ℂ z
  have hxz : φ.symm w ≠ z := fun h => hw0 (by rw [← φ.right_inv hw, h])
  have h1 : 0 < formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) μ) w ![1, I] := by
    have h1 := formInChartB_apply_pair (κ := extDeriv 𝓘(ℝ, ℂ) μ) z (φ.map_target hw)
    rw [φ.right_inv hw] at h1
    exact h1 ▸ mul_pos (det_tangentCoordChange_pos (φ.map_target hw)) (hμ0 _ hxz)
  have h2 : 0 ≤ deriv (cutProfile r) (‖w - φ z‖ ^ 2) := (monotone_cutProfile r).deriv_nonneg
  have h3 (h : 2 * r ^ 2 ≤ ‖w - φ z‖ ^ 2) : deriv (cutProfile r) (‖w - φ z‖ ^ 2) = 0 := by
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    exact (Real.smoothTransition.le_one _).trans_eq (cutProfile_eq_one hr h).symm
  by_cases hx : q (φ.symm w) < m
  · rw [formInChartB_extDeriv_cutForm hq hr hμ hw hw0 hx]
    have h4 : 0 ≤ cutProfile r (‖w - φ z‖ ^ 2) := Real.smoothTransition.nonneg _
    obtain h | h := lt_or_ge (‖w - φ z‖ ^ 2) (2 * r ^ 2)
    · nlinarith [hk w hw0 h, mul_nonneg h4 h1.le]
    · rw [h3 h]
      simpa using mul_nonneg h4 h1.le
  · have h4 := extDeriv_cutForm_eq (μ := μ) hr hq.contMDiff.continuous
      (x := (extChartAt 𝓘(ℝ, ℂ) z).symm w) (hrm.trans_le (not_lt.1 hx))
    have h5 : formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) (cutForm q r μ)) w =
        formInChartB 𝓘(ℝ, ℂ) z (extDeriv 𝓘(ℝ, ℂ) μ) w := by
      unfold formInChartB
      rw [h4]
    rw [h5]
    exact (neg_nonpos.2 (by positivity)).trans h1.le

include hq hr hμ hμ0 hrm hk0 hk in
/-- The integral near the point at which the form is cut off. -/
theorem le_chartArea_cutForm {N : Set S} (hN : IsClosed N) (hnull : IsChartNull N) {f : S → ℤ}
    (hf : ∀ z ∉ N, ∀ᶠ w in 𝓝 z, f w = f z) {C : ℝ} (hC : ∀ x ∉ N, |(f x : ℝ)| ≤ C)
    (hfz : 0 ≤ f z) {χ : S → ℝ} (hχ : Continuous χ) {K : Set S} (hK : IsCompact K)
    (hKz : K ⊆ (chartAt ℂ z).source) (hχK : ∀ x ∉ K, χ x = 0) (hfK : ∀ x ∈ K, f x = f z)
    (hχ1 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    -(2 * π * k * f z) ≤
      chartArea z (fun x => χ x * f x) (extDeriv 𝓘(ℝ, ℂ) (cutForm q r μ)) := by
  set φ := chartAt ℂ z
  set g : ℂ → ℝ := fun w => deriv (cutProfile r) (‖w - φ z‖ ^ 2)
  have hg0 (w : ℂ) : 0 ≤ g w := (monotone_cutProfile r).deriv_nonneg
  have hgπ : ∫ w, g w = π := integral_deriv_norm_sq
    ((contDiff_cutProfile r).differentiable (by simp)) (monotone_cutProfile r)
    (cutProfile_eq_zero hr (sq_nonneg r))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (2 * r ^ 2)).mono fun s hs =>
      (cutProfile_eq_one hr hs).symm)) (φ z)
  have hg : Integrable g := Integrable.of_integral_ne_zero (hgπ ▸ Real.pi_ne_zero)
  have h1 := integrableOn_chart hN hnull hf hC hχ (isSmoothForm_cutForm hq hr hμ).extDeriv hK hKz
    fun x hx => Or.inl (hχK x hx)
  have hf0 : (0 : ℝ) ≤ f z := by exact_mod_cast hfz
  have h2 : -(2 * π * k * f z) ≤ ∫ w in φ.target, -(2 * k * f z) * g w := by
    rw [integral_const_mul]
    have h3 := setIntegral_le_integral (s := φ.target) hg (Eventually.of_forall hg0)
    rw [hgπ] at h3
    have h4 : 0 ≤ k * f z := mul_nonneg hk0 hf0
    nlinarith
  refine h2.trans (integral_mono_ae (hg.const_mul _).integrableOn h1 ?_)
  filter_upwards [ae_restrict_mem φ.open_target.measurableSet, Measure.ae_ne _ (φ z)] with w hw hw0
  have h3 := le_extDeriv_cutForm hq hr hμ hμ0 hrm hk0 hk hw hw0
  change -(2 * k * f z) * g w ≤ χ (φ.symm w) * f (φ.symm w) * _
  by_cases hx : φ.symm w ∈ K
  · rw [hfK _ hx]
    obtain ⟨h4, h5⟩ := hχ1 (φ.symm w)
    have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h4 hf0)
    refine le_trans ?_ h6
    have h7 : 0 ≤ f z * (2 * k * g w) := mul_nonneg hf0 (mul_nonneg (by positivity) (hg0 w))
    change _ ≤ χ (φ.symm w) * f z * -(2 * k * g w)
    nlinarith
  · rw [hχK _ hx, zero_mul, zero_mul]
    have h7 : 0 ≤ f z * (2 * k * g w) := mul_nonneg hf0 (mul_nonneg (by positivity) (hg0 w))
    linarith

/-- A function may be moved from the form to the weight. -/
theorem chartArea_smul (c : S) (χ w : S → ℝ)
    (κ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chartArea c w (fun x => χ x • κ x) = chartArea c (fun x => χ x * w x) κ := by
  unfold chartArea
  refine setIntegral_congr_fun (chartAt ℂ c).open_target.measurableSet fun y hy => ?_
  have h1 := formInChartB_apply_pair (κ := κ) c ((chartAt ℂ c).map_target hy)
  have h2 := formInChartB_apply_pair (κ := fun x => χ x • κ x) c ((chartAt ℂ c).map_target hy)
  rw [(chartAt ℂ c).right_inv hy] at h1 h2
  simp only [h1, h2]
  change _ * (_ * (χ _ * κ _ _)) = _
  ring

theorem chartArea_congr (c : S) {w : S → ℝ}
    {κ κ' : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ x, w x ≠ 0 → κ x = κ' x) :
    chartArea c w κ = chartArea c w κ' := by
  unfold chartArea
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : w ((chartAt ℂ c).symm y) = 0
  · simp only [hy, zero_mul]
  · have h1 : κ ((extChartAt 𝓘(ℝ, ℂ) c).symm y) = κ' ((extChartAt 𝓘(ℝ, ℂ) c).symm y) := h _ hy
    simp only [formInChartB, h1]

/-- The integral of a positive form over a small disc. -/
theorem chartArea_pos {N : Set S} (hN : IsClosed N) (hnull : IsChartNull N) {f : S → ℤ}
    (hf : ∀ z ∉ N, ∀ᶠ w in 𝓝 z, f w = f z) {C : ℝ} (hC : ∀ x ∉ N, |(f x : ℝ)| ≤ C) {p : S}
    (ζ : SmoothBumpFunction 𝓘(ℝ, ℂ) p) (hζ : ∀ x ∈ tsupport ζ, 0 < f x)
    {κ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ} (hκ : IsSmoothForm 𝓘(ℝ, ℂ) κ)
    (hκ0 : ∀ x ∈ tsupport ζ, 0 < κ x ![(1 : ℂ), I]) :
    0 < chartArea p (fun x => ζ x * f x) κ := by
  set φ := chartAt ℂ p
  have h1 := integrableOn_chart hN hnull hf hC ζ.continuous hκ ζ.hasCompactSupport
    ζ.tsupport_subset_chartAt_source
    fun x hx => Or.inl (image_eq_zero_of_notMem_tsupport hx)
  have h2 (w : ℂ) (hw : w ∈ φ.target) (h : φ.symm w ∈ Function.support ζ) :
      0 < ζ (φ.symm w) * f (φ.symm w) * formInChartB 𝓘(ℝ, ℂ) p κ w ![1, I] := by
    have h3 := formInChartB_apply_pair (κ := κ) p (φ.map_target hw)
    rw [φ.right_inv hw] at h3
    rw [h3]
    have h4 := subset_tsupport _ h
    exact mul_pos (mul_pos (ζ.nonneg.lt_of_ne' h) (by exact_mod_cast hζ _ h4))
      (mul_pos (det_tangentCoordChange_pos (φ.map_target hw)) (hκ0 _ h4))
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ h1).2 ?_
  · filter_upwards [ae_restrict_mem φ.open_target.measurableSet] with w hw
    by_cases h : φ.symm w ∈ Function.support ζ
    · exact (h2 w hw h).le
    · rw [Function.notMem_support.1 h, zero_mul, zero_mul]
      rfl
  · refine (IsOpen.measure_pos volume (φ.isOpen_inter_preimage_symm ζ.isOpen_support)
      ⟨φ p, mem_chart_target ℂ p, ?_⟩).trans_le
        (measure_mono fun w hw => ⟨(h2 w hw.1 hw.2).ne', hw.1⟩)
    rw [mem_preimage, φ.left_inv (mem_chart_source ℂ p)]
    exact ζ.c_mem_support

end SeibergWitten.HeegaardPlug
