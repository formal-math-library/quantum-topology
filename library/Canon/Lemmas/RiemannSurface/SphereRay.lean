import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The negative real half-line of the Riemann sphere

The half-line of the negative real numbers, run over `[0, 1]` from `0` to `∞`, is an arc of the
Riemann sphere `OnePoint ℂ`. This file records that it is a simple arc, how its two ends leave
`0` and `∞` in the two charts `z` and `1 / z` of the sphere, and that its complement, the slit
plane, is connected and contractible.

## Main definitions

* `Canon.Models.RiemannSphereOnePoint.negRay`: the arc `t ↦ -t / (1 - t)`, with value `∞` from
  `t = 1` on.

## Main results

* `Canon.Models.RiemannSphereOnePoint.negRay_crossing_zero`,
  `Canon.Models.RiemannSphereOnePoint.negRay_crossing_infty`: in the chart `z` around `0` the arc,
  and in the chart `1 / z` around `∞` the arc run backwards, first meet the circle of radius
  `r < 1` at the parameter `r / (1 + r)`.
* `Canon.Models.RiemannSphereOnePoint.contractibleSpace_compl_image_negRay`,
  `Canon.Models.RiemannSphereOnePoint.isConnected_compl_image_negRay`: the complement of the arc
  is contractible and connected.
-/

open Set OnePoint

namespace Canon.Models.RiemannSphereOnePoint

/-- The negative real half-line of the Riemann sphere, run over `[0, 1]` from `0` to `∞`: the
point `-t / (1 - t)` for `t < 1`, and `∞` from `t = 1` on. -/
noncomputable def negRay (t : ℝ) : OnePoint ℂ :=
  if t < 1 then (((-(t / (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) else ∞

/-- Before the parameter `1` the half-line is at the point `-t / (1 - t)` of the plane. -/
theorem negRay_of_lt {t : ℝ} (ht : t < 1) :
    negRay t = (((-(t / (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) :=
  if_pos ht

/-- From the parameter `1` on the half-line is at `∞`. -/
theorem negRay_of_le {t : ℝ} (ht : 1 ≤ t) : negRay t = ∞ :=
  if_neg (not_lt.2 ht)

/-- The half-line starts at `0`. -/
theorem negRay_zero : negRay 0 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [negRay_of_lt one_pos]
  simp

/-- The half-line ends at `∞`. -/
theorem negRay_one : negRay 1 = ∞ :=
  negRay_of_le le_rfl

/-- After the parameter `0` and up to the parameter `1` the half-line is the inversion of the
point `-(1 - t) / t` of the plane. -/
theorem negRay_eq_sphereInv {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    negRay t = sphereInv (((-((1 - t) / t) : ℝ) : ℂ) : OnePoint ℂ) := by
  rcases h1.lt_or_eq with h1 | rfl
  · have hne : (((-((1 - t) / t) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (div_ne_zero (sub_pos.2 h1).ne' h0.ne'))
    rw [negRay_of_lt h1, sphereInv_coe_of_ne hne, ← Complex.ofReal_inv, inv_neg, inv_div]
  · rw [negRay_one, sub_self, zero_div, neg_zero, Complex.ofReal_zero, sphereInv_zero]

/-- The half-line is continuous on `[0, 1]`. -/
theorem continuousOn_negRay : ContinuousOn negRay (Icc 0 1) := by
  intro t ht
  rcases ht.2.lt_or_eq with h1 | rfl
  · refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun t : ℝ => (((-(t / (1 - t)) : ℝ) : ℂ) : OnePoint ℂ)) t :=
      continuous_coe.continuousAt.comp (Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_id.div (continuousAt_const.sub continuousAt_id)
          (sub_pos.2 h1).ne').neg))
    refine hc.congr ?_
    filter_upwards [Iio_mem_nhds h1] with s hs
    exact (negRay_of_lt hs).symm
  · have hc : ContinuousAt
        (fun t : ℝ => sphereInv (((-((1 - t) / t) : ℝ) : ℂ) : OnePoint ℂ)) 1 :=
      continuous_sphereInv.continuousAt.comp (continuous_coe.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.comp
          (((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero).neg)))
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (negRay_eq_sphereInv one_pos le_rfl)
    filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds one_pos)] with s hs
    exact negRay_eq_sphereInv hs.2 hs.1.2

/-- The half-line is injective on the open interval. -/
theorem injOn_negRay : InjOn negRay (Ioo 0 1) := by
  intro s hs t ht h
  rw [negRay_of_lt hs.2, negRay_of_lt ht.2] at h
  have h' : s / (1 - s) = t / (1 - t) :=
    neg_injective (Complex.ofReal_injective (OnePoint.coe_injective h))
  rw [div_eq_div_iff (sub_pos.2 hs.2).ne' (sub_pos.2 ht.2).ne'] at h'
  linarith

/-- Inside the open interval the half-line does not meet `0`. -/
theorem negRay_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : negRay s ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rw [negRay_of_lt hs.2]
  exact fun h => (neg_ne_zero.2 (div_ne_zero hs.1.ne' (sub_pos.2 hs.2).ne'))
    (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h))

/-- Inside the open interval the half-line does not meet `∞`. -/
theorem negRay_ne_infty {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : negRay s ≠ ∞ := by
  rw [negRay_of_lt hs.2]
  exact OnePoint.coe_ne_infty _

/-- The point `0` lies in the chart `z` and not in the chart `1 / z`. -/
theorem zero_mem_chartZero_source : ((0 : ℂ) : OnePoint ℂ) ∈ chartZero.source ∧
    ((0 : ℂ) : OnePoint ℂ) ∉ chartInfty.source := by
  rw [chartZero_source, chartInfty_source, mem_preimage, sphereInv_zero]
  exact ⟨mem_range_self _, OnePoint.infty_notMem_range_coe⟩

/-- The point `∞` lies in the chart `1 / z` and not in the chart `z`. -/
theorem infty_mem_chartInfty_source : (∞ : OnePoint ℂ) ∈ chartInfty.source ∧
    (∞ : OnePoint ℂ) ∉ chartZero.source := by
  rw [chartZero_source, chartInfty_source, mem_preimage, sphereInv_infty]
  exact ⟨mem_range_self _, OnePoint.infty_notMem_range_coe⟩

/-- Before the parameter `1` the coordinate `z` of the half-line is `-t / (1 - t)`. -/
theorem chartZero_negRay {s : ℝ} (hs : s < 1) :
    chartZero (negRay s) = ((-(s / (1 - s)) : ℝ) : ℂ) := by
  rw [negRay_of_lt hs, chartZero_coe]

/-- The coordinate `1 / z` of the half-line run backwards is `-s / (1 - s)` before the
parameter `1`. -/
theorem chartInfty_negRay_one_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    chartInfty (negRay (1 - s)) = ((-(s / (1 - s)) : ℝ) : ℂ) := by
  rw [chartInfty_apply, negRay_eq_sphereInv (sub_pos.2 h1) (sub_le_self 1 h0),
    sphereInv_sphereInv, chartZero_coe, sub_sub_cancel]

/-- The distance from `0` of the point `-s / (1 - s)` of the plane, for `0 ≤ s < 1`. -/
theorem norm_ofReal_neg_div_one_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    ‖((-(s / (1 - s)) : ℝ) : ℂ) - 0‖ = s / (1 - s) := by
  rw [sub_zero, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg (div_nonneg h0 (sub_pos.2 h1).le)]

/-- The parameter `r / (1 + r)` lies before `1`, and the function `s / (1 - s)` is less than
`r` before it and equal to `r` at it. -/
theorem div_one_sub_lt {r : ℝ} (hr : 0 < r) :
    r / (1 + r) < 1 ∧ (∀ s, s < r / (1 + r) → s / (1 - s) < r) ∧
      r / (1 + r) / (1 - r / (1 + r)) = r := by
  have hr1 : 0 < 1 + r := by linarith
  have hlt : r / (1 + r) < 1 := (div_lt_one hr1).2 (by linarith)
  refine ⟨hlt, fun s hs => ?_, ?_⟩
  · have hs1 : 0 < 1 - s := by linarith
    rw [lt_div_iff₀ hr1] at hs
    rw [div_lt_iff₀ hs1]
    linarith
  · field_simp
    ring

/-- In the chart `z` around `0` the half-line stays in the chart up to the parameter
`r / (1 + r)`, where it first meets the circle of radius `r < 1` around `0`. -/
theorem negRay_crossing_zero {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∀ s ∈ Icc 0 (r / (1 + r)), negRay s ∈ chartZero.source) ∧
    (∀ s ∈ Ico 0 (r / (1 + r)),
      ‖chartZero (negRay s) - chartZero ((0 : ℂ) : OnePoint ℂ)‖ < r) ∧
    ‖chartZero (negRay (r / (1 + r))) - chartZero ((0 : ℂ) : OnePoint ℂ)‖ = r := by
  obtain ⟨hlt, hlt', heq⟩ := div_one_sub_lt hr.1
  have hr0 : 0 ≤ r / (1 + r) := div_nonneg hr.1.le (by linarith [hr.1])
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩
  · rw [negRay_of_lt (hs.2.trans_lt hlt), chartZero_source]
    exact mem_range_self _
  · rw [chartZero_negRay (hs.2.trans hlt), chartZero_coe,
      norm_ofReal_neg_div_one_sub hs.1 (hs.2.trans hlt)]
    exact hlt' s hs.2
  · rw [chartZero_negRay hlt, chartZero_coe, norm_ofReal_neg_div_one_sub hr0 hlt, heq]

/-- In the chart `1 / z` around `∞` the half-line run backwards stays in the chart up to the
parameter `r / (1 + r)`, where it first meets the circle of radius `r < 1` around `∞`. -/
theorem negRay_crossing_infty {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∀ s ∈ Icc 0 (r / (1 + r)), negRay (1 - s) ∈ chartInfty.source) ∧
    (∀ s ∈ Ico 0 (r / (1 + r)),
      ‖chartInfty (negRay (1 - s)) - chartInfty (∞ : OnePoint ℂ)‖ < r) ∧
    ‖chartInfty (negRay (1 - r / (1 + r))) - chartInfty (∞ : OnePoint ℂ)‖ = r := by
  obtain ⟨hlt, hlt', heq⟩ := div_one_sub_lt hr.1
  have hr0 : 0 ≤ r / (1 + r) := div_nonneg hr.1.le (by linarith [hr.1])
  have hinf : chartInfty (∞ : OnePoint ℂ) = 0 := by
    rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩
  · rw [chartInfty_source, mem_preimage,
      negRay_eq_sphereInv (sub_pos.2 (hs.2.trans_lt hlt)) (sub_le_self 1 hs.1),
      sphereInv_sphereInv]
    exact mem_range_self _
  · rw [chartInfty_negRay_one_sub hs.1 (hs.2.trans hlt), hinf,
      norm_ofReal_neg_div_one_sub hs.1 (hs.2.trans hlt)]
    exact hlt' s hs.2
  · rw [chartInfty_negRay_one_sub hr0 hlt, hinf, norm_ofReal_neg_div_one_sub hr0 hlt, heq]

/-- The complement of the half-line in the sphere is the slit plane. -/
theorem compl_image_negRay :
    (negRay '' Icc 0 1)ᶜ = ((↑) : ℂ → OnePoint ℂ) '' Complex.slitPlane := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    refine iff_of_false (fun h => h ⟨1, right_mem_Icc.2 zero_le_one, negRay_one⟩) ?_
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  | coe z =>
    rw [mem_compl_iff, (OnePoint.coe_injective (X := ℂ)).mem_set_image,
      Complex.mem_slitPlane_iff, ← not_iff_not, not_not, not_or, not_lt, not_not]
    constructor
    · rintro ⟨t, ht, h⟩
      rcases ht.2.lt_or_eq with h1 | rfl
      · rw [negRay_of_lt h1] at h
        rw [← OnePoint.coe_injective h, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨neg_nonpos.2 (div_nonneg ht.1 (sub_pos.2 h1).le), rfl⟩
      · rw [negRay_one] at h
        exact absurd h.symm (OnePoint.coe_ne_infty z)
    · rintro ⟨hre, him⟩
      have h1 : 0 < 1 - z.re := by linarith
      have hlt : -z.re / (1 - z.re) < 1 := (div_lt_one h1).2 (by linarith)
      refine ⟨-z.re / (1 - z.re), ⟨div_nonneg (neg_nonneg.2 hre) h1.le, hlt.le⟩, ?_⟩
      rw [negRay_of_lt hlt]
      congr 1
      apply Complex.ext
      · rw [Complex.ofReal_re]
        field_simp
        ring
      · rw [Complex.ofReal_im, him]

/-- The complement of the half-line in the sphere is connected. -/
theorem isConnected_compl_image_negRay : IsConnected (negRay '' Icc 0 1)ᶜ := by
  rw [compl_image_negRay]
  exact (Complex.starConvex_one_slitPlane.isPathConnected
    Complex.one_mem_slitPlane).isConnected.image _ OnePoint.continuous_coe.continuousOn

/-- The complement of the half-line in the sphere is contractible: it is the slit plane, which is
star-shaped around `1`. -/
theorem contractibleSpace_compl_image_negRay :
    ContractibleSpace ((negRay '' Icc 0 1)ᶜ : Set (OnePoint ℂ)) := by
  rw [compl_image_negRay]
  have := Complex.starConvex_one_slitPlane.contractibleSpace ⟨1, Complex.one_mem_slitPlane⟩
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
    Complex.slitPlane).symm.contractibleSpace

end Canon.Models.RiemannSphereOnePoint
