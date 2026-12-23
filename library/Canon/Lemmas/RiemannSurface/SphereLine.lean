import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The real line of the Riemann sphere as a loop at infinity

The real line together with the point `∞` is a simple closed curve of the Riemann sphere
`OnePoint ℂ`. This file records it as a loop at `∞` run over `[0, 1]`, how its two ends leave `∞`
in the chart `1 / z`, and that it cuts the sphere into the upper and the lower half-plane, both
contractible.

## Main definitions

* `Canon.Models.RiemannSphereOnePoint.realLoop`: the loop
  `t ↦ (2t - 1) / (2 min t (1 - t))` for `0 < t < 1`, with value `∞` otherwise.

## Main results

* `Canon.Models.RiemannSphereOnePoint.realLoop_crossing_start`,
  `Canon.Models.RiemannSphereOnePoint.realLoop_crossing_finish`: in the chart `1 / z` around `∞`
  the loop, and the loop run backwards, first meet the circle of radius `r` at the parameter
  `r / (2 (1 + r))`, at the points `-r` and `r`.
* `Canon.Models.RiemannSphereOnePoint.connectedComponentIn_compl_image_realLoop_of_pos`,
  `Canon.Models.RiemannSphereOnePoint.connectedComponentIn_compl_image_realLoop_of_neg`: the
  components of the complement of the loop are the upper and the lower half-plane.
-/

open Set OnePoint

namespace Canon.Models.RiemannSphereOnePoint

/-- The real line of the Riemann sphere as a loop at `∞`, run over `[0, 1]` from `-∞` to `+∞`: the
point `(2t - 1) / (2 min t (1 - t))` for `0 < t < 1`, and `∞` otherwise. -/
noncomputable def realLoop (t : ℝ) : OnePoint ℂ :=
  if 0 < t ∧ t < 1 then ((((2 * t - 1) / (2 * min t (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) else ∞

/-- Inside the open interval the loop is at the point `(2t - 1) / (2 min t (1 - t))` of the
plane. -/
theorem realLoop_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    realLoop t = ((((2 * t - 1) / (2 * min t (1 - t)) : ℝ) : ℂ) : OnePoint ℂ) :=
  if_pos ht

/-- The loop starts at `∞`. -/
theorem realLoop_zero : realLoop 0 = ∞ :=
  if_neg fun h => lt_irrefl _ h.1

/-- The loop ends at `∞`. -/
theorem realLoop_one : realLoop 1 = ∞ :=
  if_neg fun h => lt_irrefl _ h.2

/-- In its first half the loop is the inversion of the point `2t / (2t - 1)` of the plane. -/
theorem realLoop_eq_sphereInv_of_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 2) :
    realLoop t = sphereInv ((((2 * t / (2 * t - 1) : ℝ)) : ℂ) : OnePoint ℂ) := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [realLoop_zero, mul_zero, zero_div, Complex.ofReal_zero, sphereInv_zero]
  · have hne : ((2 * t / (2 * t - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero (by positivity) (by linarith))
    rw [realLoop_of_mem ⟨h0, by linarith⟩, sphereInv_coe_of_ne hne, ← Complex.ofReal_inv, inv_div,
      min_eq_left (by linarith)]

/-- In its second half the loop is the inversion of the point `2(1 - t) / (2t - 1)` of the
plane. -/
theorem realLoop_eq_sphereInv_of_gt {t : ℝ} (h0 : 1 / 2 < t) (h1 : t ≤ 1) :
    realLoop t = sphereInv ((((2 * (1 - t) / (2 * t - 1) : ℝ)) : ℂ) : OnePoint ℂ) := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [realLoop_one, sub_self, mul_zero, zero_div, Complex.ofReal_zero, sphereInv_zero]
  · have hne : ((2 * (1 - t) / (2 * t - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero (by nlinarith) (by linarith))
    rw [realLoop_of_mem ⟨by linarith, h1⟩, sphereInv_coe_of_ne hne, ← Complex.ofReal_inv, inv_div,
      min_eq_right (by linarith)]

/-- The loop is continuous on `[0, 1]`. -/
theorem continuousOn_realLoop : ContinuousOn realLoop (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · have hc : ContinuousAt
        (fun t : ℝ => sphereInv ((((2 * t / (2 * t - 1) : ℝ)) : ℂ) : OnePoint ℂ)) 0 :=
      continuous_sphereInv.continuousAt.comp (continuous_coe.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id).div
            ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) (by norm_num))))
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_
      (realLoop_eq_sphereInv_of_lt le_rfl (by norm_num))
    filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with s hs
    exact realLoop_eq_sphereInv_of_lt hs.1.1 hs.2
  rcases ht.2.eq_or_lt with rfl | h1
  · have hc : ContinuousAt
        (fun t : ℝ => sphereInv ((((2 * (1 - t) / (2 * t - 1) : ℝ)) : ℂ) : OnePoint ℂ)) 1 :=
      continuous_sphereInv.continuousAt.comp (continuous_coe.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
            ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) (by norm_num))))
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_
      (realLoop_eq_sphereInv_of_gt (by norm_num) le_rfl)
    filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with s hs
    exact realLoop_eq_sphereInv_of_gt hs.2 hs.1.2
  · refine ContinuousAt.continuousWithinAt ?_
    have hm : 0 < min t (1 - t) := lt_min h0 (sub_pos.2 h1)
    have hc : ContinuousAt
        (fun t : ℝ => ((((2 * t - 1) / (2 * min t (1 - t)) : ℝ) : ℂ) : OnePoint ℂ)) t :=
      continuous_coe.continuousAt.comp (Complex.continuous_ofReal.continuousAt.comp
        (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
          (continuousAt_const.mul (continuousAt_id.min (continuousAt_const.sub continuousAt_id)))
          (by positivity)))
    refine hc.congr ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    exact (realLoop_of_mem hs).symm

/-- The coordinate `(2t - 1) / (2 min t (1 - t))` is `1 - 1 / (2t)` in the first half of the
interval and `1 / (2(1 - t)) - 1` in the second. -/
theorem div_min_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t ≤ 1 / 2 → (2 * t - 1) / (2 * min t (1 - t)) = 1 - 1 / (2 * t)) ∧
      (1 / 2 ≤ t → (2 * t - 1) / (2 * min t (1 - t)) = 1 / (2 * (1 - t)) - 1) := by
  have h0 := ht.1
  have h1 : 0 < 1 - t := sub_pos.2 ht.2
  constructor
  · intro h
    rw [min_eq_left (by linarith)]
    field_simp
  · intro h
    rw [min_eq_right (by linarith)]
    field_simp
    ring

/-- The loop is injective on the open interval. -/
theorem injOn_realLoop : InjOn realLoop (Ioo 0 1) := by
  intro s hs t ht h
  rw [realLoop_of_mem hs, realLoop_of_mem ht] at h
  have h' : (2 * s - 1) / (2 * min s (1 - s)) = (2 * t - 1) / (2 * min t (1 - t)) :=
    Complex.ofReal_injective (OnePoint.coe_injective h)
  have hs0 := hs.1
  have ht0 := ht.1
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  rcases le_total s (1 / 2) with hs2 | hs2 <;> rcases le_total t (1 / 2) with ht2 | ht2
  · rw [(div_min_eq hs).1 hs2, (div_min_eq ht).1 ht2] at h'
    have h2 : 1 / (2 * s) = 1 / (2 * t) := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    linarith
  · rw [(div_min_eq hs).1 hs2, (div_min_eq ht).2 ht2] at h'
    have h3 : 1 ≤ 1 / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : 1 ≤ 1 / (2 * (1 - t)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 1 / (2 * s) = 1 := by linarith
    rw [div_eq_iff (by positivity)] at h5
    have h6 : 1 / (2 * (1 - t)) = 1 := by linarith
    rw [div_eq_iff (by positivity)] at h6
    linarith
  · rw [(div_min_eq hs).2 hs2, (div_min_eq ht).1 ht2] at h'
    have h3 : 1 ≤ 1 / (2 * t) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : 1 ≤ 1 / (2 * (1 - s)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 1 / (2 * t) = 1 := by linarith
    rw [div_eq_iff (by positivity)] at h5
    have h6 : 1 / (2 * (1 - s)) = 1 := by linarith
    rw [div_eq_iff (by positivity)] at h6
    linarith
  · rw [(div_min_eq hs).2 hs2, (div_min_eq ht).2 ht2] at h'
    have h2 : 1 / (2 * (1 - s)) = 1 / (2 * (1 - t)) := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    linarith

/-- Inside the open interval the loop does not meet `∞`. -/
theorem realLoop_ne_infty {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : realLoop s ≠ ∞ := by
  rw [realLoop_of_mem hs]
  exact OnePoint.coe_ne_infty _

/-- The coordinate `1 / z` of the loop in its first half is `2s / (2s - 1)`. -/
theorem chartInfty_realLoop {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1 / 2) :
    chartInfty (realLoop s) = ((2 * s / (2 * s - 1) : ℝ) : ℂ) := by
  rw [chartInfty_apply, realLoop_eq_sphereInv_of_lt h0 h1, sphereInv_sphereInv, chartZero_coe]

/-- The coordinate `1 / z` of the loop run backwards is `2s / (1 - 2s)` in its first half. -/
theorem chartInfty_realLoop_one_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1 / 2) :
    chartInfty (realLoop (1 - s)) = ((2 * s / (1 - 2 * s) : ℝ) : ℂ) := by
  rw [chartInfty_apply, realLoop_eq_sphereInv_of_gt (by linarith) (by linarith),
    sphereInv_sphereInv, chartZero_coe]
  congr 2 <;> ring

/-- The parameter `r / (2 (1 + r))` lies before `1 / 2`, and the function `2s / (1 - 2s)` is less
than `r` before it and equal to `r` at it. -/
theorem two_mul_div_one_sub_lt {r : ℝ} (hr : 0 < r) :
    r / (2 * (1 + r)) < 1 / 2 ∧ (∀ s, s < r / (2 * (1 + r)) → 2 * s / (1 - 2 * s) < r) ∧
      2 * (r / (2 * (1 + r))) / (1 - 2 * (r / (2 * (1 + r)))) = r := by
  have hr1 : 0 < 1 + r := by linarith
  have hlt : r / (2 * (1 + r)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨hlt, fun s hs => ?_, ?_⟩
  · have hs1 : 0 < 1 - 2 * s := by linarith
    rw [lt_div_iff₀ (by positivity)] at hs
    rw [div_lt_iff₀ hs1]
    linarith
  · field_simp
    ring

/-- The chart `1 / z` takes `∞` to `0`. -/
theorem chartInfty_infty : chartInfty (∞ : OnePoint ℂ) = 0 := by
  rw [chartInfty_apply, sphereInv_infty, chartZero_coe]

/-- In the chart `1 / z` around `∞` the loop stays in the chart up to the parameter
`r / (2 (1 + r))`, where it first meets the circle of radius `r` around `∞`, at the point `-r`. -/
theorem realLoop_crossing_start {r : ℝ} (hr : 0 < r) :
    (∀ s ∈ Icc 0 (r / (2 * (1 + r))), realLoop s ∈ chartInfty.source) ∧
    (∀ s ∈ Ico 0 (r / (2 * (1 + r))),
      ‖chartInfty (realLoop s) - chartInfty (∞ : OnePoint ℂ)‖ < r) ∧
    chartInfty (realLoop (r / (2 * (1 + r)))) - chartInfty (∞ : OnePoint ℂ) = -(r : ℂ) := by
  obtain ⟨hlt, hlt', heq⟩ := two_mul_div_one_sub_lt hr
  have hr0 : 0 ≤ r / (2 * (1 + r)) := div_nonneg hr.le (by linarith)
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩
  · rw [chartInfty_source, mem_preimage, realLoop_eq_sphereInv_of_lt hs.1 (hs.2.trans_lt hlt),
      sphereInv_sphereInv]
    exact mem_range_self _
  · have hs1 : 0 < 1 - 2 * s := by linarith [hs.2]
    have hneg : 2 * s / (2 * s - 1) = -(2 * s / (1 - 2 * s)) := by
      rw [← div_neg, neg_sub]
    rw [chartInfty_realLoop hs.1 (hs.2.trans hlt), chartInfty_infty, sub_zero, Complex.norm_real,
      hneg, norm_neg, Real.norm_of_nonneg (div_nonneg (by linarith [hs.1]) hs1.le)]
    exact hlt' s hs.2
  · have hneg : 2 * (r / (2 * (1 + r))) / (2 * (r / (2 * (1 + r))) - 1) = -r := by
      rw [← neg_sub 1, div_neg, heq]
    rw [chartInfty_realLoop hr0 hlt, chartInfty_infty, sub_zero, hneg, Complex.ofReal_neg]

/-- In the chart `1 / z` around `∞` the loop run backwards stays in the chart up to the parameter
`r / (2 (1 + r))`, where it first meets the circle of radius `r` around `∞`, at the point `r`. -/
theorem realLoop_crossing_finish {r : ℝ} (hr : 0 < r) :
    (∀ s ∈ Icc 0 (r / (2 * (1 + r))), realLoop (1 - s) ∈ chartInfty.source) ∧
    (∀ s ∈ Ico 0 (r / (2 * (1 + r))),
      ‖chartInfty (realLoop (1 - s)) - chartInfty (∞ : OnePoint ℂ)‖ < r) ∧
    chartInfty (realLoop (1 - r / (2 * (1 + r)))) - chartInfty (∞ : OnePoint ℂ) = (r : ℂ) := by
  obtain ⟨hlt, hlt', heq⟩ := two_mul_div_one_sub_lt hr
  have hr0 : 0 ≤ r / (2 * (1 + r)) := div_nonneg hr.le (by linarith)
  refine ⟨fun s hs => ?_, fun s hs => ?_, ?_⟩
  · rw [chartInfty_source, mem_preimage,
      realLoop_eq_sphereInv_of_gt (by linarith [hs.2]) (by linarith [hs.1]), sphereInv_sphereInv]
    exact mem_range_self _
  · have hs1 : 0 < 1 - 2 * s := by linarith [hs.2]
    rw [chartInfty_realLoop_one_sub hs.1 (hs.2.trans hlt), chartInfty_infty, sub_zero,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith [hs.1]) hs1.le)]
    exact hlt' s hs.2
  · rw [chartInfty_realLoop_one_sub hr0 hlt, chartInfty_infty, sub_zero, heq]

/-- The loop consists of `∞` and the real points: its complement is the set of the points of the
plane off the real line. -/
theorem compl_image_realLoop :
    (realLoop '' Icc 0 1)ᶜ = ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im ≠ 0} := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    refine iff_of_false (fun h => h ⟨0, left_mem_Icc.2 zero_le_one, realLoop_zero⟩) ?_
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  | coe z =>
    rw [mem_compl_iff, (OnePoint.coe_injective (X := ℂ)).mem_set_image, mem_ofPred_eq,
      not_iff_not]
    constructor
    · rintro ⟨t, ht, h⟩
      by_cases hmem : t ∈ Ioo (0 : ℝ) 1
      · rw [realLoop_of_mem hmem] at h
        rw [← OnePoint.coe_injective h, Complex.ofReal_im]
      · rw [realLoop, if_neg (show ¬(0 < t ∧ t < 1) from hmem)] at h
        exact absurd h.symm (OnePoint.coe_ne_infty z)
    · intro him
      rcases le_total z.re 0 with hre | hre
      · have h1 : 0 < 1 - z.re := by linarith
        have hmem : 1 / (2 * (1 - z.re)) ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_lt_one (by positivity)]
          linarith
        have hle : 1 / (2 * (1 - z.re)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          linarith
        refine ⟨_, ⟨hmem.1.le, hmem.2.le⟩, ?_⟩
        rw [realLoop_of_mem hmem, (div_min_eq hmem).1 hle]
        refine congrArg _ (Complex.ext ?_ ?_)
        · rw [Complex.ofReal_re]
          field_simp
          ring
        · rw [Complex.ofReal_im, him]
      · have h1 : 0 < 1 + z.re := by linarith
        have hlt : 1 / (2 * (1 + z.re)) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have hmem : 1 - 1 / (2 * (1 + z.re)) ∈ Ioo (0 : ℝ) 1 :=
          ⟨sub_pos.2 hlt, sub_lt_self _ (by positivity)⟩
        have hle : 1 / 2 ≤ 1 - 1 / (2 * (1 + z.re)) := by
          have : 1 / (2 * (1 + z.re)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]
            linarith
          linarith
        refine ⟨_, ⟨hmem.1.le, hmem.2.le⟩, ?_⟩
        rw [realLoop_of_mem hmem, (div_min_eq hmem).2 hle]
        refine congrArg _ (Complex.ext ?_ ?_)
        · rw [Complex.ofReal_re]
          field_simp
          ring
        · rw [Complex.ofReal_im, him]

/-- In a union of two disjoint open sets, the component of a point of the first set, when that
set is connected, is the first set. -/
theorem connectedComponentIn_union_eq_left {X : Type*} [TopologicalSpace X] {u v : Set X}
    (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v) (hc : IsPreconnected u) {x : X}
    (hx : x ∈ u) : connectedComponentIn (u ∪ v) x = u :=
  Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩)
    (hc.subset_connectedComponentIn hx subset_union_left)

/-- The complement of the loop is the union of the upper and the lower half-plane. -/
theorem compl_image_realLoop_eq_union :
    (realLoop '' Icc 0 1)ᶜ = ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 < w.im} ∪
      ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im < 0} := by
  rw [compl_image_realLoop, ← image_union]
  congr 1
  ext w
  exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') fun h => h.ne⟩

/-- The upper half-plane of the sphere is open. -/
theorem isOpen_image_upper : IsOpen (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 < w.im}) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

/-- The lower half-plane of the sphere is open. -/
theorem isOpen_image_lower : IsOpen (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im < 0}) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)

/-- The upper and the lower half-plane of the sphere are disjoint. -/
theorem disjoint_image_upper_lower :
    Disjoint (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 < w.im})
      (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im < 0}) := by
  rw [disjoint_image_iff OnePoint.coe_injective, disjoint_left]
  exact fun w (hw : 0 < w.im) (hw' : w.im < 0) => lt_asymm hw hw'

/-- The component of a point of the upper half-plane in the complement of the loop is the upper
half-plane. -/
theorem connectedComponentIn_compl_image_realLoop_of_pos {z : ℂ} (hz : 0 < z.im) :
    connectedComponentIn (realLoop '' Icc 0 1)ᶜ (z : OnePoint ℂ) =
      ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 < w.im} := by
  rw [compl_image_realLoop_eq_union]
  exact connectedComponentIn_union_eq_left isOpen_image_upper isOpen_image_lower
    disjoint_image_upper_lower
    ((convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ⟨z, hz, rfl⟩

/-- The component of a point of the lower half-plane in the complement of the loop is the lower
half-plane. -/
theorem connectedComponentIn_compl_image_realLoop_of_neg {z : ℂ} (hz : z.im < 0) :
    connectedComponentIn (realLoop '' Icc 0 1)ᶜ (z : OnePoint ℂ) =
      ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im < 0} := by
  rw [compl_image_realLoop_eq_union, union_comm]
  exact connectedComponentIn_union_eq_left isOpen_image_lower isOpen_image_upper
    disjoint_image_upper_lower.symm
    ((convex_halfSpace_im_lt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ⟨z, hz, rfl⟩

/-- The upper half-plane of the sphere is contractible. -/
theorem contractibleSpace_image_upper :
    ContractibleSpace (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 < w.im}) := by
  have := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
    {w : ℂ | 0 < w.im}).symm.contractibleSpace

/-- The lower half-plane of the sphere is contractible. -/
theorem contractibleSpace_image_lower :
    ContractibleSpace (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im < 0}) := by
  have := (convex_halfSpace_im_lt 0).contractibleSpace ⟨-Complex.I, by simp⟩
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage
    {w : ℂ | w.im < 0}).symm.contractibleSpace

end Canon.Models.RiemannSphereOnePoint
