/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Convex combinations in a chart

Two points of a manifold which lie in a small disc of a preferred chart can be joined by the
segment between their images in the chart.  This file studies the point dividing this segment
in a given ratio (`Manifold.chartMix`), and the map obtained from two maps of a normed space
into the manifold by mixing their values in a ratio given by a smooth weight
(`Manifold.mixMap`).  The range of the model is convex, so the construction works at boundary
points as well, and it keeps interior points in the interior.

## Main definitions

* `Manifold.chartMix J q₀ a x y`: the point dividing the segment from `x` to `y` in the ratio
  `a`, in the preferred chart at `q₀`.
* `Manifold.chartDisc J q₀ r`: the points of the domain of the chart whose image lies at distance
  less than `r` from the image of `q₀`.
* `Manifold.modelDerivWithin J f D p`: the differential within `D` of a map from a normed space,
  as a continuous linear map into the model vector space.
* `Manifold.mixMap J q₀ D w f f' v`: the map `f` mixed with `f'` in the ratio `v * w p`, where
  the weight `w` does not vanish on `D`.
* `Manifold.IsMixData J q₀ r D w f f'`: the hypotheses under which the mixed maps are smooth.

## Main results

* `Manifold.contMDiffOn_chartMix`: the mix of two smooth maps is smooth.
* `Manifold.modelDerivWithin_chartMix`, `Manifold.IsMixData.modelDerivWithin_mixMap`: at a point
  where the two maps agree, the differential of the mix is the convex combination of their
  differentials.
* `Manifold.isInteriorPoint_chartMix`: the mix of two interior points is an interior point.
* `Manifold.IsMixData.contMDiffOn_mixMap`: the mixed maps form a smooth family.
* `Manifold.chartMix_prod_fst`, `Manifold.chartMix_prod_snd`: the mix in a thickened manifold
  `S × ℝ` is the mix of the shadows and the convex combination of the heights.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The point dividing the segment from `x` to `y` in the ratio `a`, the segment being read in
the preferred chart at `q₀`. -/
def chartMix (q₀ : M) (a : ℝ) (x y : M) : M :=
  (extChartAt J q₀).symm ((1 - a) • extChartAt J q₀ x + a • extChartAt J q₀ y)

/-- The points of the domain of the preferred chart at `q₀` whose image in the chart lies at
distance less than `r` from the image of `q₀`. -/
def chartDisc (q₀ : M) (r : ℝ) : Set M :=
  (extChartAt J q₀).source ∩ extChartAt J q₀ ⁻¹' Metric.ball (extChartAt J q₀ q₀) r

variable {J}

/-- The discs of a chart are open. -/
theorem isOpen_chartDisc (q₀ : M) (r : ℝ) : IsOpen (chartDisc J q₀ r) :=
  (continuousOn_extChartAt q₀).isOpen_inter_preimage (isOpen_extChartAt_source q₀)
    Metric.isOpen_ball

/-- The centre lies in every disc of positive radius. -/
theorem mem_chartDisc_self (q₀ : M) {r : ℝ} (hr : 0 < r) : q₀ ∈ chartDisc J q₀ r :=
  ⟨mem_extChartAt_source q₀, Metric.mem_ball_self hr⟩

/-- A small ball around the image of the centre meets the range of the model inside the target
of the chart. -/
theorem exists_pos_ball_inter_range_subset_target (q₀ : M) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target :=
  Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin q₀)

/-- The convex combination, in the chart, of the images of two points of a disc lies in the ball
and in the range of the model. -/
theorem combo_mem_ball_inter_range {q₀ : M} {r : ℝ} {x y : M} (hx : x ∈ chartDisc J q₀ r)
    (hy : y ∈ chartDisc J q₀ r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (1 - a) • extChartAt J q₀ x + a • extChartAt J q₀ y ∈
      Metric.ball (extChartAt J q₀ q₀) r ∩ range J :=
  ⟨(convex_ball _ r) hx.2 hy.2 (sub_nonneg.2 ha.2) ha.1 (by ring),
    J.convex_range (extChartAt_target_subset_range q₀ ((extChartAt J q₀).map_source hx.1))
      (extChartAt_target_subset_range q₀ ((extChartAt J q₀).map_source hy.1))
      (sub_nonneg.2 ha.2) ha.1 (by ring)⟩

/-- The image in the chart of a mix of two points of a small disc is the convex combination of
their images. -/
theorem extChartAt_chartMix {q₀ : M} {r : ℝ}
    (hr : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target) {x y : M}
    (hx : x ∈ chartDisc J q₀ r) (hy : y ∈ chartDisc J q₀ r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    extChartAt J q₀ (chartMix J q₀ a x y) =
      (1 - a) • extChartAt J q₀ x + a • extChartAt J q₀ y :=
  (extChartAt J q₀).right_inv (hr (combo_mem_ball_inter_range hx hy ha))

/-- The mix of two points of a small disc lies in the disc. -/
theorem chartMix_mem_chartDisc {q₀ : M} {r : ℝ}
    (hr : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target) {x y : M}
    (hx : x ∈ chartDisc J q₀ r) (hy : y ∈ chartDisc J q₀ r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    chartMix J q₀ a x y ∈ chartDisc J q₀ r := by
  refine ⟨(extChartAt J q₀).map_target (hr (combo_mem_ball_inter_range hx hy ha)), ?_⟩
  rw [mem_preimage, extChartAt_chartMix hr hx hy ha]
  exact (combo_mem_ball_inter_range hx hy ha).1

/-- The mix of a point of the domain of the chart with itself is the point. -/
theorem chartMix_self {q₀ x : M} (hx : x ∈ (extChartAt J q₀).source) (a : ℝ) :
    chartMix J q₀ a x x = x := by
  have h : (1 - a) • extChartAt J q₀ x + a • extChartAt J q₀ x = extChartAt J q₀ x := by
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [chartMix, h, (extChartAt J q₀).left_inv hx]

/-- The mix in the ratio `0` is the first point. -/
theorem chartMix_zero {q₀ x : M} (hx : x ∈ (extChartAt J q₀).source) (y : M) :
    chartMix J q₀ 0 x y = x := by
  rw [chartMix, sub_zero, one_smul, zero_smul, add_zero, (extChartAt J q₀).left_inv hx]

/-- The mix in the ratio `1` is the second point. -/
theorem chartMix_one {q₀ y : M} (hy : y ∈ (extChartAt J q₀).source) (x : M) :
    chartMix J q₀ 1 x y = y := by
  rw [chartMix, sub_self, zero_smul, one_smul, zero_add, (extChartAt J q₀).left_inv hy]

variable [IsManifold J ∞ M]

/-- A point of the domain of the preferred chart at `q₀` is an interior point exactly when its
image in the chart is an interior point of the range of the model. -/
theorem isInteriorPoint_iff_extChartAt {q₀ x : M} (hx : x ∈ (extChartAt J q₀).source) :
    J.IsInteriorPoint x ↔ extChartAt J q₀ x ∈ interior (range J) := by
  rw [extChartAt_source] at hx
  rw [J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H q₀) hx]
  exact ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h,
    fun h => (chartAt H q₀).mem_interior_extend_target ((chartAt H q₀).map_source hx) h⟩

/-- The mix of two interior points of a small disc is an interior point. -/
theorem isInteriorPoint_chartMix {q₀ : M} {r : ℝ}
    (hr : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target) {x y : M}
    (hx : x ∈ chartDisc J q₀ r) (hy : y ∈ chartDisc J q₀ r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hxi : J.IsInteriorPoint x) (hyi : J.IsInteriorPoint y) :
    J.IsInteriorPoint (chartMix J q₀ a x y) := by
  rw [isInteriorPoint_iff_extChartAt (chartMix_mem_chartDisc hr hx hy ha).1,
    extChartAt_chartMix hr hx hy ha]
  exact J.convex_range.interior ((isInteriorPoint_iff_extChartAt hx.1).1 hxi)
    ((isInteriorPoint_iff_extChartAt hy.1).1 hyi) (sub_nonneg.2 ha.2) ha.1 (by ring)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- **Smoothness of the mix.**  The mix, in a ratio depending smoothly on a parameter and with
values in `[0, 1]`, of two maps which are smooth on a set and take their values in a small disc
of the chart is smooth on the set. -/
theorem contMDiffOn_chartMix {q₀ : M} {r : ℝ}
    (hr : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target)
    {D : Set E₁} {a : E₁ → ℝ} {f f' : E₁ → M} (ha : ContDiffOn ℝ ∞ a D)
    (ha01 : ∀ p ∈ D, a p ∈ Icc (0 : ℝ) 1) (hf : ContMDiffOn 𝓘(ℝ, E₁) J ∞ f D)
    (hf' : ContMDiffOn 𝓘(ℝ, E₁) J ∞ f' D) (hfD : ∀ p ∈ D, f p ∈ chartDisc J q₀ r)
    (hfD' : ∀ p ∈ D, f' p ∈ chartDisc J q₀ r) :
    ContMDiffOn 𝓘(ℝ, E₁) J ∞ (fun p => chartMix J q₀ (a p) (f p) (f' p)) D := by
  have hχ : ContMDiffOn J 𝓘(ℝ, E) ∞ (extChartAt J q₀) (chartAt H q₀).source :=
    contMDiffOn_extChartAt
  have h1 : ContDiffOn ℝ ∞ (fun p => extChartAt J q₀ (f p)) D :=
    contMDiffOn_iff_contDiffOn.1 (hχ.comp hf fun p hp => by
      have := (hfD p hp).1
      rwa [extChartAt_source] at this)
  have h2 : ContDiffOn ℝ ∞ (fun p => extChartAt J q₀ (f' p)) D :=
    contMDiffOn_iff_contDiffOn.1 (hχ.comp hf' fun p hp => by
      have := (hfD' p hp).1
      rwa [extChartAt_source] at this)
  have h3 : ContDiffOn ℝ ∞
      (fun p => (1 - a p) • extChartAt J q₀ (f p) + a p • extChartAt J q₀ (f' p)) D :=
    ((contDiffOn_const.sub ha).smul h1).add (ha.smul h2)
  exact (contMDiffOn_extChartAt_symm q₀).comp (contMDiffOn_iff_contDiffOn.2 h3) fun p hp =>
    hr (combo_mem_ball_inter_range (hfD p hp) (hfD' p hp) (ha01 p hp))

variable (J) in
/-- The differential within `D`, at `p`, of a map from a normed space to a manifold, as a
continuous linear map into the model vector space. -/
def modelDerivWithin (f : E₁ → M) (D : Set E₁) (p : E₁) : E₁ →L[ℝ] E :=
  mfderivWithin 𝓘(ℝ, E₁) J f D p

/-- The differential of a preferred chart is injective at the points of its domain. -/
theorem injective_mfderiv_extChartAt {q₀ x : M} (hx : x ∈ (extChartAt J q₀).source) :
    Function.Injective (mfderiv J 𝓘(ℝ, E) (extChartAt J q₀) x) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := J) hx
  rw [← hL]
  exact L.injective

/-- **Differential of a mix.**  At a point where two maps agree, the differential of a map
which is near the point their mix in a chart, in a ratio with values in `[0, 1]`, is the convex
combination of the differentials of the two maps in the ratio at the point. -/
theorem modelDerivWithin_chartMix {q₀ : M} {r : ℝ}
    (hr : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target)
    {D : Set E₁} {p : E₁} (hD : UniqueDiffWithinAt ℝ D p) (hp : p ∈ D)
    {a : E₁ → ℝ} {f f' F : E₁ → M}
    (ha : DifferentiableWithinAt ℝ a D p) (ha01 : ∀ᶠ p' in 𝓝[D] p, a p' ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E₁) J f D p)
    (hf' : MDifferentiableWithinAt 𝓘(ℝ, E₁) J f' D p)
    (hfD : ∀ᶠ p' in 𝓝[D] p, f p' ∈ chartDisc J q₀ r)
    (hfD' : ∀ᶠ p' in 𝓝[D] p, f' p' ∈ chartDisc J q₀ r) (hff' : f p = f' p)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, E₁) J F D p)
    (hFeq : ∀ᶠ p' in 𝓝[D] p, F p' = chartMix J q₀ (a p') (f p') (f' p')) :
    modelDerivWithin J F D p =
      (1 - a p) • modelDerivWithin J f D p + a p • modelDerivWithin J f' D p := by
  have hfp : f p ∈ chartDisc J q₀ r := hfD.self_of_nhdsWithin hp
  have hfp' : f' p ∈ chartDisc J q₀ r := hfD'.self_of_nhdsWithin hp
  have hFp : F p = f p := by
    rw [hFeq.self_of_nhdsWithin hp, ← hff', chartMix_self hfp.1]
  have hsrc : ∀ {x : M}, x ∈ (extChartAt J q₀).source → x ∈ (chartAt H q₀).source := by
    intro x hx
    rwa [extChartAt_source] at hx
  -- the differential of the chart, as a linear map of the model vector space
  set Λ : M → E →L[ℝ] E := fun x => mfderiv J 𝓘(ℝ, E) (extChartAt J q₀) x with hΛ
  -- the three maps read in the chart
  have h1 : HasFDerivWithinAt (fun p' => extChartAt J q₀ (f p'))
      ((Λ (f p)).comp (modelDerivWithin J f D p)) D p :=
    ((mdifferentiableAt_extChartAt (hsrc hfp.1)).hasMFDerivAt.comp_hasMFDerivWithinAt p
      hf.hasMFDerivWithinAt).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun p' => extChartAt J q₀ (f' p'))
      ((Λ (f' p)).comp (modelDerivWithin J f' D p)) D p :=
    ((mdifferentiableAt_extChartAt (hsrc hfp'.1)).hasMFDerivAt.comp_hasMFDerivWithinAt p
      hf'.hasMFDerivWithinAt).hasFDerivWithinAt
  have h3 : HasFDerivWithinAt (fun p' => extChartAt J q₀ (F p'))
      ((Λ (F p)).comp (modelDerivWithin J F D p)) D p :=
    ((mdifferentiableAt_extChartAt (hsrc (hFp ▸ hfp.1))).hasMFDerivAt.comp_hasMFDerivWithinAt p
      hF.hasMFDerivWithinAt).hasFDerivWithinAt
  have h4 := (((hasFDerivWithinAt_const (1 : ℝ) p D).sub ha.hasFDerivWithinAt).smul h1).add
    (ha.hasFDerivWithinAt.smul h2)
  have h5 : (fun p' => extChartAt J q₀ (F p')) =ᶠ[𝓝[D] p]
      fun p' => (1 - a p') • extChartAt J q₀ (f p') + a p' • extChartAt J q₀ (f' p') := by
    filter_upwards [hFeq, hfD, hfD', ha01] with p' e1 e2 e3 e4
    rw [e1, extChartAt_chartMix hr e2 e3 e4]
  have h6 := hD.eq h3 (h4.congr_of_eventuallyEq h5 (h5.self_of_nhdsWithin hp))
  rw [hFp, ← hff'] at h6
  have hinj : Function.Injective (Λ (f p)) := injective_mfderiv_extChartAt hfp.1
  ext v
  apply hinj
  have h7 := DFunLike.congr_fun h6 v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.sub_apply, sub_apply, zero_apply] at h7
  rw [h7]
  simp only [add_apply, smul_apply, map_add, map_smul]
  module

/-! ### Mixing two maps near a set where they take their values in one chart -/

open Classical in
variable (J) in
/-- The map `f` mixed with the map `f'` in the preferred chart at `q₀`, in the ratio
`v * w p` at the parameter `p`, at the parameters of `D` where the weight `w` does not vanish;
elsewhere it is `f`. -/
def mixMap (q₀ : M) (D : Set E₁) (w : E₁ → ℝ) (f f' : E₁ → M) (v : ℝ) (p : E₁) : M :=
  if p ∈ D ∧ w p ≠ 0 then chartMix J q₀ (v * w p) (f p) (f' p) else f p

variable (J) in
/-- The data for mixing the map `f` with the map `f'` in the preferred chart at `q₀`: a small
disc of the chart, a smooth weight `w` with values in `[0, 1]`, and two maps, smooth on `D`,
which send the points of `D` in a closed set containing the support of the weight into the
disc. -/
structure IsMixData (q₀ : M) (r : ℝ) (D : Set E₁) (w : E₁ → ℝ) (f f' : E₁ → M) : Prop where
  /-- The disc is small. -/
  subset_target : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target
  /-- The weight is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- The weight takes its values in `[0, 1]`. -/
  mem_Icc : ∀ p, w p ∈ Icc (0 : ℝ) 1
  /-- The first map is smooth. -/
  contMDiffOn_left : ContMDiffOn 𝓘(ℝ, E₁) J ∞ f D
  /-- The second map is smooth. -/
  contMDiffOn_right : ContMDiffOn 𝓘(ℝ, E₁) J ∞ f' D
  /-- Where the weight does not vanish, and near there, the two maps take their values in the
  disc. -/
  exists_isClosed : ∃ Z : Set E₁, IsClosed Z ∧ (∀ p, w p ≠ 0 → p ∈ Z) ∧
    ∀ p ∈ Z ∩ D, f p ∈ chartDisc J q₀ r ∧ f' p ∈ chartDisc J q₀ r

namespace IsMixData

variable {q₀ : M} {r : ℝ} {D : Set E₁} {w : E₁ → ℝ} {f f' : E₁ → M}

omit [IsManifold J ∞ M] in
/-- Where the weight does not vanish the two maps take their values in the disc. -/
theorem mem_chartDisc (h : IsMixData J q₀ r D w f f') {p : E₁} (hp : p ∈ D) (hw : w p ≠ 0) :
    f p ∈ chartDisc J q₀ r ∧ f' p ∈ chartDisc J q₀ r := by
  obtain ⟨Z, -, hwZ, hZD⟩ := h.exists_isClosed
  exact hZD p ⟨hwZ p hw, hp⟩

omit [IsManifold J ∞ M] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] in
/-- The mixed map is the mix of the two maps wherever the first map takes its value in the
domain of the chart. -/
theorem mixMap_eq_chartMix {p : E₁} (hp : p ∈ D) (hf : f p ∈ (extChartAt J q₀).source)
    (v : ℝ) :
    mixMap J q₀ D w f f' v p = chartMix J q₀ (v * w p) (f p) (f' p) := by
  unfold mixMap
  split_ifs with hc
  · rfl
  · have hw : w p = 0 := by
      by_contra hw
      exact hc ⟨hp, hw⟩
    rw [hw, mul_zero, chartMix_zero hf]

omit [IsManifold J ∞ M] in
/-- Where the two maps agree, the mixed map agrees with them. -/
theorem mixMap_of_eq (h : IsMixData J q₀ r D w f f') {p : E₁} (hp : f p = f' p) (v : ℝ) :
    mixMap J q₀ D w f f' v p = f p := by
  unfold mixMap
  split_ifs with hc
  · rw [← hp, chartMix_self (h.mem_chartDisc hc.1 hc.2).1.1]
  · rfl

omit [IsManifold J ∞ M] in
/-- Mixed in the ratio `0`, the first map is not changed. -/
theorem mixMap_zero (h : IsMixData J q₀ r D w f f') (p : E₁) :
    mixMap J q₀ D w f f' 0 p = f p := by
  unfold mixMap
  split_ifs with hc
  · rw [zero_mul, chartMix_zero (h.mem_chartDisc hc.1 hc.2).1.1]
  · rfl

omit [IsManifold J ∞ M] in
/-- Mixed in the ratio `1`, the map is the second map where the weight is `1`. -/
theorem mixMap_one (h : IsMixData J q₀ r D w f f') {p : E₁} (hp : p ∈ D) (hw : w p = 1) :
    mixMap J q₀ D w f f' 1 p = f' p := by
  have hw0 : w p ≠ 0 := by
    rw [hw]
    exact one_ne_zero
  unfold mixMap
  rw [if_pos ⟨hp, hw0⟩, hw, mul_one, chartMix_one (h.mem_chartDisc hp hw0).2.1]

/-- The mix of two interior points is an interior point. -/
theorem isInteriorPoint_mixMap (h : IsMixData J q₀ r D w f f') {p : E₁}
    (hf : J.IsInteriorPoint (f p)) (hf' : J.IsInteriorPoint (f' p)) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : J.IsInteriorPoint (mixMap J q₀ D w f f' v p) := by
  unfold mixMap
  split_ifs with hc
  · obtain ⟨h1, h2⟩ := h.mem_chartDisc hc.1 hc.2
    exact isInteriorPoint_chartMix h.subset_target h1 h2
      ⟨mul_nonneg hv.1 (h.mem_Icc p).1, mul_le_one₀ hv.2 (h.mem_Icc p).1 (h.mem_Icc p).2⟩ hf hf'
  · exact hf

omit [IsManifold J ∞ M] in
/-- Near a point of `D` of the closed set of the data the two maps take their values in the
disc. -/
theorem eventually_mem_chartDisc (h : IsMixData J q₀ r D w f f') {Z : Set E₁}
    (hZD : ∀ p ∈ Z ∩ D, f p ∈ chartDisc J q₀ r ∧ f' p ∈ chartDisc J q₀ r) {p : E₁}
    (hp : p ∈ D) (hpZ : p ∈ Z) :
    ∀ᶠ p' in 𝓝[D] p, f p' ∈ chartDisc J q₀ r ∧ f' p' ∈ chartDisc J q₀ r := by
  have h1 : ∀ᶠ p' in 𝓝[D] p, f p' ∈ chartDisc J q₀ r :=
    (h.contMDiffOn_left.continuousOn p hp).preimage_mem_nhdsWithin
      ((isOpen_chartDisc q₀ r).mem_nhds (hZD p ⟨hpZ, hp⟩).1)
  have h2 : ∀ᶠ p' in 𝓝[D] p, f' p' ∈ chartDisc J q₀ r :=
    (h.contMDiffOn_right.continuousOn p hp).preimage_mem_nhdsWithin
      ((isOpen_chartDisc q₀ r).mem_nhds (hZD p ⟨hpZ, hp⟩).2)
  exact h1.and h2

/-- **The mixed maps form a smooth family.**  For a smooth function `θ` of the time with values
in `[0, 1]`, the maps mixed in the ratio `θ u` are jointly smooth in the time `u` and the
parameter, on `D`. -/
theorem contMDiffOn_mixMap (h : IsMixData J q₀ r D w f f') {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ01 : ∀ u, θ u ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × E₁) J ∞ (fun q : ℝ × E₁ => mixMap J q₀ D w f f' (θ q.1) q.2)
      (univ ×ˢ D) := by
  obtain ⟨Z, hZ, hwZ, hZD⟩ := h.exists_isClosed
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E₁) ∞ (Prod.snd : ℝ × E₁ → E₁) :=
    contDiff_snd.contMDiff
  rintro q ⟨-, hq⟩
  by_cases hqZ : q.2 ∈ Z
  · obtain ⟨N, hN, hqN, hND⟩ := mem_nhdsWithin.1 (h.eventually_mem_chartDisc hZD hq hqZ)
    have hmaps : MapsTo (Prod.snd : ℝ × E₁ → E₁) (univ ×ˢ (N ∩ D)) D := fun q' hq' => hq'.2.2
    have hmix : ContMDiffOn 𝓘(ℝ, ℝ × E₁) J ∞
        (fun q : ℝ × E₁ => chartMix J q₀ (θ q.1 * w q.2) (f q.2) (f' q.2))
        (univ ×ˢ (N ∩ D)) :=
      contMDiffOn_chartMix h.subset_target
        (((hθ.comp contDiff_fst).mul (h.contDiff.comp contDiff_snd)).contDiffOn)
        (fun q' _ => ⟨mul_nonneg (hθ01 _).1 (h.mem_Icc _).1,
          mul_le_one₀ (hθ01 _).2 (h.mem_Icc _).1 (h.mem_Icc _).2⟩)
        (h.contMDiffOn_left.comp hsnd.contMDiffOn hmaps)
        (h.contMDiffOn_right.comp hsnd.contMDiffOn hmaps)
        (fun q' hq' => (hND hq'.2).1) (fun q' hq' => (hND hq'.2).2)
    have hmem : univ ×ˢ (N ∩ D) ∈ 𝓝[univ ×ˢ D] q := by
      have h1 : (univ : Set ℝ) ×ˢ N ∈ 𝓝 q :=
        (isOpen_univ.prod hN).mem_nhds ⟨mem_univ _, hqN⟩
      have h2 : (univ : Set ℝ) ×ˢ N ∩ univ ×ˢ D ⊆ univ ×ˢ (N ∩ D) := fun q' hq' =>
        ⟨mem_univ _, hq'.1.2, hq'.2.2⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ h1) (by rwa [inter_comm])
    refine ((hmix q ⟨mem_univ _, hqN, hq⟩).congr (fun q' hq' => ?_) ?_).mono_of_mem_nhdsWithin
      hmem
    · exact mixMap_eq_chartMix hq'.2.2 (hND hq'.2).1.1 _
    · exact mixMap_eq_chartMix hq (hND ⟨hqN, hq⟩).1.1 _
  · have hmem : univ ×ˢ (Zᶜ ∩ D) ∈ 𝓝[univ ×ˢ D] q := by
      have h1 : (univ : Set ℝ) ×ˢ Zᶜ ∈ 𝓝 q :=
        (isOpen_univ.prod hZ.isOpen_compl).mem_nhds ⟨mem_univ _, hqZ⟩
      have h2 : (univ : Set ℝ) ×ˢ Zᶜ ∩ univ ×ˢ D ⊆ univ ×ˢ (Zᶜ ∩ D) := fun q' hq' =>
        ⟨mem_univ _, hq'.1.2, hq'.2.2⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ h1) (by rwa [inter_comm])
    have hfs : ContMDiffOn 𝓘(ℝ, ℝ × E₁) J ∞ (fun q : ℝ × E₁ => f q.2) (univ ×ˢ (Zᶜ ∩ D)) :=
      h.contMDiffOn_left.comp hsnd.contMDiffOn fun q' hq' => hq'.2.2
    have hout : ∀ q' : ℝ × E₁, q'.2 ∉ Z → mixMap J q₀ D w f f' (θ q'.1) q'.2 = f q'.2 := by
      intro q' hq'
      unfold mixMap
      rw [if_neg fun hc => hq' (hwZ _ hc.2)]
    exact ((hfs q ⟨mem_univ _, hqZ, hq⟩).congr (fun q' hq' => hout q' hq'.2.1)
      (hout q hqZ)).mono_of_mem_nhdsWithin hmem

/-- Each mixed map is smooth on `D`. -/
theorem contMDiffOn_mixMap_const (h : IsMixData J q₀ r D w f f') {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : ContMDiffOn 𝓘(ℝ, E₁) J ∞ (mixMap J q₀ D w f f' v) D := by
  have h1 := h.contMDiffOn_mixMap (θ := fun _ => v) contDiff_const fun _ => hv
  have h2 : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, ℝ × E₁) ∞ fun p : E₁ => ((0 : ℝ), p) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact h1.comp h2.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩

/-- **The differential of a mixed map** at a point where the two maps agree is the convex
combination of their differentials, in the ratio of the mix at the point. -/
theorem modelDerivWithin_mixMap (h : IsMixData J q₀ r D w f f') {p : E₁} (hp : p ∈ D)
    (hD : UniqueDiffWithinAt ℝ D p) (hff' : f p = f' p) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    modelDerivWithin J (mixMap J q₀ D w f f' v) D p =
      (1 - v * w p) • modelDerivWithin J f D p + (v * w p) • modelDerivWithin J f' D p := by
  obtain ⟨Z, hZ, hwZ, hZD⟩ := h.exists_isClosed
  by_cases hpZ : p ∈ Z
  · have hev := h.eventually_mem_chartDisc hZD hp hpZ
    exact modelDerivWithin_chartMix h.subset_target hD hp (a := fun p' => v * w p')
      (((h.contDiff.differentiable (by simp)).differentiableAt.const_mul v).differentiableWithinAt)
      (Filter.Eventually.of_forall fun p' => ⟨mul_nonneg hv.1 (h.mem_Icc _).1,
        mul_le_one₀ hv.2 (h.mem_Icc _).1 (h.mem_Icc _).2⟩)
      (h.contMDiffOn_left.mdifferentiableOn (by simp) p hp)
      (h.contMDiffOn_right.mdifferentiableOn (by simp) p hp)
      (hev.mono fun _ h' => h'.1) (hev.mono fun _ h' => h'.2) hff'
      ((h.contMDiffOn_mixMap_const hv).mdifferentiableOn (by simp) p hp)
      (by
        filter_upwards [hev, self_mem_nhdsWithin] with p' h1 h2
        exact mixMap_eq_chartMix h2 h1.1.1 v)
  · have hw : w p = 0 := by
      by_contra hw
      exact hpZ (hwZ p hw)
    have hev : mixMap J q₀ D w f f' v =ᶠ[𝓝[D] p] f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hZ.isOpen_compl.mem_nhds hpZ)] with p' hp'
      unfold mixMap
      rw [if_neg fun hc => hp' (hwZ _ hc.2)]
    have h1 : modelDerivWithin J (mixMap J q₀ D w f f' v) D p = modelDerivWithin J f D p :=
      hev.mfderivWithin_eq (h.mixMap_of_eq hff' v)
    rw [h1, hw, mul_zero, sub_zero, one_smul, zero_smul, add_zero]

end IsMixData

omit [IsManifold J ∞ M] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] in
/-- The mixed map is invariant under a change of the parameters which leaves the data
invariant. -/
theorem mixMap_comp_eq {q₀ : M} {D : Set E₁} {w : E₁ → ℝ} {f f' : E₁ → M} {τ : E₁ → E₁}
    (hD : ∀ p, τ p ∈ D ↔ p ∈ D) (hw : ∀ p, w (τ p) = w p) (hf : ∀ p, f (τ p) = f p)
    (hf' : ∀ p, f' (τ p) = f' p) (v : ℝ) (p : E₁) :
    mixMap J q₀ D w f f' v (τ p) = mixMap J q₀ D w f f' v p := by
  classical
  unfold mixMap
  rw [hw, hf, hf']
  exact if_congr (by rw [hD]) rfl rfl

section Product

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {I : ModelWithCorners ℝ E H}

/-- The height of a mix of two points of a thickened manifold is the convex combination of
their heights. -/
theorem chartMix_prod_snd (q₀ : S × ℝ) (a : ℝ) (x y : S × ℝ) :
    (chartMix (I.prod 𝓘(ℝ, ℝ)) q₀ a x y).2 = (1 - a) * x.2 + a * y.2 := by
  unfold chartMix
  rw [extChartAt_prod, extChartAt_model_space_eq_id]
  simp only [PartialEquiv.prod_coe, PartialEquiv.prod_symm, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Prod.smul_mk, Prod.mk_add_mk, id, smul_eq_mul]

/-- The shadow of a mix of two points of a thickened manifold is the mix of their shadows. -/
theorem chartMix_prod_fst (q₀ : S × ℝ) (a : ℝ) (x y : S × ℝ) :
    (chartMix (I.prod 𝓘(ℝ, ℝ)) q₀ a x y).1 = chartMix I q₀.1 a x.1 y.1 := by
  unfold chartMix
  rw [extChartAt_prod, extChartAt_model_space_eq_id]
  simp only [PartialEquiv.prod_coe, PartialEquiv.prod_symm, PartialEquiv.refl_coe,
    Prod.smul_mk, Prod.mk_add_mk]

/-- The shadows of the points of the domain of a preferred chart of a thickened manifold lie in
the domain of the preferred chart at the shadow of its centre. -/
theorem fst_mem_extChartAt_source {q₀ x : S × ℝ}
    (hx : x ∈ (extChartAt (I.prod 𝓘(ℝ, ℝ)) q₀).source) : x.1 ∈ (extChartAt I q₀.1).source := by
  rw [extChartAt_prod, PartialEquiv.prod_source] at hx
  exact hx.1

variable {q₀ : S × ℝ} {r : ℝ} {D : Set E₁} {w : E₁ → ℝ} {f f' : E₁ → S × ℝ}

omit [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] in
/-- The height of a mixed map of a thickened manifold, on `D`, is the convex combination of the
heights of the two maps. -/
theorem mixMap_snd {p : E₁} (hp : p ∈ D) (v : ℝ) :
    (mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ D w f f' v p).2 =
      (1 - v * w p) * (f p).2 + v * w p * (f' p).2 := by
  unfold mixMap
  split_ifs with hc
  · exact chartMix_prod_snd q₀ _ _ _
  · have hw : w p = 0 := by
      by_contra hw
      exact hc ⟨hp, hw⟩
    rw [hw]
    ring

/-- Where the two maps have the same shadow, the mixed map has this shadow. -/
theorem IsMixData.mixMap_fst_of_eq (h : IsMixData (I.prod 𝓘(ℝ, ℝ)) q₀ r D w f f') {p : E₁}
    (hp : (f p).1 = (f' p).1) (v : ℝ) :
    (mixMap (I.prod 𝓘(ℝ, ℝ)) q₀ D w f f' v p).1 = (f p).1 := by
  unfold mixMap
  split_ifs with hc
  · rw [chartMix_prod_fst, ← hp,
      chartMix_self (fst_mem_extChartAt_source (h.mem_chartDisc hc.1 hc.2).1.1)]
  · rfl

end Product

end Manifold
