/-
Functions near an edge of a page, and their continuations.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.EdgeExtension
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Functions near an edge

A function near an edge of a page that is real on the edge is continued behind the edge, with
compact support and a small error in an equation with a wall. We also bound functions that depend on
a curve in a strip.

## Main results

* `SeibergWitten.DiscSurface.exists_edgeExtension`: the continuation.
* `SeibergWitten.DiscSurface.exists_forall_norm_comp_le`: functions along a curve.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- **Functions along a curve** in a strip, over a compact set of times. -/
theorem exists_forall_norm_comp_le {δ K ℓ : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    {Γ : ℂ × ℂ → ℂ} (hΓ : ContDiffOn ℝ ∞ Γ ({x | |x.im| < δ} ×ˢ univ)) (hΓ0 : ∀ x, Γ (x, 0) = 0)
    {c : ℂ → ℝ} (hc : ContinuousOn c {x | |x.im| < δ}) (hΓc : ∀ x m, (Γ (x, m)).im = c x * m.im)
    {X m : ℂ → ℂ} {T' : Set ℝ} (hT : IsCompact T') (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K)
    (hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo 0 ℓ})
    (hmK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → ‖m z‖ ≤ K ∧ ‖fderiv ℝ m z‖ ≤ K ∧ |(m z).im| ≤ K * z.re ∧
      (m z ≠ 0 → z.im ∈ T')) :
    ContDiffOn ℝ ∞ (fun z => Γ (X z, m z)) {z | z.re ∈ Ioo 0 ℓ} ∧ ∃ C : ℝ,
      ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → ‖Γ (X z, m z)‖ ≤ C ∧ ‖fderiv ℝ (fun z => Γ (X z, m z)) z‖ ≤ C ∧
        |(Γ (X z, m z)).im| ≤ C * z.re := by
  have hS : IsOpen {z : ℂ | z.re ∈ Ioo 0 ℓ} := isOpen_Ioo.preimage continuous_re
  let O : Set ℂ := {x | |x.im| < δ}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  -- the points of the curve over a compact set of times
  obtain ⟨R, hR⟩ := hT.isBounded.subset_closedBall 0
  let D' : Set ℂ := closedBall (X (ℓ / 2)) (K * (ℓ + R)) ∩ {x | |x.im| ≤ δ / 2}
  have hD' : IsCompact D' :=
    (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) continuous_const)
  have hDO : D' ⊆ O := fun p hp => (show |p.im| ≤ δ / 2 from hp.2).trans_lt (by linarith)
  have hD : IsCompact (D' ×ˢ closedBall (0 : ℂ) K) := hD'.prod (isCompact_closedBall _ _)
  have hDO' := prod_mono hDO (subset_univ (closedBall (0 : ℂ) K))
  obtain ⟨C₁, hC₁⟩ := hD.exists_bound_of_continuousOn (hΓ.continuousOn.mono hDO')
  obtain ⟨C₂, hC₂⟩ := hD.exists_bound_of_continuousOn
    ((hΓ.continuousOn_fderiv_of_isOpen (hO.prod isOpen_univ) (by simp)).mono hDO')
  obtain ⟨C₃, hC₃⟩ := hD'.exists_bound_of_continuousOn (hc.mono hDO)
  have hXO (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : X z ∈ O := (hXK z hz).1.trans_lt (by linarith)
  have hXD (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) (hzT : z.im ∈ T') : X z ∈ D' := by
    have h1 := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt ℓ)
    have h2 := h1.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := X) (C := K)
      (fun x hx => (hX.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp))
      (fun x hx => (hXK x hx).2) (x := ((ℓ / 2 : ℝ) : ℂ)) (y := z) (by simp [hℓ]) hz
    have h3 : ‖z - ((ℓ / 2 : ℝ) : ℂ)‖ ≤ ℓ + R := by
      have h3 : |z.im| ≤ R := by simpa using hR hzT
      refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (by simpa using h3))
      rw [sub_re, ofReal_re]
      exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨mem_closedBall_iff_norm.2 ?_, (hXK z hz).1⟩
    simpa using h2.trans (mul_le_mul_of_nonneg_left h3 hK)
  have hG (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : HasFDerivAt (fun z => Γ (X z, m z))
      ((fderiv ℝ Γ (X z, m z)).comp ((fderiv ℝ X z).prod (fderiv ℝ m z))) z := by
    have h2 := (hΓ.contDiffAt ((hO.prod isOpen_univ).mem_nhds
      (show (X z, m z) ∈ O ×ˢ univ from ⟨hXO z hz, mem_univ _⟩))).differentiableAt (by simp)
    exact h2.hasFDerivAt.comp z (((hX.contDiffAt (hS.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.prodMk ((hm.contDiffAt (hS.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt)
  refine ⟨hΓ.comp (hX.prodMk hm) fun z hz => ⟨hXO z hz, mem_univ _⟩,
    |C₁| + |C₂| * K + |C₃| * K, fun z hz => ?_⟩
  by_cases hzT : z.im ∈ T'
  · have h0 := hXD z hz hzT
    have h1 : (X z, m z) ∈ D' ×ˢ closedBall (0 : ℂ) K :=
      ⟨h0, mem_closedBall_zero_iff.2 (hmK z hz).1⟩
    have h2 : 0 ≤ |C₁| := abs_nonneg _
    have h3 : 0 ≤ |C₂| * K := mul_nonneg (abs_nonneg _) hK
    have h4 : 0 ≤ |C₃| * K := mul_nonneg (abs_nonneg _) hK
    refine ⟨(hC₁ _ h1).trans (by linarith [le_abs_self C₁]), ?_, ?_⟩
    · rw [(hG z hz).fderiv]
      have h5 : ‖(fderiv ℝ X z).prod (fderiv ℝ m z)‖ ≤ K := by
        rw [ContinuousLinearMap.opNorm_prod]
        exact max_le (hXK z hz).2 (hmK z hz).2.1
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul ((hC₂ _ h1).trans
        (le_abs_self _)) h5 (norm_nonneg _) (abs_nonneg _)).trans (by linarith))
    · have h6 := (hC₃ _ h0).trans (le_abs_self _)
      rw [hΓc, abs_mul]
      have h7 := mul_le_mul h6 (hmK z hz).2.2.1 (abs_nonneg _) (abs_nonneg _)
      refine h7.trans ?_
      nlinarith [mul_nonneg h2 hz.1.le, mul_nonneg h3 hz.1.le]
  · have h1 : ∀ᶠ x in 𝓝 z, Γ (X x, m x) = 0 := by
      filter_upwards [hS.mem_nhds hz,
        (hT.isClosed.isOpen_compl.preimage continuous_im).mem_nhds hzT] with x hx hxT
      rw [by_contra fun h => hxT ((hmK x hx).2.2.2 h), hΓ0]
    have h2 : fderiv ℝ (fun z => Γ (X z, m z)) z = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℂ)) h1]
      simp
    have h3 : 0 ≤ |C₁| + |C₂| * K + |C₃| * K := by positivity
    simp only [h1.self_of_nhds, h2, norm_zero, zero_im, abs_zero]
    exact ⟨h3, h3, mul_nonneg h3 hz.1.le⟩

/-- A function behind an edge that is zero near the other edge. -/
private theorem exists_isPlaneTest_of_edge {ℓ x₁ y₀ : ℝ} (hℓ : 0 < ℓ) (hx₁ : y₀ < x₁) {T' : Set ℝ}
    (hT : IsCompact T') {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g {z | z.re < ℓ / 2})
    (hgT : ∀ z : ℂ, z.re < ℓ / 2 → g z ≠ 0 → z.re ∈ Icc x₁ (ℓ / 4) ∧ z.im ∈ T') :
    ∃ g₁ : ℂ → ℂ, IsPlaneTest {z : ℂ | z.re ∈ Ioo y₀ (ℓ / 2)} g₁ ∧ (∀ z, g₁ z ≠ 0 → z.im ∈ T') ∧
      ∀ z : ℂ, z.re < ℓ / 2 → g₁ =ᶠ[𝓝 z] g := by
  let g₁ (z : ℂ) : ℂ := if z.re < ℓ / 2 then g z else 0
  have h1 (z : ℂ) (hz : z.re < ℓ / 2) : g₁ =ᶠ[𝓝 z] g := by
    filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds (show z.re ∈ Iio (ℓ / 2) from hz)]
      with x hx using if_pos hx
  have h2 (z : ℂ) (hz : g₁ z ≠ 0) : z ∈ Icc x₁ (ℓ / 4) ×ℂ T' := by
    have h3 : z.re < ℓ / 2 := by_contra fun h => hz (if_neg h)
    exact hgT z h3 ((h1 z h3).eq_of_nhds ▸ hz)
  have hK : IsCompact (Icc x₁ (ℓ / 4) ×ℂ T') := isCompact_Icc.reProdIm hT
  refine ⟨g₁, ⟨contDiff_iff_contDiffAt.2 fun z => ?_,
    .intro hK fun z hz => by_contra fun h => hz (h2 z h),
    (closure_minimal (fun z hz => h2 z hz) hK.isClosed).trans fun z hz =>
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩⟩, fun z hz => (h2 z hz).2, h1⟩
  rcases lt_or_ge z.re (ℓ / 2) with h5 | h5
  · exact (hg.contDiffAt ((isOpen_Iio.preimage continuous_re).mem_nhds h5)).congr_of_eventuallyEq
      (h1 z h5)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_re).mem_nhds
      (show z.re ∈ Ioi (ℓ / 4) by rw [mem_Ioi]; linarith)] with x hx
    exact by_contra fun h => (h2 x h).1.2.not_gt hx

/-- **A function near an edge** that is real on the edge goes on behind the edge. -/
theorem exists_edgeExtension {K κ ℓ C₀ : ℝ} (hK : 0 < K) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) {T' : Set ℝ}
    (hT : IsCompact T') {G : ℂ → ℂ} (hG : ContDiffOn ℝ ∞ G {z | z.re ∈ Ioo 0 ℓ})
    (hGC : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → (‖G z‖ ≤ C₀ ∧ ‖fderiv ℝ G z‖ ≤ C₀ ∧ |(G z).im| ≤ C₀ * z.re) ∧
      (G z ≠ 0 → z.re ≤ ℓ / 4 ∧ z.im ∈ T')) :
    ∃ C : ℝ, ∃ μ₀ ∈ Ioc 0 (ℓ / 8), ∀ {μ t α τ x₀ x₁ : ℝ} {B : Set ℝ} {m c : ℂ → ℝ}
      {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, 0 < μ → μ ≤ μ₀ → t ∈ Icc 0 (2 * μ) →
      IsWallOperator K κ (ℓ / 2) (2 * μ) τ 1 (-1) {z | z.re < ℓ / 2} B m c A A' Q →
      IsBarrier α (2 * μ) {z | z.re < ℓ / 2} B m x₀ x₁ →
      ∃ g : ℂ → ℂ, IsPlaneTest {z | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)} g ∧
        (∀ z, g z ≠ 0 → z.im ∈ T') ∧
        (∀ z : ℂ, √(2 * μ) ≤ z.re → z.re < ℓ / 2 → g z = G (z + t)) ∧
        let V := {z ∈ {z : ℂ | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)} | z.re < √(2 * μ)}
        IntegrableOn (fun z => ‖g z‖ ^ 2 + ‖planeOperator A A' Q g z‖ ^ 2) V ∧
          ∫ z in V, (‖g z‖ ^ 2 + ‖planeOperator A A' Q g z‖ ^ 2) ≤ C * √μ := by
  obtain ⟨C, r₀, hr₀, h⟩ := exists_extension_behind_edge hK hκ (half_pos hℓ) C₀ hT
  refine ⟨2 * |C|, min (r₀ / 2) (min ((ℓ / 4) ^ 2 / 2) (ℓ / 8)),
    ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩, ?_⟩
  intro μ t α τ x₀ x₁ B m c A A' Q hμ hμ₀ ht hwall hbar
  obtain ⟨h1, h2⟩ := le_min_iff.1 hμ₀
  obtain ⟨h2, h3⟩ := le_min_iff.1 h2
  have h4 : √(2 * μ) ≤ ℓ / 4 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have h5 : 2 * (ℓ / 2) = ℓ := mul_div_cancel₀ _ two_ne_zero
  obtain ⟨g₀, hg₀, hg₀T, hg₀G, hg₀i, hg₀C⟩ := h (r := 2 * μ) (by positivity) (by linarith) ht
    (isOpen_Iio.preimage continuous_re) (fun z hz => hz) hwall hbar (h5 ▸ hG) fun z hz => by
      rw [h5] at hz
      obtain ⟨⟨h6, h7, h8⟩, h9⟩ := hGC z hz
      exact ⟨h6, h7, h8, fun h => (h9 h).2⟩
  have h6 (z : ℂ) (hz : √(2 * μ) ≤ z.re) (hz' : z.re < ℓ / 2) : (z + t).re ∈ Ioo 0 ℓ := by
    have h6 : 0 < √(2 * μ) := by positivity
    simp only [add_re, ofReal_re]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨g, hg, hgT, hgg⟩ := exists_isPlaneTest_of_edge hℓ (x₁ := x₁ - 2 * μ) (y₀ := x₁ - 8 * μ)
    (by linarith) hT hg₀ fun z hz h0 => by
      refine ⟨⟨(hg₀T z h0).2, ?_⟩, (hg₀T z h0).1⟩
      rcases lt_or_ge z.re √(2 * μ) with h7 | h7
      · linarith
      · rw [hg₀G z h7 hz] at h0
        have h8 := ((hGC _ (h6 z h7 hz)).2 h0).1
        simp only [add_re, ofReal_re] at h8
        linarith [ht.1]
  have h7 (z : ℂ) (hz : z.re < √(2 * μ)) : ‖g z‖ ^ 2 + ‖planeOperator A A' Q g z‖ ^ 2 =
      ‖g₀ z‖ ^ 2 + ‖planeOperator A A' Q g₀ z‖ ^ 2 := by
    have h8 := hgg z (by linarith)
    simp only [planeOperator, h8.eq_of_nhds, h8.fderiv_eq]
  have h8 : MeasurableSet {z : ℂ | z.re < √(2 * μ)} :=
    (isOpen_Iio.preimage continuous_re).measurableSet
  have h9 := hg₀i.congr_fun (fun z hz => (h7 z hz).symm) h8
  refine ⟨g, hg, hgT, fun z hz hz' => (hgg z hz').eq_of_nhds.trans (hg₀G z hz hz'),
    h9.mono_set fun z hz => hz.2, ?_⟩
  refine (setIntegral_mono_set h9 (ae_of_all _ fun z => by positivity)
    (Eventually.of_forall fun z hz => hz.2)).trans ?_
  rw [setIntegral_congr_fun h8 h7]
  refine hg₀C.trans ?_
  rw [Real.sqrt_mul zero_le_two]
  have h10 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h11 := mul_le_mul (le_abs_self C) h10 (Real.sqrt_nonneg 2) (abs_nonneg C)
  calc C * (√2 * √μ) = C * √2 * √μ := by ring
    _ ≤ |C| * 2 * √μ := mul_le_mul_of_nonneg_right h11 (Real.sqrt_nonneg _)
    _ = _ := by ring

end SeibergWitten.DiscSurface
