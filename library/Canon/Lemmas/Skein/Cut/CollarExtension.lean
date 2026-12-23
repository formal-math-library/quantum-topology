/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extension of an immersed rectangle across its end, inside a strip

Let `θ` be a smooth map of the rectangle `[0, 1] × [-1, 1]` into the strip `ℝ × [-1, 1]`, with
injective differential, which sends the long edges `s = ± 1` of the rectangle to the edges of the
strip, and whose end curve `s ↦ θ (0, s)` meets the edges of the strip only in its end points.
Then `θ` extends across its end `t = 0` to a local diffeomorphism of strips: the extension `q`,
with `q (-t, s) = θ (t, s)`, maps a rectangle `[-η, η] × [-1, 1]` into the strip, the lines
`s = ± 1` to the edges, has injective differential there, and is open into the strip.

The extension is the one of Seeley, corrected by a function which is affine in `s`, so that the
lines `s = ± 1` stay on the edges of the strip.  All the properties follow from those on the
segment `{0} × [-1, 1]`: at a point of a line `s = ± 1` the derivative of the second coordinate
along the line vanishes, so its derivative across the line does not, and it has the sign for
which the points of the rectangle near the line go into the strip.

## Main results

* `Skein.exists_collar_of_segment`: a smooth map of the plane which sends the lines `s = ± 1`
  to the edges of the strip, and which on the segment `{0} × [-1, 1]` has injective differential
  and values in the strip, off the edges for `|s| < 1`, is a local diffeomorphism of strips on a
  rectangle `[-η, η] × [-1, 1]`.
* `Skein.exists_collar_extension`: the extension of an immersed rectangle across its end.
-/

open scoped ContDiff Topology
open Set Function

namespace Skein

/-! ### Squares and rectangles in neighbourhoods -/

/-- A neighbourhood of a point of the plane contains a closed square around the point. -/
theorem exists_forall_abs_sub_le_mem_of_mem_nhds {A : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hA : A ∈ 𝓝 p) :
    ∃ δ > 0, ∀ y s : ℝ, |y - p.1| ≤ δ → |s - p.2| ≤ δ → (y, s) ∈ A := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hA
  refine ⟨ε / 2, half_pos hε, fun y s hy hs => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (max_le hy hs).trans_lt (half_lt_self hε)

/-- An open set of the plane which contains the segment `{0} × [a, b]` contains a rectangle
`[-η, η] × [a, b]`. -/
theorem exists_Icc_prod_Icc_subset_of_isOpen {O : Set (ℝ × ℝ)} (hO : IsOpen O) {a b : ℝ}
    (h : ∀ s ∈ Icc a b, ((0 : ℝ), s) ∈ O) : ∃ η > 0, Icc (-η) η ×ˢ Icc a b ⊆ O := by
  have hsub : ({0} : Set ℝ) ×ˢ Icc a b ⊆ O := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    have hy0 : y = 0 := hy
    rw [hy0]
    exact h s hs
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hO hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨ε / 2, half_pos hε, fun p hp => huv ⟨hball ?_, hv hp.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact (abs_le.2 hp.1).trans_lt (half_lt_self hε)

/-- A continuous real function whose absolute value is `1` on an interval has the same value at
the two ends of the interval. -/
theorem eq_of_continuous_of_forall_abs_eq_one {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, |φ t| = 1) : φ b = φ a := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ uIcc (φ a) (φ b) := by
    rcases (abs_eq zero_le_one).1 (h a left_mem_uIcc) with ha | ha <;>
      rcases (abs_eq zero_le_one).1 (h b right_mem_uIcc) with hb | hb
    · exact absurd (hb.trans ha.symm) hne
    · rw [ha, hb, mem_uIcc]
      norm_num
    · rw [ha, hb, mem_uIcc]
      norm_num
    · exact absurd (hb.trans ha.symm) hne
  obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hφ.continuousOn h0
  have h1 := h t ht
  rw [ht0, abs_zero] at h1
  exact zero_ne_one h1

/-- An injective linear map of the plane which sends the first basis vector to a horizontal
vector sends the second basis vector to a vector which is not horizontal. -/
theorem snd_apply_ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Injective L)
    (h : (L (1, 0)).2 = 0) : (L (0, 1)).2 ≠ 0 := by
  intro h'
  have hdec : (((L (0, 1)).1, -(L (1, 0)).1) : ℝ × ℝ) =
      (L (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) + (-(L (1, 0)).1) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have e : L ((L (0, 1)).1, -(L (1, 0)).1) = 0 := by
    rw [hdec, map_add, map_smul, map_smul]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, h, h', mul_zero,
        add_zero]
  have h1 := hL (e.trans (map_zero L).symm)
  have h2 : (L (1, 0)).1 = 0 := by
    have := congrArg Prod.snd h1
    simpa using this
  have h3 : L (1, 0) = 0 := Prod.ext h2 h
  have h4 := congrArg Prod.fst (hL (h3.trans (map_zero L).symm))
  simp at h4

/-! ### The second coordinate of a smooth map of the plane along the lines -/

section Lines

variable {q : ℝ × ℝ → ℝ × ℝ}

/-- The derivative of the second coordinate of a smooth map of the plane along a vertical
line. -/
theorem hasDerivAt_snd_comp_mk_left (hq : ContDiff ℝ ∞ q) (y s : ℝ) :
    HasDerivAt (fun s' => (q (y, s')).2) (fderiv ℝ q (y, s) (0, 1)).2 s := by
  have h1 : HasDerivAt (fun s' : ℝ => (y, s')) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have h2 : HasFDerivAt (fun p => (q p).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ q (y, s))) (y, s) :=
    ((hq.differentiable (by simp)).differentiableAt.hasFDerivAt).snd
  exact h2.comp_hasDerivAt s h1

/-- The derivative of the second coordinate of a smooth map of the plane along a horizontal
line. -/
theorem hasDerivAt_snd_comp_mk_right (hq : ContDiff ℝ ∞ q) (y s : ℝ) :
    HasDerivAt (fun y' => (q (y', s)).2) (fderiv ℝ q (y, s) (1, 0)).2 y := by
  have h1 : HasDerivAt (fun y' : ℝ => (y', s)) ((1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  have h2 : HasFDerivAt (fun p => (q p).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ q (y, s))) (y, s) :=
    ((hq.differentiable (by simp)).differentiableAt.hasFDerivAt).snd
  exact h2.comp_hasDerivAt y h1

/-- The second coordinate of the derivative of a smooth map of the plane in a fixed direction is
continuous. -/
theorem continuous_snd_fderiv_apply (hq : ContDiff ℝ ∞ q) (v : ℝ × ℝ) :
    Continuous fun p => (fderiv ℝ q p v).2 :=
  continuous_snd.comp ((hq.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- The mean value theorem for the second coordinate of a smooth map of the plane along a
vertical segment. -/
theorem exists_snd_sub_snd_eq_mul (hq : ContDiff ℝ ∞ q) (y a b : ℝ) :
    ∃ ξ ∈ uIcc a b, (q (y, b)).2 - (q (y, a)).2 = (fderiv ℝ q (y, ξ) (0, 1)).2 * (b - a) := by
  have key : ∀ a b : ℝ, a < b → ∃ ξ ∈ Icc a b,
      (q (y, b)).2 - (q (y, a)).2 = (fderiv ℝ q (y, ξ) (0, 1)).2 * (b - a) := by
    intro a b hab
    obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun s => (q (y, s)).2)
      (fun s => (fderiv ℝ q (y, s) (0, 1)).2) hab
      (fun s _ => (hasDerivAt_snd_comp_mk_left hq y s).continuousAt.continuousWithinAt)
      fun s _ => hasDerivAt_snd_comp_mk_left hq y s
    refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
    rw [h, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
  rcases lt_trichotomy a b with hab | rfl | hab
  · obtain ⟨ξ, hξ, h⟩ := key a b hab
    exact ⟨ξ, by rwa [uIcc_of_le hab.le], h⟩
  · exact ⟨a, left_mem_uIcc, by simp⟩
  · obtain ⟨ξ, hξ, h⟩ := key b a hab
    refine ⟨ξ, by rwa [uIcc_of_ge hab.le], ?_⟩
    rw [show b - a = -(a - b) by ring, mul_neg, ← h]
    ring

/-- The image of a neighbourhood of a point at which the differential of a smooth map of the
plane is injective is a neighbourhood of the image of the point. -/
theorem image_mem_nhds_of_injective_fderiv (hq : ContDiff ℝ ∞ q) {p : ℝ × ℝ}
    (hinj : Injective (fderiv ℝ q p)) {A : Set (ℝ × ℝ)} (hA : A ∈ 𝓝 p) : q '' A ∈ 𝓝 (q p) := by
  have hsurj : LinearMap.range (fderiv ℝ q p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)
  rw [← (hq.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj]
  exact Filter.image_mem_map hA

/-! ### A line which goes to an edge of the strip -/

variable {σ ε : ℝ}

/-- Let the second coordinate of `q` be the constant `ε = ± 1` on the line `s = σ`, `σ = ± 1`.
Then `ε` times the second coordinate at a point `(y, s)` exceeds `1` by the product of
`ε σ ∂ₛ q₂`, at a point of the vertical segment from the line to `(y, s)`, and `σ (s - σ)`. -/
theorem exists_mul_snd_sub_one_eq (hq : ContDiff ℝ ∞ q) (hσ : σ * σ = 1) (hε : ε * ε = 1)
    (hedge : ∀ y, (q (y, σ)).2 = ε) (y s : ℝ) :
    ∃ ξ ∈ uIcc σ s, ε * (q (y, s)).2 - 1 =
      ε * σ * (fderiv ℝ q (y, ξ) (0, 1)).2 * (σ * (s - σ)) := by
  obtain ⟨ξ, hξ, h⟩ := exists_snd_sub_snd_eq_mul hq y σ s
  refine ⟨ξ, hξ, ?_⟩
  rw [hedge] at h
  have h' : (q (y, s)).2 = ε + (fderiv ℝ q (y, ξ) (0, 1)).2 * (s - σ) := by linarith
  rw [h']
  linear_combination hε - ε * (fderiv ℝ q (y, ξ) (0, 1)).2 * (s - σ) * hσ

/-- Let the second coordinate of `q` be the constant `ε = ± 1` on the line `s = σ`, `σ = ± 1`,
and let `q` map the segment `{y} × [-1, 1]` into the strip, with injective differential at its
end on the line.  Then the derivative of the second coordinate across the line is not zero at
this end, and has the sign of `ε σ`. -/
theorem mul_mul_snd_fderiv_pos (hq : ContDiff ℝ ∞ q) (hσ : σ = 1 ∨ σ = -1)
    (hε : ε = 1 ∨ ε = -1) (hedge : ∀ y, (q (y, σ)).2 = ε) {y : ℝ}
    (hinj : Injective (fderiv ℝ q (y, σ))) (hle : ∀ s ∈ Icc (-1 : ℝ) 1, |(q (y, s)).2| ≤ 1) :
    0 < ε * σ * (fderiv ℝ q (y, σ) (0, 1)).2 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- the derivative along the line vanishes
  have h0 : (fderiv ℝ q (y, σ) (1, 0)).2 = 0 := by
    have h1 := hasDerivAt_snd_comp_mk_right hq y σ
    have h2 : (fun y' => (q (y', σ)).2) = fun _ => ε := funext hedge
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const y ε)
  have hne : ε * σ * (fderiv ℝ q (y, σ) (0, 1)).2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (snd_apply_ne_zero_of_injective hinj h0)
    · rintro rfl
      simp at hε2
    · rintro rfl
      simp at hσ2
  by_contra hcon
  have hneg : ε * σ * (fderiv ℝ q (y, σ) (0, 1)).2 < 0 := lt_of_le_of_ne (not_lt.1 hcon) hne
  -- the derivative is negative near the point: the segment leaves the strip
  have hnhds : {p : ℝ × ℝ | ε * σ * (fderiv ℝ q p (0, 1)).2 < 0} ∈ 𝓝 (y, σ) :=
    (isOpen_lt (continuous_const.mul (continuous_snd_fderiv_apply hq (0, 1)))
      continuous_const).mem_nhds hneg
  obtain ⟨δ, hδ, hbox⟩ := exists_forall_abs_sub_le_mem_of_mem_nhds hnhds
  obtain ⟨d, hd⟩ : ∃ d, d = min δ 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ lt_min hδ one_pos
  have hd1 : d ≤ 1 := hd ▸ min_le_right _ _
  have hdδ : d ≤ δ := hd ▸ min_le_left _ _
  obtain ⟨ξ, hξ, h⟩ := exists_mul_snd_sub_one_eq hq hσ2 hε2 hedge y (σ - σ * d)
  have hξ' : |ξ - σ| ≤ δ := by
    refine (abs_sub_left_of_mem_uIcc hξ).trans ?_
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hd0]
    rcases hσ with rfl | rfl
    · rwa [abs_one, one_mul]
    · rwa [abs_neg, abs_one, one_mul]
  have hneg' : ε * σ * (fderiv ℝ q (y, ξ) (0, 1)).2 < 0 :=
    hbox y ξ (by rw [sub_self, abs_zero]; exact hδ.le) hξ'
  have h3 : σ * (σ - σ * d - σ) = -d := by linear_combination (-d) * hσ2
  rw [h3] at h
  have h4 : 1 < ε * (q (y, σ - σ * d)).2 := by nlinarith
  have h5 := abs_le.1 (hle (σ - σ * d) (by
    rcases hσ with rfl | rfl <;> constructor <;> linarith))
  rcases hε with rfl | rfl
  · linarith [h5.2]
  · linarith [h5.1]

/-- Let the second coordinate of `q` be the constant `ε = ± 1` on the line `s = σ`, `σ = ± 1`,
and let `q` map the segment `{0} × [-1, 1]` into the strip, with injective differential at its
end on the line.  Then `q` maps the points of the strip near this end into the strip. -/
theorem exists_forall_abs_snd_le_one (hq : ContDiff ℝ ∞ q) (hσ : σ = 1 ∨ σ = -1)
    (hε : ε = 1 ∨ ε = -1) (hedge : ∀ y, (q (y, σ)).2 = ε)
    (hinj : Injective (fderiv ℝ q (0, σ))) (hle : ∀ s ∈ Icc (-1 : ℝ) 1, |(q (0, s)).2| ≤ 1) :
    ∃ δ > 0, ∀ y s : ℝ, |y| ≤ δ → |s - σ| ≤ δ → s ∈ Icc (-1 : ℝ) 1 → |(q (y, s)).2| ≤ 1 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hpos := mul_mul_snd_fderiv_pos hq hσ hε hedge hinj hle
  have h1 : {p : ℝ × ℝ | 0 < ε * σ * (fderiv ℝ q p (0, 1)).2} ∈ 𝓝 ((0 : ℝ), σ) :=
    (isOpen_lt continuous_const
      (continuous_const.mul (continuous_snd_fderiv_apply hq (0, 1)))).mem_nhds hpos
  have h2 : {p : ℝ × ℝ | -1 < ε * (q p).2} ∈ 𝓝 ((0 : ℝ), σ) := by
    refine (isOpen_lt continuous_const
      (continuous_const.mul (continuous_snd.comp hq.continuous))).mem_nhds ?_
    change -1 < ε * (q (0, σ)).2
    rw [hedge, hε2]
    norm_num
  obtain ⟨δ, hδ, hbox⟩ := exists_forall_abs_sub_le_mem_of_mem_nhds (Filter.inter_mem h1 h2)
  refine ⟨δ, hδ, fun y s hy hs hs1 => ?_⟩
  have hy' : |y - ((0 : ℝ), σ).1| ≤ δ := by rwa [sub_zero]
  obtain ⟨ξ, hξ, h⟩ := exists_mul_snd_sub_one_eq hq hσ2 hε2 hedge y s
  have hP : 0 < ε * σ * (fderiv ℝ q (y, ξ) (0, 1)).2 :=
    (hbox y ξ hy' ((abs_sub_left_of_mem_uIcc hξ).trans hs)).1
  have hQ : σ * (s - σ) ≤ 0 := by
    rcases hσ with rfl | rfl <;> linarith [hs1.1, hs1.2]
  have hle1 : ε * (q (y, s)).2 ≤ 1 := by
    have := mul_nonpos_of_nonneg_of_nonpos hP.le hQ
    linarith
  have hge1 : -1 < ε * (q (y, s)).2 := (hbox y s hy' hs).2
  rcases hε with rfl | rfl
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Let the second coordinate of `q` be the constant `ε = ± 1` on the line `s = σ`, `σ = ± 1`,
and let the derivative of the second coordinate across the line have the sign of `ε σ` at a
point of the line at which the differential of `q` is injective.  Then every point of the strip
near the image of this point is the image of a point near it, on the side `σ (s - σ) ≤ 0` of the
line. -/
theorem exists_nhds_forall_abs_snd_le_one (hq : ContDiff ℝ ∞ q) (hσ : σ * σ = 1)
    (hε : ε = 1 ∨ ε = -1) (hedge : ∀ y, (q (y, σ)).2 = ε) {y : ℝ}
    (hinj : Injective (fderiv ℝ q (y, σ)))
    (hpos : 0 < ε * σ * (fderiv ℝ q (y, σ) (0, 1)).2) {A : Set (ℝ × ℝ)} (hA : A ∈ 𝓝 (y, σ)) :
    ∃ O ∈ 𝓝 (q (y, σ)), ∀ z ∈ O, |z.2| ≤ 1 → ∃ w ∈ A, σ * (w.2 - σ) ≤ 0 ∧ q w = z := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : {p : ℝ × ℝ | 0 < ε * σ * (fderiv ℝ q p (0, 1)).2} ∈ 𝓝 (y, σ) :=
    (isOpen_lt continuous_const
      (continuous_const.mul (continuous_snd_fderiv_apply hq (0, 1)))).mem_nhds hpos
  obtain ⟨δ, hδ, hbox⟩ := exists_forall_abs_sub_le_mem_of_mem_nhds (Filter.inter_mem hA h1)
  refine ⟨q '' Metric.closedBall (y, σ) δ,
    image_mem_nhds_of_injective_fderiv hq hinj (Metric.closedBall_mem_nhds _ hδ), ?_⟩
  rintro _ ⟨⟨y', s'⟩, hw, rfl⟩ hz
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hw
  refine ⟨(y', s'), (hbox y' s' hw.1 hw.2).1, ?_, rfl⟩
  by_contra hcon
  obtain ⟨ξ, hξ, h⟩ := exists_mul_snd_sub_one_eq hq hσ hε2 hedge y' s'
  have hP : 0 < ε * σ * (fderiv ℝ q (y', ξ) (0, 1)).2 :=
    (hbox y' ξ hw.1 ((abs_sub_left_of_mem_uIcc hξ).trans hw.2)).2
  have h4 : 1 < ε * (q (y', s')).2 := by
    have := mul_pos hP (not_le.1 hcon)
    linarith
  have h5 := abs_le.1 hz
  rcases hε with rfl | rfl
  · linarith [h5.2]
  · linarith [h5.1]

/-- **A collar of a segment in a strip.**  Let `q` be a smooth map of the plane which sends the
lines `s = ± 1` to the edges of the strip `ℝ × [-1, 1]`, and which on the segment
`{0} × [-1, 1]` has injective differential and values in the strip, off the edges of the strip
for `|s| < 1`.  Then on a rectangle `[-η, η] × [-1, 1]` the map `q` has its values in the strip
and injective differential, and it is open into the strip. -/
theorem exists_collar_of_segment (hq : ContDiff ℝ ∞ q) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hedge₁ : ∀ y, (q (y, 1)).2 = ε₁)
    (hedge₂ : ∀ y, (q (y, -1)).2 = ε₂)
    (hinj : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ q (0, s)))
    (hle : ∀ s ∈ Icc (-1 : ℝ) 1, |(q (0, s)).2| ≤ 1)
    (hlt : ∀ s ∈ Ioo (-1 : ℝ) 1, |(q (0, s)).2| < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      (∀ p ∈ Icc (-η) η ×ˢ Icc (-1 : ℝ) 1, |(q p).2| ≤ 1 ∧ (|p.2| = 1 → |(q p).2| = 1) ∧
        Injective (fderiv ℝ q p)) ∧
      ∀ p ∈ Ioo (-η) η ×ˢ Icc (-1 : ℝ) 1, ∀ U ∈ 𝓝 p, ∃ O ∈ 𝓝 (q p),
        O ∩ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ q '' (U ∩ Icc (-η) η ×ˢ Icc (-1 : ℝ) 1) := by
  have hone : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hmone : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  -- the differential is injective on a rectangle
  obtain ⟨η₁, hη₁, hrect₁⟩ := exists_Icc_prod_Icc_subset_of_isOpen
    (ContinuousLinearMap.isOpen_injective.preimage (hq.continuous_fderiv (by simp))) hinj
  -- the values are in the strip near the two corners
  obtain ⟨δ₁, hδ₁, hcor₁⟩ := exists_forall_abs_snd_le_one hq (Or.inl rfl) hε₁ hedge₁
    (hinj 1 hone) hle
  obtain ⟨δ₂, hδ₂, hcor₂⟩ := exists_forall_abs_snd_le_one hq (Or.inr rfl) hε₂ hedge₂
    (hinj (-1) hmone) hle
  -- and off the edges of the strip near the rest of the segment
  obtain ⟨η₂, hη₂, hrect₂⟩ := exists_Icc_prod_Icc_subset_of_isOpen
    (O := {p : ℝ × ℝ | |(q p).2| < 1}) (a := -1 + δ₂) (b := 1 - δ₁)
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp hq.continuous)) continuous_const)
    fun s hs => hlt s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (min η₁ η₂) (min (min δ₁ δ₂) 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hδ₁ hδ₂) one_pos)
  have hηη₁ : η ≤ η₁ := hη ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hηη₂ : η ≤ η₂ := hη ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hηδ₁ : η ≤ δ₁ := hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηδ₂ : η ≤ δ₂ :=
    hη ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη1 : η ≤ 1 := hη ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the values on the rectangle are in the strip
  have hstrip : ∀ y s : ℝ, |y| ≤ η → s ∈ Icc (-1 : ℝ) 1 → |(q (y, s)).2| ≤ 1 := by
    intro y s hy hs
    by_cases h1 : |s - 1| ≤ δ₁
    · exact hcor₁ y s (hy.trans hηδ₁) h1 hs
    by_cases h2 : |s - -1| ≤ δ₂
    · exact hcor₂ y s (hy.trans hηδ₂) h2 hs
    have h1' : s < 1 - δ₁ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h1
      linarith
    have h2' : -1 + δ₂ < s := by
      rw [abs_of_nonneg (by linarith [hs.1])] at h2
      linarith
    have hy' := abs_le.1 hy
    exact le_of_lt (hrect₂ (show (y, s) ∈ Icc (-η₂) η₂ ×ˢ Icc (-1 + δ₂) (1 - δ₁) from
      ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, h2'.le, h1'.le⟩))
  have hinj' : ∀ y s : ℝ, |y| ≤ η → s ∈ Icc (-1 : ℝ) 1 → Injective (fderiv ℝ q (y, s)) := by
    intro y s hy hs
    have hy' := abs_le.1 hy
    exact hrect₁ (show (y, s) ∈ Icc (-η₁) η₁ ×ˢ Icc (-1 : ℝ) 1 from
      ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, hs⟩)
  refine ⟨η, hη0, hη1, ?_, ?_⟩
  · rintro ⟨y, s⟩ ⟨hy, hs⟩
    have hy' : |y| ≤ η := abs_le.2 hy
    refine ⟨hstrip y s hy' hs, fun h1 => ?_, hinj' y s hy' hs⟩
    rcases (abs_eq zero_le_one).1 h1 with h | h
    · change s = 1 at h
      rw [h, hedge₁]
      rcases hε₁ with rfl | rfl <;> simp
    · change s = -1 at h
      rw [h, hedge₂]
      rcases hε₂ with rfl | rfl <;> simp
  · rintro ⟨y, s⟩ ⟨hy, hs⟩ U hU
    have hy' : |y| ≤ η := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    have hyη : Ioo (-η) η ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
    rcases hs.2.eq_or_lt with rfl | hs1
    · -- a point of the line `s = 1`
      have hpos := mul_mul_snd_fderiv_pos hq (Or.inl rfl) hε₁ hedge₁ (hinj' y 1 hy' hone)
        fun s hs => hstrip y s hy' hs
      obtain ⟨O, hO, hOq⟩ := exists_nhds_forall_abs_snd_le_one hq (one_mul 1) hε₁ hedge₁
        (hinj' y 1 hy' hone) hpos
        (Filter.inter_mem hU (prod_mem_nhds hyη (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))))
      refine ⟨O, hO, fun z hz => ?_⟩
      obtain ⟨w, ⟨hwU, hw1, hw2⟩, hw, rfl⟩ := hOq z hz.1 (abs_le.2 hz.2.2)
      exact ⟨w, ⟨hwU, Ioo_subset_Icc_self hw1, le_of_lt hw2, by linarith⟩, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs2
    · -- a point of the line `s = -1`
      have hpos := mul_mul_snd_fderiv_pos hq (Or.inr rfl) hε₂ hedge₂ (hinj' y (-1) hy' hmone)
        fun s hs => hstrip y s hy' hs
      obtain ⟨O, hO, hOq⟩ := exists_nhds_forall_abs_snd_le_one hq (by norm_num) hε₂ hedge₂
        (hinj' y (-1) hy' hmone) hpos
        (Filter.inter_mem hU (prod_mem_nhds hyη (Iio_mem_nhds (show (-1 : ℝ) < 1 by norm_num))))
      refine ⟨O, hO, fun z hz => ?_⟩
      obtain ⟨w, ⟨hwU, hw1, hw2⟩, hw, rfl⟩ := hOq z hz.1 (abs_le.2 hz.2.2)
      exact ⟨w, ⟨hwU, Ioo_subset_Icc_self hw1, by linarith, le_of_lt hw2⟩, rfl⟩
    · -- a point between the lines
      have hA : U ∩ Icc (-η) η ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 (y, s) :=
        Filter.inter_mem hU (prod_mem_nhds (Icc_mem_nhds hy.1 hy.2) (Icc_mem_nhds hs2 hs1))
      exact ⟨_, image_mem_nhds_of_injective_fderiv hq (hinj' y s hy' hs) hA,
        inter_subset_left⟩

end Lines

/-! ### The extension of a rectangle -/

section Extension

variable {θ : ℝ × ℝ → ℝ × ℝ}

/-- A smooth map `θ` of the rectangle which sends the long edges `s = ± 1` into the edges of the
strip `ℝ × [-1, 1]` extends, read backwards in `t`, to a smooth map of the plane which sends the
lines `s = ± 1` into the edges of the strip: Seeley's extension, minus a function which is affine
in `s` and vanishes where the extension is `θ`. -/
theorem exists_contDiff_extension_edges (hθ : ContDiffOn ℝ ∞ θ bandRect)
    (hside : ∀ p ∈ bandRect, |p.2| = 1 → |(θ p).2| = 1) :
    ∃ (q : ℝ × ℝ → ℝ × ℝ) (ε₁ ε₂ : ℝ), (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      ContDiff ℝ ∞ q ∧ (∀ p ∈ bandRect, q (-p.1, p.2) = θ p) ∧ (∀ y, (q (y, 1)).2 = ε₁) ∧
      ∀ y, (q (y, -1)).2 = ε₂ := by
  obtain ⟨g, hg, hgθ⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn θ hθ
  -- on a long edge the second coordinate is constant
  have hconst : ∀ σ : ℝ, |σ| = 1 → ∀ t ∈ Icc (0 : ℝ) 1, (g (t, σ)).2 = (θ (0, σ)).2 := by
    intro σ hσ t ht
    have hσ' : σ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hσ.le
    have hcont : Continuous fun t' : ℝ => (g (t', σ)).2 :=
      continuous_snd.comp (hg.continuous.comp (by fun_prop))
    have h := eq_of_continuous_of_forall_abs_eq_one hcont (a := 0) (b := t) fun t' ht' => by
      rw [uIcc_of_le ht.1] at ht'
      have hmem : (t', σ) ∈ bandRect := ⟨⟨ht'.1, ht'.2.trans ht.2⟩, hσ'⟩
      change |(g (t', σ)).2| = 1
      rw [hgθ _ hmem]
      exact hside _ hmem hσ
    have h0 : ((0 : ℝ), σ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hσ'⟩
    change (g (t, σ)).2 = (g (0, σ)).2 at h
    rw [h, hgθ _ h0]
  have hone : ((0 : ℝ), (1 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, le_rfl⟩
  have hmone : ((0 : ℝ), (-1 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, by norm_num⟩
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((g (-p.1, p.2)).1,
      (g (-p.1, p.2)).2 - (1 + p.2) / 2 * ((g (-p.1, 1)).2 - (θ (0, 1)).2) -
        (1 - p.2) / 2 * ((g (-p.1, -1)).2 - (θ (0, -1)).2)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g (-p.1, p.2) := hg.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g (-p.1, 1) := hg.comp (by fun_prop)
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g (-p.1, -1) := hg.comp (by fun_prop)
    fun_prop
  refine ⟨_, (θ (0, 1)).2, (θ (0, -1)).2, (abs_eq zero_le_one).1 (hside _ hone (abs_one)),
    (abs_eq zero_le_one).1 (hside _ hmone (by rw [abs_neg, abs_one])), hq, ?_, fun y => ?_,
    fun y => ?_⟩
  · rintro ⟨t, s⟩ hp
    have ht : t ∈ Icc (0 : ℝ) 1 := hp.1
    simp only [neg_neg]
    rw [hconst 1 abs_one t ht, hconst (-1) (by rw [abs_neg, abs_one]) t ht, hgθ _ hp, sub_self,
      sub_self, mul_zero, mul_zero, sub_zero, sub_zero]
  · simp only
    ring
  · simp only
    ring

/-- The differential of an extension of the rectangle `θ`, read backwards in `t`, is injective at
the points of the end `t = 0`. -/
theorem injective_fderiv_of_extension {q : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiffOn ℝ ∞ θ bandRect)
    (hd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ bandRect p)) (hq : ContDiff ℝ ∞ q)
    (hqθ : ∀ p ∈ bandRect, q (-p.1, p.2) = θ p) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    Injective (fderiv ℝ q (0, s)) := by
  -- the reflection of the plane in the line `t = 0`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ p, ρ p = (-p.1, p.2) :=
    ⟨(-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ), fun p => rfl⟩
  have hρinj : Injective ρ := by
    intro p p' h
    rw [hρ, hρ, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  have hmaps : MapsTo ρ (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) bandRect := by
    intro p hp
    rw [hρ]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have h0 : ((0 : ℝ), s) ∈ Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨by norm_num, le_rfl⟩, hs⟩
  have huniq : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) ((0 : ℝ), s) :=
    ((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))) _ h0
  have heq : EqOn q (θ ∘ ρ) (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) := by
    intro p hp
    have h : q (-(ρ p).1, (ρ p).2) = θ (ρ p) := hqθ (ρ p) (hmaps hp)
    have e : (-(ρ p).1, (ρ p).2) = p := by
      rw [hρ]
      simp
    rw [e] at h
    exact h
  have hfd : fderiv ℝ q (0, s) = (fderivWithin ℝ θ bandRect (ρ (0, s))).comp ρ := by
    rw [← ((hq.differentiable (by simp)).differentiableAt).fderivWithin huniq,
      fderivWithin_congr heq (heq h0),
      fderivWithin_comp _ ((hθ.differentiableOn (by simp)) _ (hmaps h0))
        ρ.differentiableAt.differentiableWithinAt hmaps huniq, ρ.fderivWithin huniq]
  rw [hfd]
  exact (hd _ (hmaps h0)).comp hρinj

end Extension

/-- **Extension of an immersed rectangle across its end, inside a strip.**  Let `θ` be a smooth
map of the rectangle into the strip `ℝ × [-1, 1]` with injective differential which sends the
long edges `s = ± 1` to the edges of the strip and whose end curve `s ↦ θ (0, s)` meets the
edges only for `s = ± 1`.  Then `θ`, read backwards in `t`, extends to a smooth map `q` of the
plane which, on a rectangle `[-η, η] × [-1, 1]`, has its values in the strip, sends the lines
`s = ± 1` to the edges, has injective differential, and is open into the strip. -/
theorem exists_collar_extension {θ : ℝ × ℝ → ℝ × ℝ} (hθ : ContDiffOn ℝ ∞ θ bandRect)
    (hd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ bandRect p))
    (hle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1)
    (hside : ∀ p ∈ bandRect, |p.2| = 1 → |(θ p).2| = 1)
    (hlt : ∀ s ∈ Ioo (-1 : ℝ) 1, |(θ (0, s)).2| < 1) :
    ∃ (q : ℝ × ℝ → ℝ × ℝ) (η : ℝ), 0 < η ∧ η ≤ 1 ∧ ContDiff ℝ ∞ q ∧
      (∀ p ∈ bandRect, q (-p.1, p.2) = θ p) ∧
      (∀ p ∈ Icc (-η) η ×ˢ Icc (-1 : ℝ) 1, |(q p).2| ≤ 1 ∧ (|p.2| = 1 → |(q p).2| = 1) ∧
        Injective (fderiv ℝ q p)) ∧
      ∀ p ∈ Ioo (-η) η ×ˢ Icc (-1 : ℝ) 1, ∀ U ∈ 𝓝 p, ∃ O ∈ 𝓝 (q p),
        O ∩ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ q '' (U ∩ Icc (-η) η ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨q, ε₁, ε₂, hε₁, hε₂, hq, hqθ, hedge₁, hedge₂⟩ :=
    exists_contDiff_extension_edges hθ hside
  -- on the end `t = 0` the extension is `θ`
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1, q (0, s) = θ (0, s) := by
    intro s hs
    have h := hqθ (0, s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    rwa [neg_zero] at h
  obtain ⟨η, hη0, hη1, h1, h2⟩ := exists_collar_of_segment hq hε₁ hε₂ hedge₁ hedge₂
    (fun s hs => injective_fderiv_of_extension hθ hd hq hqθ hs)
    (fun s hs => by
      rw [hend s hs]
      exact hle _ ⟨⟨le_rfl, zero_le_one⟩, hs⟩)
    fun s hs => by
      rw [hend s (Ioo_subset_Icc_self hs)]
      exact hlt s hs
  exact ⟨q, η, hη0, hη1, hq, hqθ, h1, h2⟩

end Skein
