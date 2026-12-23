/-
The pinched end piece of a collar of an arc, in an end chart.
-/
import Canon.Lemmas.MarkedSurface.Parallel.EndChart
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The pinched end piece of a collar

Let `e` be an end chart of a path `γ` at its start (`MarkedSurface.IsEndChart`): the path runs
to the right along the real axis of the chart, away from the origin, which corresponds to the
start `γ 0`.  Over the first part of the path a collar is given in the chart by

`(t, y) ↦ e⁻¹ (x t + i h (x t) y)`, with `x t` the coordinate of `γ t` on the axis,

for a height function `h` which is positive on the coordinates of the path and at most the
room `MarkedSurface.endRoom e G` left by the chart over a given open set `G`.  The room at the
real point `X` is at most half the distance from `X` to the origin, so the collar is pinched at
the start of the path: the map extends continuously by `γ 0` at `t = 0`.

* `MarkedSurface.endRoom`, `MarkedSurface.endPiece`: the room and the collar.
* `MarkedSurface.IsEndChart.continuousOn_endPiece`, `MarkedSurface.IsEndChart.injOn_endPiece`,
  `MarkedSurface.endPiece_mem`, `MarkedSurface.IsEndChart.endPiece_self`: the collar
  is continuous, injective off the pinch, lies over `G` in the domain of the chart, and
  restricts to the path on `y = 0`.
* `MarkedSurface.IsEndChart.conj`: the conjugate of an end chart is an end chart.
-/

open Set Topology Filter Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### The room of a chart over an open set -/

/-- The room of the chart `e` over the set `G` at the real point `X`: half the distance from `X`
to the complement of the part of the target of the chart that lies over `G`. -/
noncomputable def endRoom (e : OpenPartialHomeomorph S ℂ) (G : Set S) (X : ℝ) : ℝ :=
  infDist (X : ℂ) (e.target ∩ e.symm ⁻¹' G)ᶜ / 2

/-- The room is a continuous function of the point. -/
theorem continuous_endRoom (e : OpenPartialHomeomorph S ℂ) (G : Set S) :
    Continuous (endRoom e G) :=
  ((continuous_infDist_pt _).comp Complex.continuous_ofReal).div_const 2

/-- If the origin is not in the target of the chart, the room at `X` is at most `|X| / 2`. -/
theorem endRoom_le (e : OpenPartialHomeomorph S ℂ) (G : Set S) (h0 : (0 : ℂ) ∉ e.target)
    (X : ℝ) : endRoom e G X ≤ |X| / 2 := by
  have h : infDist (X : ℂ) (e.target ∩ e.symm ⁻¹' G)ᶜ ≤ dist (X : ℂ) 0 :=
    infDist_le_dist_of_mem fun h => h0 h.1
  rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h
  unfold endRoom
  linarith

/-- The room is positive at the real points of the target that lie over the open set `G`. -/
theorem endRoom_pos {e : OpenPartialHomeomorph S ℂ} {G : Set S} (hG : IsOpen G)
    (h0 : (0 : ℂ) ∉ e.target) {X : ℝ} (hX : (X : ℂ) ∈ e.target) (hXG : e.symm X ∈ G) :
    0 < endRoom e G X := by
  have hcl : IsClosed (e.target ∩ e.symm ⁻¹' G)ᶜ :=
    (e.isOpen_inter_preimage_symm hG).isClosed_compl
  have hne : ((e.target ∩ e.symm ⁻¹' G)ᶜ).Nonempty := ⟨0, fun h => h0 h.1⟩
  exact half_pos ((hcl.notMem_iff_infDist_pos hne).1 fun h => h ⟨hX, hXG⟩)

/-- The points over `X` at height at most the room, when it is positive, are in the target of
the chart and lie over `G`. -/
theorem mem_of_abs_le_endRoom {e : OpenPartialHomeomorph S ℂ} {G : Set S} {X Y : ℝ}
    (hpos : 0 < endRoom e G X) (hY : |Y| ≤ endRoom e G X) :
    (X : ℂ) + (Y : ℂ) * Complex.I ∈ e.target ∩ e.symm ⁻¹' G := by
  by_contra hcon
  have h1 : infDist (X : ℂ) (e.target ∩ e.symm ⁻¹' G)ᶜ ≤
      dist (X : ℂ) ((X : ℂ) + (Y : ℂ) * Complex.I) := infDist_le_dist_of_mem hcon
  have h2 : dist (X : ℂ) ((X : ℂ) + (Y : ℂ) * Complex.I) = |Y| := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  unfold endRoom at hpos hY
  rw [h2] at h1
  linarith

/-! ### The pinched piece -/

/-- The pinched end piece of a collar of the path `γ` in the chart `e`, with height function
`h`: the point `γ 0` for `t ≤ 0`, and for `t > 0` the point of the chart over the coordinate of
`γ t` on the real axis at the height `h y`. -/
noncomputable def endPiece (γ : ℝ → S) (e : OpenPartialHomeomorph S ℂ) (h : ℝ → ℝ)
    (q : ℝ × ℝ) : S :=
  if q.1 ≤ 0 then γ 0
  else e.symm (((e (γ q.1)).re : ℂ) + ((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I)

theorem endPiece_of_nonpos (γ : ℝ → S) (e : OpenPartialHomeomorph S ℂ) (h : ℝ → ℝ)
    {q : ℝ × ℝ} (hq : q.1 ≤ 0) : endPiece γ e h q = γ 0 :=
  if_pos hq

theorem endPiece_of_pos (γ : ℝ → S) (e : OpenPartialHomeomorph S ℂ) (h : ℝ → ℝ)
    {q : ℝ × ℝ} (hq : 0 < q.1) : endPiece γ e h q =
      e.symm (((e (γ q.1)).re : ℂ) + ((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I) :=
  if_neg (not_le.2 hq)

/-- A piece with a smaller height function lies in the piece with the larger one. -/
theorem endPiece_mem_image {γ : ℝ → S} {e : OpenPartialHomeomorph S ℂ} {h h' : ℝ → ℝ}
    {t₁ t y : ℝ} (ht : t ∈ Ioc 0 t₁) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hpos : 0 < h' (e (γ t)).re) (h0 : 0 ≤ h (e (γ t)).re)
    (hle : h (e (γ t)).re ≤ h' (e (γ t)).re) :
    endPiece γ e h (t, y) ∈ endPiece γ e h' '' (Icc 0 t₁ ×ˢ Icc (-1) 1) := by
  have habs : |h (e (γ t)).re * y / h' (e (γ t)).re| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_nonneg h0, div_le_one hpos]
    calc h (e (γ t)).re * |y| ≤ h (e (γ t)).re * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.2 hy) h0
      _ ≤ h' (e (γ t)).re := by rw [mul_one]; exact hle
  refine ⟨(t, h (e (γ t)).re * y / h' (e (γ t)).re), ⟨⟨ht.1.le, ht.2⟩, abs_le.1 habs⟩, ?_⟩
  rw [endPiece_of_pos γ e h' (q := (t, _)) ht.1, endPiece_of_pos γ e h (q := (t, y)) ht.1]
  congr 4
  field_simp

section EndChart

variable {γ : ℝ → S} {e : OpenPartialHomeomorph S ℂ} {τ : ℝ}

/-- The path is in the domain of an end chart over `(0, τ)`. -/
theorem IsEndChart.mem_source (hE : IsEndChart γ e τ) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    γ t ∈ e.source :=
  (hE.mem_source_iff t ⟨ht.1.le, (ht.2.trans hE.lt_one).le⟩).2 ht

/-- An end chart carries the points of the image of the path to the real axis. -/
theorem IsEndChart.im_eq_zero_of_mem (hE : IsEndChart γ e τ) {q : S} (hq : q ∈ γ '' Icc 0 1)
    (hqs : q ∈ e.source) : (e q).im = 0 := by
  have h : e q ∈ {w : ℂ | w.im = 0} ∩ e.target := hE.flat ▸ mem_image_of_mem e ⟨hq, hqs⟩
  exact h.1

/-- An end chart carries the path to the real axis. -/
theorem IsEndChart.ofReal_re (hE : IsEndChart γ e τ) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    (((e (γ t)).re : ℝ) : ℂ) = e (γ t) :=
  Complex.ext (by simp) (by
    simp [hE.im_eq_zero_of_mem ⟨t, ⟨ht.1.le, (ht.2.trans hE.lt_one).le⟩, rfl⟩ (hE.mem_source ht)])

/-- The room of an end chart over an open set is positive at the coordinates of the points of
the path that lie in the set. -/
theorem IsEndChart.endRoom_pos (hE : IsEndChart γ e τ) {G : Set S} (hGo : IsOpen G) {t : ℝ}
    (ht : t ∈ Ioo 0 τ) (hG : γ t ∈ G) : 0 < endRoom e G (e (γ t)).re := by
  refine MarkedSurface.endRoom_pos hGo hE.zero_notMem ?_ ?_
  · rw [hE.ofReal_re ht]
    exact e.map_source (hE.mem_source ht)
  · rw [hE.ofReal_re ht, e.left_inv (hE.mem_source ht)]
    exact hG

variable {G : Set S} {t₀ : ℝ} {h : ℝ → ℝ}

/-- The coordinates of the points of the piece are in the target of the chart and lie over
`G`. -/
theorem endPiece_coord_mem
    (hh : ∀ t ∈ Ioc 0 t₀, 0 < h (e (γ t)).re ∧ h (e (γ t)).re ≤ endRoom e G (e (γ t)).re)
    {t : ℝ} (ht : t ∈ Ioc 0 t₀) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ((e (γ t)).re : ℂ) + ((h (e (γ t)).re * y : ℝ) : ℂ) * Complex.I ∈
      e.target ∩ e.symm ⁻¹' G := by
  obtain ⟨h1, h2⟩ := hh t ht
  refine mem_of_abs_le_endRoom (h1.trans_le h2) ?_
  rw [abs_mul, abs_of_pos h1]
  calc h (e (γ t)).re * |y| ≤ h (e (γ t)).re * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.2 hy) h1.le
    _ ≤ endRoom e G (e (γ t)).re := by rw [mul_one]; exact h2

/-- The points of the piece lie in `G` and in the domain of the chart, with the expected
coordinates. -/
theorem endPiece_mem
    (hh : ∀ t ∈ Ioc 0 t₀, 0 < h (e (γ t)).re ∧ h (e (γ t)).re ≤ endRoom e G (e (γ t)).re)
    {t : ℝ} (ht : t ∈ Ioc 0 t₀) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    endPiece γ e h (t, y) ∈ G ∧ endPiece γ e h (t, y) ∈ e.source ∧
      e (endPiece γ e h (t, y)) =
        ((e (γ t)).re : ℂ) + ((h (e (γ t)).re * y : ℝ) : ℂ) * Complex.I := by
  have hz := endPiece_coord_mem hh ht hy
  rw [endPiece_of_pos γ e h (q := (t, y)) ht.1]
  exact ⟨hz.2, e.map_target hz.1, e.right_inv hz.1⟩

/-- On `y = 0` the piece is the path. -/
theorem IsEndChart.endPiece_self (hE : IsEndChart γ e τ) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    endPiece γ e h (t, 0) = γ t := by
  rcases ht.1.eq_or_lt with rfl | htpos
  · exact endPiece_of_nonpos γ e h (q := (0, 0)) le_rfl
  · rw [endPiece_of_pos γ e h (q := (t, 0)) htpos]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hE.ofReal_re ⟨htpos, ht.2⟩, e.left_inv (hE.mem_source ⟨htpos, ht.2⟩)]

/-- Where the height function takes the value `κ`, the piece is the rectangle of height `κ` in
the chart. -/
theorem IsEndChart.endPiece_eq_symm (hE : IsEndChart γ e τ) {t : ℝ} (ht : t ∈ Ioo 0 τ) {κ : ℝ}
    (hκ : h (e (γ t)).re = κ) (y : ℝ) :
    endPiece γ e h (t, y) = e.symm (e (γ t) + ((κ * y : ℝ) : ℂ) * Complex.I) := by
  rw [endPiece_of_pos γ e h (q := (t, y)) ht.1]
  dsimp only
  rw [hκ, hE.ofReal_re ht]

/-- The piece is injective off the pinch. -/
theorem IsEndChart.injOn_endPiece (hE : IsEndChart γ e τ) (ht₀ : t₀ < τ)
    (hh : ∀ t ∈ Ioc 0 t₀, 0 < h (e (γ t)).re ∧ h (e (γ t)).re ≤ endRoom e G (e (γ t)).re) :
    InjOn (endPiece γ e h) (Ioc 0 t₀ ×ˢ Icc (-1) 1) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ ⟨t', y'⟩ ⟨ht', hy'⟩ heq
  have h1 := (endPiece_mem hh ht hy).2.2
  have h2 := (endPiece_mem hh ht' hy').2.2
  rw [heq, h2] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, zero_add, add_zero] at him
  have htt : t = t' :=
    (hE.strictMonoOn.injOn ⟨ht'.1, ht'.2.trans_lt ht₀⟩ ⟨ht.1, ht.2.trans_lt ht₀⟩ hre).symm
  subst htt
  have hyy : y = y' := (mul_left_cancel₀ (hh t ht).1.ne' him).symm
  rw [hyy]

/-- A point of the piece on the image of the path is the point of the path with the same
parameter. -/
theorem IsEndChart.endPiece_eq_of_mem (hE : IsEndChart γ e τ) (ht₀ : t₀ < τ)
    (hh : ∀ t ∈ Ioc 0 t₀, 0 < h (e (γ t)).re ∧ h (e (γ t)).re ≤ endRoom e G (e (γ t)).re)
    {t : ℝ} (ht : t ∈ Icc 0 t₀) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (hq : endPiece γ e h (t, y) ∈ γ '' Icc 0 1) : endPiece γ e h (t, y) = γ t := by
  rcases ht.1.eq_or_lt with rfl | htpos
  · exact endPiece_of_nonpos γ e h (q := (0, y)) le_rfl
  · have htI : t ∈ Ioc 0 t₀ := ⟨htpos, ht.2⟩
    obtain ⟨-, hs, hc⟩ := endPiece_mem hh htI hy
    have him := hE.im_eq_zero_of_mem hq hs
    rw [hc] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, zero_add, add_zero] at him
    have hy0 : y = 0 := by
      rcases mul_eq_zero.1 him with h' | h'
      · exact absurd h' (hh t htI).1.ne'
      · exact h'
    rw [hy0]
    exact hE.endPiece_self ⟨ht.1, ht.2.trans_lt ht₀⟩

/-- The points of the piece over `[0, t₀]` on the image of the path are points of the path over
`[0, t₀]`. -/
theorem IsEndChart.image_endPiece_inter_subset (hE : IsEndChart γ e τ) (ht₀ : t₀ < τ)
    (hh : ∀ t ∈ Ioc 0 t₀, 0 < h (e (γ t)).re ∧ h (e (γ t)).re ≤ endRoom e G (e (γ t)).re) :
    endPiece γ e h '' (Icc 0 t₀ ×ˢ Icc (-1) 1) ∩ γ '' Icc 0 1 ⊆ γ '' Icc 0 t₀ := by
  rintro _ ⟨⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩, hq⟩
  exact ⟨t, ht, (hE.endPiece_eq_of_mem ht₀ hh ht hy hq).symm⟩

/-- The piece is continuous, also at the pinch. -/
theorem IsEndChart.continuousOn_endPiece (hE : IsEndChart γ e τ) (hγc : ContinuousOn γ (Icc 0 1))
    (ht₀ : t₀ < τ) (hhc : Continuous h)
    (hh : ∀ t ∈ Ioc 0 t₀, 0 < h (e (γ t)).re ∧ h (e (γ t)).re ≤ endRoom e G (e (γ t)).re) :
    ContinuousOn (endPiece γ e h) (Icc 0 t₀ ×ˢ Icc (-1) 1) := by
  have ht₀1 : t₀ ≤ 1 := (ht₀.trans hE.lt_one).le
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rcases ht.1.eq_or_lt with rfl | htpos
  · -- the pinch
    intro N hN
    rw [endPiece_of_nonpos γ e h (q := (0, y)) le_rfl] at hN
    obtain ⟨r, hr, hrN⟩ := hE.symm_mem N hN
    have hn0 : Tendsto (fun s : ℝ => ‖e (γ s)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hE.tendsto.norm
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖e (γ s)‖ < r / 2 :=
      hn0.eventually (gt_mem_nhds (half_pos hr))
    obtain ⟨δ, hδ, hδr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hnb : {q : ℝ × ℝ | q.1 < δ} ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hδ
    rw [Filter.mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnb, self_mem_nhdsWithin] with q hq1 hq2
    change endPiece γ e h q ∈ N
    by_cases hq0 : q.1 ≤ 0
    · rw [endPiece_of_nonpos γ e h hq0]
      exact mem_of_mem_nhds hN
    · have hqpos : 0 < q.1 := not_le.1 hq0
      have hqI : q.1 ∈ Ioc 0 t₀ := ⟨hqpos, hq2.1.2⟩
      have hqτ : q.1 ∈ Ioo 0 τ := ⟨hqpos, hq2.1.2.trans_lt ht₀⟩
      have hz := endPiece_coord_mem hh hqI hq2.2
      rw [endPiece_of_pos γ e h hqpos]
      refine hrN _ hz.1 ?_
      have hsmall : ‖e (γ q.1)‖ < r / 2 := hδr ⟨hqpos, hq1⟩
      have hX : ‖(((e (γ q.1)).re : ℝ) : ℂ)‖ = ‖e (γ q.1)‖ := by rw [hE.ofReal_re hqτ]
      have hXabs : |(e (γ q.1)).re| = ‖e (γ q.1)‖ := by
        rw [← hX, Complex.norm_real, Real.norm_eq_abs]
      have hY : ‖((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I‖ ≤ ‖e (γ q.1)‖ / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (hh q.1 hqI).1]
        calc h (e (γ q.1)).re * |q.2| ≤ h (e (γ q.1)).re * 1 :=
              mul_le_mul_of_nonneg_left (abs_le.2 hq2.2) (hh q.1 hqI).1.le
          _ ≤ endRoom e G (e (γ q.1)).re := by rw [mul_one]; exact (hh q.1 hqI).2
          _ ≤ |(e (γ q.1)).re| / 2 := endRoom_le e G hE.zero_notMem _
          _ = ‖e (γ q.1)‖ / 2 := by rw [hXabs]
      calc ‖(((e (γ q.1)).re : ℝ) : ℂ) + ((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I‖
          ≤ ‖(((e (γ q.1)).re : ℝ) : ℂ)‖ + ‖((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ ≤ ‖e (γ q.1)‖ + ‖e (γ q.1)‖ / 2 := by rw [hX]; exact add_le_add le_rfl hY
        _ < r := by linarith
  · -- a point off the pinch
    have htI : t ∈ Ioc 0 t₀ := ⟨htpos, ht.2⟩
    have htτ : t ∈ Ioo 0 τ := ⟨htpos, ht.2.trans_lt ht₀⟩
    have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => γ q.1) (Icc 0 t₀ ×ˢ Icc (-1) 1) (t, y) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (t, y)) (hγc t ⟨ht.1, ht.2.trans ht₀1⟩)
        continuous_fst.continuousWithinAt
        (fun q hq => ⟨hq.1.1, hq.1.2.trans ht₀1⟩ : MapsTo Prod.fst _ (Icc (0 : ℝ) 1))
    have hx : ContinuousWithinAt (fun q : ℝ × ℝ => (e (γ q.1)).re)
        (Icc 0 t₀ ×ˢ Icc (-1) 1) (t, y) :=
      Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (ContinuousAt.comp_continuousWithinAt (g := e) (f := fun q : ℝ × ℝ => γ q.1)
          (e.continuousAt (hE.mem_source htτ)) h1)
    have hZ : ContinuousWithinAt (fun q : ℝ × ℝ =>
        ((e (γ q.1)).re : ℂ) + ((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I)
        (Icc 0 t₀ ×ˢ Icc (-1) 1) (t, y) :=
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hx).add
        ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          ((hhc.continuousAt.comp_continuousWithinAt hx).mul
            continuous_snd.continuousWithinAt)).mul continuousWithinAt_const)
    have hzt := (endPiece_coord_mem hh htI hy).1
    have hF : ContinuousWithinAt (fun q : ℝ × ℝ => e.symm
        (((e (γ q.1)).re : ℂ) + ((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I))
        (Icc 0 t₀ ×ˢ Icc (-1) 1) (t, y) :=
      ContinuousAt.comp_continuousWithinAt (g := e.symm) (f := fun q : ℝ × ℝ =>
        ((e (γ q.1)).re : ℂ) + ((h (e (γ q.1)).re * q.2 : ℝ) : ℂ) * Complex.I)
        (e.continuousAt_symm hzt) hZ
    refine hF.congr_of_eventuallyEq ?_ (endPiece_of_pos γ e h (q := (t, y)) htpos)
    have hnb : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 (t, y) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds htpos
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnb] with q hq
    exact endPiece_of_pos γ e h hq

/-- The conjugate of an end chart is an end chart. -/
theorem IsEndChart.conj (hE : IsEndChart γ e τ) :
    IsEndChart γ (e.transHomeomorph Complex.conjLIE.toHomeomorph) τ where
  pos := hE.pos
  lt_one := hE.lt_one
  flat := by
    refine (image_inter_source_eq_iff _).2 fun q hq => ?_
    rw [(image_inter_source_eq_iff e).1 hE.flat q hq]
    change (e q).im = 0 ↔ ((starRingEnd ℂ) (e q)).im = 0
    rw [Complex.conj_im, neg_eq_zero]
  isPreconnected := hE.isPreconnected
  mem_source_iff := hE.mem_source_iff
  strictMonoOn := hE.strictMonoOn
  tendsto := by
    have h := (Complex.continuous_conj.tendsto 0).comp hE.tendsto
    rw [map_zero] at h
    exact h
  zero_notMem := fun h0 => hE.zero_notMem (by
    have h1 : (starRingEnd ℂ) 0 ∈ e.target := h0
    rwa [map_zero] at h1)
  symm_mem := fun N hN => by
    obtain ⟨r, hr, hrN⟩ := hE.symm_mem N hN
    refine ⟨r, hr, fun z hz hzr => ?_⟩
    have h1 : (starRingEnd ℂ) z ∈ e.target := hz
    change e.symm ((starRingEnd ℂ) z) ∈ N
    exact hrN _ h1 (by rwa [RCLike.norm_conj])

end EndChart

/-! ### The reflection in the imaginary axis

An end chart of the reversed path `s ↦ γ (1 - s)`, followed by the reflection of the plane in
the imaginary axis, is a chart in which the path `γ` itself runs to the right along the real
axis, with the same side up. -/

/-- The reflection of the plane in the imaginary axis, `z ↦ -conj z`. -/
noncomputable def reflectIm : ℂ ≃ₜ ℂ :=
  Complex.conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)

theorem reflectIm_apply (z : ℂ) : reflectIm z = -(starRingEnd ℂ) z :=
  rfl

theorem reflectIm_symm_apply (z : ℂ) : reflectIm.symm z = (starRingEnd ℂ) (-z) :=
  rfl

/-- The reflection in the imaginary axis commutes with the complex conjugation of charts. -/
theorem transHomeomorph_reflectIm_conj (e : OpenPartialHomeomorph S ℂ) :
    (e.transHomeomorph reflectIm).transHomeomorph Complex.conjLIE.toHomeomorph =
      (e.transHomeomorph Complex.conjLIE.toHomeomorph).transHomeomorph reflectIm := by
  rw [OpenPartialHomeomorph.transHomeomorph_transHomeomorph,
    OpenPartialHomeomorph.transHomeomorph_transHomeomorph]
  rfl

omit [TopologicalSpace S] in
/-- The image of the reversed path is the image of the path. -/
theorem image_reverse (γ : ℝ → S) : (fun s : ℝ => γ (1 - s)) '' Icc 0 1 = γ '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩, congrArg γ (sub_sub_cancel 1 s)⟩

section Reverse

variable {γ : ℝ → S} {e : OpenPartialHomeomorph S ℂ} {τ : ℝ} {h : ℝ → ℝ}

/-- An end chart followed by the reflection in the imaginary axis carries the image of the path
to the real axis. -/
theorem IsEndChart.flat_reflect (hE : IsEndChart γ e τ) :
    (e.transHomeomorph reflectIm) '' (γ '' Icc 0 1 ∩ (e.transHomeomorph reflectIm).source) =
      {w : ℂ | w.im = 0} ∩ (e.transHomeomorph reflectIm).target := by
  refine (image_inter_source_eq_iff _).2 fun q hq => ?_
  rw [(image_inter_source_eq_iff e).1 hE.flat q hq]
  change (e q).im = 0 ↔ (-(starRingEnd ℂ) (e q)).im = 0
  rw [Complex.neg_im, Complex.conj_im, neg_neg]

/-- Where the height function takes the value `κ`, the piece of the reversed path is the
rectangle of height `κ` in the reflected chart, with the same side up. -/
theorem IsEndChart.endPiece_eq_symm_reflect (hE : IsEndChart (fun s => γ (1 - s)) e τ) {t : ℝ}
    (ht : 1 - t ∈ Ioo 0 τ) {κ : ℝ} (hκ : h (e (γ t)).re = κ) (y : ℝ) :
    endPiece (fun s => γ (1 - s)) e h (1 - t, y) =
      (e.transHomeomorph reflectIm).symm
        ((e.transHomeomorph reflectIm) (γ t) + ((κ * y : ℝ) : ℂ) * Complex.I) := by
  have hreal : (((e (γ t)).re : ℝ) : ℂ) = e (γ t) := by
    have h1 := hE.ofReal_re ht
    simpa only [sub_sub_cancel] using h1
  rw [hE.endPiece_eq_symm ht (κ := κ) (by simpa only [sub_sub_cancel] using hκ) y]
  simp only [sub_sub_cancel]
  change _ = e.symm (reflectIm.symm (reflectIm (e (γ t)) + ((κ * y : ℝ) : ℂ) * Complex.I))
  congr 1
  rw [reflectIm_symm_apply, reflectIm_apply, ← hreal]
  simp only [neg_add_rev, neg_neg, map_add, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]
  ring

end Reverse

end MarkedSurface
