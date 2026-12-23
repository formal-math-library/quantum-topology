/-
Tails whose charts measure the height in the cube below a row.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.Reparam

/-!
# Making the second coordinate of the chart of a tail the height

Along the band of a tail that descends, the height in the cube increases with the second
coordinate of the chart. The columns near the middle column can therefore be run at other
speeds, so that below a row near the bottom base of the coupon the second coordinate of the
chart is the height in the cube, counted from the lower edge of a band of another depth. Two
tails of one coupon are, near the coupon, the square of the coupon; the rows can be chosen so
close to the coupon that the two changes of parameter and the two new charts agree down to a
row below the rows where the charts measure the height.

## Main results

* `RibbonGraphB.Diagram.Tail.IsMonotone.strictMonoOn_height`: the height increases along the
  middle column of a descending tail.
* `RibbonGraphB.Diagram.Tail.exists_isReparam_height₂`: changes of parameter along the columns
  of two descending tails of one coupon after which, near the middle column and below a row,
  the heights of the charts are their second coordinates plus the common new depth, and the two
  charts agree from a lower row on.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- Along the middle column of a descending tail the height in the cube increases with the
second coordinate of the chart. -/
theorem IsMonotone.strictMonoOn_height {T : D.Tail c} (hT : T.IsMonotone) :
    StrictMonoOn (fun t => (T.chart (T.column, t)).2.2) (Icc (-T.depth) 0) := by
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => (T.chart q).2.2 := T.chart_contDiff.snd.snd
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun t ht => ?_
  rw [(LevelReparam.hasDerivAt_column hH T.column t).deriv,
    ← LevelReparam.fderiv_apply_snd_snd ((T.chart_contDiff.differentiable (by simp)) _)]
  have ht' := interior_subset ht
  exact hT _ ⟨⟨by simp only; linarith [T.halfWidth_pos], by simp only; linarith [T.halfWidth_pos]⟩,
    ht'⟩

/-- **The columns of two descending tails can be run so that the charts measure the height
and agree near the coupon.** Let `T` and `T'` be tails of one coupon with the same middle
column that descend, let `m > 0` be at most their margins, and let `u > 0` be small: at most
`m / 64`, with `4 * u` less than the descent of the middle column between the rows `-(m / 2)`
and `-(3 * m / 4)`. Then there are changes of parameter along the columns of the two tails, to
the same depth, greater than `m / 2 + 4 * u`, with the margin `u`, and a positive `ε` such
that after the changes, within `ε`
of the middle column and below the row `-(m / 2) - u`, the height of each chart in the cube is
its second coordinate plus the new depth, and such that from the row `-(m / 2) - 4 * u` on the
two new charts agree. -/
theorem exists_isReparam_height₂ (T T' : D.Tail c) (hcol : T'.column = T.column)
    (hT : T.IsMonotone) (hT' : T'.IsMonotone) {m u : ℝ} (hm : 0 < m) (hmT : m ≤ T.margin)
    (hmT' : m ≤ T'.margin) (hu : 0 < u) (hum : 64 * u ≤ m)
    (huΔ : (T.chart (T.column, -(3 * m / 4))).2.2 + 4 * u < (T.chart (T.column, -(m / 2))).2.2) :
    ∃ (φ φ' : ℝ × ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      m / 2 + 4 * u < (T.chart (T.column, -(m / 2))).2.2 + m / 2 ∧
      T.IsReparam φ ((T.chart (T.column, -(m / 2))).2.2 + m / 2) u ∧
      T'.IsReparam φ' ((T.chart (T.column, -(m / 2))).2.2 + m / 2) u ∧
      (∀ q : ℝ × ℝ, |q.1 - T.column| < ε → q.2 ≤ -(m / 2) - u →
        (T.chart (q.1, φ q)).2.2 = q.2 + ((T.chart (T.column, -(m / 2))).2.2 + m / 2) ∧
        (T'.chart (q.1, φ' q)).2.2 = q.2 + ((T.chart (T.column, -(m / 2))).2.2 + m / 2)) ∧
      ∀ q : ℝ × ℝ, -(m / 2) - 4 * u ≤ q.2 → T'.chart (q.1, φ' q) = T.chart (q.1, φ q) := by
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ × ℝ → ℝ, H = fun q => (T.chart q).2.2 := ⟨_, rfl⟩
  obtain ⟨H', hH'def⟩ : ∃ H' : ℝ × ℝ → ℝ, H' = fun q => (T'.chart q).2.2 := ⟨_, rfl⟩
  have hH : ContDiff ℝ ∞ H := by
    rw [hHdef]
    exact T.chart_contDiff.snd.snd
  have hH' : ContDiff ℝ ∞ H' := by
    rw [hH'def]
    exact T'.chart_contDiff.snd.snd
  have hHapp : ∀ q, H q = (T.chart q).2.2 := fun q => by rw [hHdef]
  have hH'app : ∀ q, H' q = (T'.chart q).2.2 := fun q => by rw [hH'def]
  have hmd : m < T.depth := lt_of_le_of_lt hmT T.margin_lt
  have hmd' : m < T'.depth := lt_of_le_of_lt hmT' T'.margin_lt
  have hw := T.halfWidth_pos
  have hw' := T'.halfWidth_pos
  have hmonoH : ∀ q ∈ T.band, 0 < fderiv ℝ H q (0, 1) := by
    intro q hq
    rw [hHdef, ← LevelReparam.fderiv_apply_snd_snd ((T.chart_contDiff.differentiable (by simp)) q)]
    exact hT q hq
  have hmonoH' : ∀ q ∈ T'.band, 0 < fderiv ℝ H' q (0, 1) := by
    intro q hq
    rw [hH'def,
      ← LevelReparam.fderiv_apply_snd_snd ((T'.chart_contDiff.differentiable (by simp)) q)]
    exact hT' q hq
  have hfoot : ∀ q : ℝ × ℝ, q.2 < m - T.depth → H q = q.2 + T.depth := by
    intro q hq
    rw [hHapp, T.chart_foot q (by linarith)]
  have hfoot' : ∀ q : ℝ × ℝ, q.2 < m - T'.depth → H' q = q.2 + T'.depth := by
    intro q hq
    rw [hH'app, T'.chart_foot q (by linarith)]
  -- near the coupon the two charts are the square of the coupon
  have hplaque : ∀ q : ℝ × ℝ, -(3 * m / 4) ≤ q.2 → T'.chart q = T.chart q := by
    intro q hq
    rw [T.chart_eq q (by linarith), T'.chart_eq q (by linarith)]
  have hcolmem : ∀ t ∈ Icc (-T.depth) 0, ((T.column, t) : ℝ × ℝ) ∈ T.band := fun t ht =>
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, ht⟩
  -- the new depth
  obtain ⟨d', hd'⟩ : ∃ d' : ℝ, d' = (T.chart (T.column, -(m / 2))).2.2 + m / 2 := ⟨_, rfl⟩
  have hpos34 : 0 < (T.chart (T.column, -(3 * m / 4))).2.2 :=
    (T.chart_mem_openCube _ (hcolmem _ ⟨by linarith, by linarith⟩)
      (by simp only; linarith)).2.1
  have hd'u : m / 2 + 4 * u < d' := by
    rw [hd']
    linarith
  -- the width on which the band is thin
  obtain ⟨ε₁, hε₁, hthin⟩ := LevelReparam.exists_thin hH (c := T.column) (d := T.depth)
    (b₁ := -(m / 2)) (e := -(7 * m / 16)) (by linarith) (by linarith) (by linarith)
    fun t ht => hmonoH _ (hcolmem t ht)
  have hlowo : IsOpen {x : ℝ | H (x, -(3 * m / 4)) < -(m / 2) - 4 * u + d'} :=
    isOpen_lt (hH.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hlowc : T.column ∈ {x : ℝ | H (x, -(3 * m / 4)) < -(m / 2) - 4 * u + d'} := by
    show H (T.column, -(3 * m / 4)) < -(m / 2) - 4 * u + d'
    rw [hHapp, hd']
    linarith
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hlowo _ hlowc
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = min (min ε₁ (ε₂ / 2)) (min T.halfWidth T'.halfWidth) :=
    ⟨_, rfl⟩
  have hw₀pos : 0 < w₀ := by
    rw [hw₀]
    exact lt_min (lt_min hε₁ (half_pos hε₂)) (lt_min hw hw')
  have hw₀1 : w₀ ≤ ε₁ := by
    rw [hw₀]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hw₀2 : w₀ ≤ ε₂ / 2 := by
    rw [hw₀]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hw₀3 : w₀ ≤ T.halfWidth := by
    rw [hw₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hw₀4 : w₀ ≤ T'.halfWidth := by
    rw [hw₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, φ', ⟨hφs, hφtop, hφbot, hφpos⟩, ⟨hφ's, hφ'top, hφ'bot, hφ'pos⟩,
      ⟨η, hη, hlevel⟩, hagree⟩ :=
    LevelReparam.exists_height_reparam₂ hH hH' (c := T.column) (w := w₀) (d := T.depth)
      (d₁ := T'.depth) (d' := d') (μ := m) (b₀ := -(m / 2) - u) (b₁ := -(m / 2))
      (e := -(7 * m / 16)) (b₂ := -(m / 4)) (r := -(m / 2) - 4 * u) (m₀ := 3 * m / 4)
      hw₀pos.le (by linarith) (by linarith) hm hmd.le hmd'.le (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (fun q hq => hmonoH q ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)
      (fun q hq => hmonoH' q ⟨⟨by rw [hcol]; linarith [hq.1.1], by rw [hcol]; linarith [hq.1.2]⟩,
        hq.2⟩)
      hfoot hfoot'
      (fun x hx => by
        have h1 := hthin x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        rw [hHapp (T.column, -(m / 2))] at h1
        rw [hd']
        linarith)
      (fun q hq => by
        rw [hHapp, hH'app, hplaque q (by linarith)])
      (by linarith) (by linarith) (by linarith)
      (fun x hx => by
        have hxa : |x - T.column| ≤ w₀ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hx' : x ∈ Metric.ball T.column ε₂ := by
          rw [Metric.mem_ball, Real.dist_eq]
          exact lt_of_le_of_lt hxa (by linarith)
        exact hball hx')
  refine ⟨φ, φ', w₀ + η, by linarith, by rw [← hd']; exact hd'u,
    ⟨hφs, hφpos, hu, by linarith, by linarith,
    fun q hq => hφtop q (by linarith), fun q hq => ?_⟩, ⟨hφ's, hφ'pos, hu, by linarith,
    by linarith, fun q hq => hφ'top q (by linarith), fun q hq => ?_⟩, fun q hq hq' => ?_,
    fun q hq => ?_⟩
  · rw [← hd'] at hq ⊢
    exact hφbot q (by linarith) (by linarith)
  · rw [← hd'] at hq ⊢
    exact hφ'bot q (by linarith) (by linarith)
  · have h1 := hlevel q hq hq'
    rw [hHapp, hH'app] at h1
    rw [← hd']
    exact h1
  · obtain ⟨h1, h2⟩ := hagree q hq
    rw [h1]
    exact hplaque (q.1, φ q) (by simp only; linarith)

end Tail

end Diagram

end RibbonGraphB

end
