/-
The tail of a coupon raised into the upper half of the cube.
-/
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# Raised tails

When a ribbon diagram is retracted to the upper half of the cube, a tail of one of its coupons
no longer reaches the bottom face: it ends at the height `1 / 2`. The raised tail is the
retracted tail continued by a vertical strip through the lower half of the cube. Its chart is
the chart of the given tail, retracted, after a reparametrisation of the second coordinate that
is the identity near the square of the coupon and has slope `2` further down, so that the
retracted band and the strip are run at unit speed in the height.

## Main definitions

* `RibbonGraphB.Diagram.Tail.stretch`: the reparametrisation of the second coordinate.
* `RibbonGraphB.Diagram.Tail.raise`: the raised tail, a tail of a coupon of a second diagram
  whose square is the retracted square of the given coupon.

## Main statements

* `RibbonGraphB.Diagram.Tail.raise_chart_of_le`: below the height `1 / 2` the raised band is a
  vertical strip over the centre line.
* `RibbonGraphB.Diagram.Tail.raise_chart_mem`: above it, it is the retracted band.
* `RibbonGraphB.Diagram.Tail.IsMonotone.raise`: the raised tail descends if the tail does.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-! ### The chart below the band -/

/-- Below the height `margin - depth` the derivative of the chart of a tail is the inclusion of
the vertical plane over the centre line. -/
theorem fderiv_chart_of_lt {q : ℝ × ℝ} (hq : q.2 < T.margin - T.depth) :
    fderiv ℝ T.chart q = (0 : ℝ × ℝ →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  have hopen : IsOpen {q : ℝ × ℝ | q.2 < T.margin - T.depth} :=
    isOpen_lt continuous_snd continuous_const
  have hev : T.chart =ᶠ[nhds q] fun q : ℝ × ℝ => ((1 / 2 : ℝ), T.shift + q.1, q.2 + T.depth) := by
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact T.chart_foot q' hq'
  have hd : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), T.shift + q.1, q.2 + T.depth))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const _ _).prodMk (HasFDerivAt.prodMk ?_ ?_)
    · simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_add T.shift
    · simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add_const T.depth
  rw [hev.fderiv_eq, hd.fderiv]

/-- The chart of a tail is an immersion on its region and below its band. -/
theorem injective_fderiv_chart {q : ℝ × ℝ}
    (hq : q ∈ T.region ∨ q.2 < T.margin - T.depth) : Injective (fderiv ℝ T.chart q) := by
  rcases hq with hq | hq
  · exact T.chart_immersion q hq
  · rw [T.fderiv_chart_of_lt hq]
    intro v w h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2

/-! ### The reparametrisation -/

/-- The reparametrisation of the second coordinate of the chart of a tail that is used to raise
the tail: the identity above the height `-margin / 5`, and the map `t ↦ 2 * t + margin / 5`
below the height `-2 * margin / 5`. -/
def stretch (T : D.Tail c) (t : ℝ) : ℝ :=
  t + (t + T.margin / 5) * (1 - smoothStep (-(2 * (T.margin / 5))) (-(T.margin / 5)) t)

/-- The reparametrisation `stretch` of a tail is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ T.stretch :=
  contDiff_id.add ((contDiff_id.add contDiff_const).mul
    (contDiff_const.sub (contDiff_smoothStep _ _)))

/-- The reparametrisation `stretch` of a tail is the identity above the height `-margin / 5`. -/
theorem stretch_of_ge {t : ℝ} (ht : -(T.margin / 5) ≤ t) : T.stretch t = t := by
  have hm := T.margin_pos
  rw [stretch, smoothStep_of_ge (by linarith) ht]
  ring

/-- Below the height `-2 * margin / 5` the reparametrisation `stretch` of a tail is the map `t ↦ 2 *
t + margin / 5`. -/
theorem stretch_of_le {t : ℝ} (ht : t ≤ -(2 * (T.margin / 5))) :
    T.stretch t = 2 * t + T.margin / 5 := by
  have hm := T.margin_pos
  rw [stretch, smoothStep_of_le (by linarith) ht]
  ring

/-- The reparametrisation has slope at least `1`. -/
theorem one_le_deriv_stretch (t : ℝ) : 1 ≤ deriv T.stretch t := by
  have hm := T.margin_pos
  have hab : -(2 * (T.margin / 5)) < -(T.margin / 5) := by linarith
  have hs := ((contDiff_smoothStep (-(2 * (T.margin / 5))) (-(T.margin / 5))).differentiable
    (by simp) t).hasDerivAt
  have h := (hasDerivAt_id t).add
    (((hasDerivAt_id t).add_const (T.margin / 5)).mul (hs.const_sub 1))
  have e : deriv T.stretch t = 1 + (1 * (1 - smoothStep (-(2 * (T.margin / 5)))
      (-(T.margin / 5)) t) + (id t + T.margin / 5) *
      -deriv (smoothStep (-(2 * (T.margin / 5))) (-(T.margin / 5))) t) := h.deriv
  rw [e]
  have h1 := smoothStep_le_one (-(2 * (T.margin / 5))) (-(T.margin / 5)) t
  rcases le_or_gt t (-(T.margin / 5)) with ht | ht
  · have h2 := mul_nonneg_of_nonpos_of_nonpos (by simp only [id]; linarith :
      id t + T.margin / 5 ≤ 0) (neg_nonpos.2 (deriv_smoothStep_nonneg hab t))
    linarith
  · rw [deriv_smoothStep_of_gt hab ht]
    linarith

/-- The reparametrisation `stretch` of a tail is strictly increasing. -/
theorem strictMono_stretch : StrictMono T.stretch :=
  strictMono_of_deriv_pos fun t => lt_of_lt_of_le one_pos (T.one_le_deriv_stretch t)

/-- The derivative of the reparametrisation of the plane. -/
theorem hasFDerivAt_stretch (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, T.stretch q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv T.stretch q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  hasFDerivAt_fst.prodMk
    ((T.contDiff_stretch.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      hasFDerivAt_snd)

/-! ### The raised chart -/

/-- The depth of the raised tail. -/
def raiseDepth (T : D.Tail c) : ℝ :=
  (1 + T.depth + T.margin / 5) / 2

/-- The chart of the raised tail: the chart of the tail, reparametrised in the second coordinate
and retracted to the upper half of the cube. -/
def raiseChart (T : D.Tail c) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeeze true (T.chart (q.1, T.stretch q.2))

/-- The chart `raiseChart` of the raised tail is smooth. -/
theorem contDiff_raiseChart : ContDiff ℝ ∞ T.raiseChart :=
  (contDiff_squeeze true).comp
    (T.chart_contDiff.comp (contDiff_fst.prodMk (T.contDiff_stretch.comp contDiff_snd)))

/-- The reparametrisation `stretch` of a tail takes the height `-raiseDepth` to the height `-1 -
depth`. -/
theorem stretch_neg_raiseDepth : T.stretch (-T.raiseDepth) = -1 - T.depth := by
  have hm := T.margin_pos
  have hd := T.margin_lt
  rw [T.stretch_of_le (by unfold raiseDepth; linarith), raiseDepth]
  ring

/-- The reparametrisation `stretch` of a tail takes the height `1 / 2 - raiseDepth` to the height
`-depth`. -/
theorem stretch_half_sub_raiseDepth : T.stretch (1 / 2 - T.raiseDepth) = -T.depth := by
  have hm := T.margin_pos
  have hd := T.margin_lt
  rw [T.stretch_of_le (by unfold raiseDepth; linarith), raiseDepth]
  ring

/-- The reparametrisation `stretch` of a tail fixes `0`. -/
theorem stretch_zero : T.stretch 0 = 0 :=
  T.stretch_of_ge (by have := T.margin_pos; linarith)

/-- Where the reparametrisation has slope `2` and leads below the height `margin - depth`, the
raised chart is the vertical strip over the centre line, run at unit speed. -/
theorem raiseChart_of_le {q : ℝ × ℝ} (h1 : q.2 ≤ -(2 * (T.margin / 5)))
    (h2 : 2 * q.2 + T.margin / 5 < T.margin - T.depth) :
    T.raiseChart q = (1 / 2, T.shift + q.1, q.2 + T.raiseDepth) := by
  rw [raiseChart, T.stretch_of_le h1, T.chart_foot _ h2]
  simp only [squeeze, level, if_true, raiseDepth, Prod.mk.injEq, true_and]
  ring

/-- The derivative of the raised chart. -/
theorem fderiv_raiseChart (q : ℝ × ℝ) :
    fderiv ℝ T.raiseChart q = squeezeL.comp ((fderiv ℝ T.chart (q.1, T.stretch q.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv T.stretch q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
  ((hasFDerivAt_squeeze true _).comp q
    (((T.chart_contDiff.differentiable (by simp) _).hasFDerivAt).comp q
      (T.hasFDerivAt_stretch q))).fderiv

/-- The raised chart is an immersion wherever the chart is one at the reparametrised point. -/
theorem injective_fderiv_raiseChart {q : ℝ × ℝ}
    (hq : (q.1, T.stretch q.2) ∈ T.region ∨ T.stretch q.2 < T.margin - T.depth) :
    Injective (fderiv ℝ T.raiseChart q) := by
  rw [T.fderiv_raiseChart]
  refine squeezeL_injective.comp ((T.injective_fderiv_chart hq).comp ?_)
  intro v w h
  have h0 : deriv T.stretch q.2 ≠ 0 :=
    (lt_of_lt_of_le one_pos (T.one_le_deriv_stretch q.2)).ne'
  have h' : (v.1, deriv T.stretch q.2 * v.2) = (w.1, deriv T.stretch q.2 * w.2) := h
  rw [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (mul_left_cancel₀ h0 h'.2)

/-- The rate at which the height grows along the raised chart. -/
theorem fderiv_raiseChart_snd (q : ℝ × ℝ) :
    (fderiv ℝ T.raiseChart q (0, 1)).2.2 =
      deriv T.stretch q.2 * (fderiv ℝ T.chart (q.1, T.stretch q.2) (0, 1)).2.2 / 2 := by
  rw [T.fderiv_raiseChart]
  have e : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv T.stretch q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
        deriv T.stretch q.2 • ((0 : ℝ), (1 : ℝ)) := by
    show ((0 : ℝ), deriv T.stretch q.2 * 1) = deriv T.stretch q.2 • ((0 : ℝ), (1 : ℝ))
    simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e, map_smul,
    squeezeL_apply]
  simp only [Prod.smul_snd, smul_eq_mul]

/-- A point of the rectangle of the raised band is carried by the reparametrisation into the
rectangle of the band, or below it. -/
theorem stretch_mem {q : ℝ × ℝ}
    (hq : q ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ Icc (-T.raiseDepth) 0) :
    (q.1, T.stretch q.2) ∈ T.band ∨ T.stretch q.2 < -T.depth := by
  rcases lt_or_ge (T.stretch q.2) (-T.depth) with h | h
  · exact Or.inr h
  · refine Or.inl ⟨hq.1, h, ?_⟩
    rw [← T.stretch_zero]
    exact T.strictMono_stretch.monotone hq.2.2

/-- Above the lower edge of its rectangle the raised chart stays in the open cube. -/
theorem raiseChart_mem_openCube {q : ℝ × ℝ}
    (hq : q ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ Icc (-T.raiseDepth) 0)
    (hlt : -T.raiseDepth < q.2) : T.raiseChart q ∈ openCube := by
  have hm := T.margin_pos
  have hst : -1 - T.depth < T.stretch q.2 := by
    rw [← T.stretch_neg_raiseDepth]
    exact T.strictMono_stretch hlt
  rcases lt_or_ge (-T.depth) (T.stretch q.2) with h | h
  · refine squeeze_mem_openCube true (T.chart_mem_openCube _ ⟨hq.1, h.le, ?_⟩ h)
    rw [← T.stretch_zero]
    exact T.strictMono_stretch.monotone hq.2.2
  · rw [raiseChart, T.chart_foot _ (by show T.stretch q.2 < T.margin - T.depth; linarith)]
    have h1 := T.foot_pos
    have h2 := T.foot_lt
    have h3 := hq.1.1
    have h4 := hq.1.2
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [squeeze, level, if_true] <;> linarith

/-! ### The raised tail -/

/-- The raised tail: a tail of a coupon of a second diagram whose square is the square of the
given coupon retracted to the upper half of the cube. It is the retracted tail, continued by a
vertical strip from the height `1 / 2` to the bottom face. -/
def raise (T : D.Tail c) {D' : Diagram A' B'} (c' : Fin D'.graph.coupons)
    (hpl : D'.plaque c' = fun q => squeeze true (D.plaque c q))
    (hpos : ∀ x ∈ D'.legPos c' false, x < T.column - T.halfWidth) : D'.Tail c' where
  chart := T.raiseChart
  column := T.column
  halfWidth := T.halfWidth
  depth := T.raiseDepth
  shift := T.shift
  margin := T.margin / 5
  chart_contDiff := T.contDiff_raiseChart
  margin_pos := div_pos T.margin_pos (by norm_num)
  margin_lt := by
    have hm := T.margin_pos
    have hd := T.margin_lt
    unfold raiseDepth
    linarith
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := hpos
  column_lt := T.column_lt
  chart_eq q hq := by
    have hm := T.margin_pos
    rw [raiseChart, T.stretch_of_ge hq.le, T.chart_eq _ (by show -T.margin < q.2; linarith), hpl]
  chart_foot q hq := by
    have hm := T.margin_pos
    have hd := T.margin_lt
    unfold raiseDepth at hq
    exact T.raiseChart_of_le (by linarith) (by linarith)
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion q hq := by
    have hm := T.margin_pos
    refine T.injective_fderiv_raiseChart ?_
    rcases hq with hq | hq
    · rw [T.stretch_of_ge (by have := hq.2.1; linarith)]
      exact Or.inl (Or.inl hq)
    · rcases T.stretch_mem hq with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (by linarith)
  chart_mem_openCube q hq hlt := T.raiseChart_mem_openCube hq hlt

section Raise

variable {D' : Diagram A' B'} (c' : Fin D'.graph.coupons)
  (hpl : D'.plaque c' = fun q => squeeze true (D.plaque c q))
  (hpos : ∀ x ∈ D'.legPos c' false, x < T.column - T.halfWidth)

/-- The chart of the raised tail is the chart of the tail, reparametrised by `stretch` in the second
coordinate and retracted to the upper half of the cube by `squeeze true`. -/
@[simp]
theorem raise_chart (q : ℝ × ℝ) :
    (T.raise c' hpl hpos).chart q = squeeze true (T.chart (q.1, T.stretch q.2)) :=
  rfl

/-- The raised tail has the middle column of the tail. -/
@[simp]
theorem raise_column : (T.raise c' hpl hpos).column = T.column :=
  rfl

/-- The raised tail has the half-width of the tail. -/
@[simp]
theorem raise_halfWidth : (T.raise c' hpl hpos).halfWidth = T.halfWidth :=
  rfl

/-- The raised tail has the shift of the tail. -/
@[simp]
theorem raise_shift : (T.raise c' hpl hpos).shift = T.shift :=
  rfl

/-- The margin of the raised tail is a fifth of the margin of the tail. -/
@[simp]
theorem raise_margin : (T.raise c' hpl hpos).margin = T.margin / 5 :=
  rfl

/-- Below the height `1 / 2` the raised band is the vertical strip over the centre line, run at
unit speed. -/
theorem raise_chart_of_le {q : ℝ × ℝ} (hq : q.2 ≤ 1 / 2 - (T.raise c' hpl hpos).depth) :
    (T.raise c' hpl hpos).chart q =
      (1 / 2, T.shift + q.1, q.2 + (T.raise c' hpl hpos).depth) := by
  have hm := T.margin_pos
  have hd := T.margin_lt
  have hq' : q.2 ≤ 1 / 2 - (1 + T.depth + T.margin / 5) / 2 := hq
  exact T.raiseChart_of_le (by linarith) (by linarith)

/-- Above the height `1 / 2` the raised band is the retracted band: the reparametrisation
carries its rectangle into the rectangle of the band. -/
theorem raise_chart_mem {q : ℝ × ℝ} (hq : q ∈ (T.raise c' hpl hpos).band)
    (h : 1 / 2 - (T.raise c' hpl hpos).depth ≤ q.2) : (q.1, T.stretch q.2) ∈ T.band := by
  refine ⟨hq.1, ?_, ?_⟩
  · rw [← T.stretch_half_sub_raiseDepth]
    exact T.strictMono_stretch.monotone h
  · rw [← T.stretch_zero]
    exact T.strictMono_stretch.monotone hq.2.2

end Raise

/-- The raised tail descends if the tail does. -/
theorem IsMonotone.raise {T : D.Tail c} (hT : T.IsMonotone) {D' : Diagram A' B'}
    (c' : Fin D'.graph.coupons) (hpl : D'.plaque c' = fun q => squeeze true (D.plaque c q))
    (hpos : ∀ x ∈ D'.legPos c' false, x < T.column - T.halfWidth) :
    (T.raise c' hpl hpos).IsMonotone := by
  intro q hq
  have hm := T.margin_pos
  have h1 : 0 < deriv T.stretch q.2 := lt_of_lt_of_le one_pos (T.one_le_deriv_stretch q.2)
  have e : (fderiv ℝ (T.raise c' hpl hpos).chart q (0, 1)).2.2 =
      deriv T.stretch q.2 * (fderiv ℝ T.chart (q.1, T.stretch q.2) (0, 1)).2.2 / 2 :=
    T.fderiv_raiseChart_snd q
  rw [e]
  rcases T.stretch_mem hq with h | h
  · exact div_pos (mul_pos h1 (hT _ h)) two_pos
  · rw [T.fderiv_chart_of_lt (by show T.stretch q.2 < T.margin - T.depth; linarith)]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', mul_one]
    exact div_pos h1 two_pos

end Tail

end Diagram

end RibbonGraphB

end
