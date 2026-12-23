/-
Narrowing the bands of a system of tails of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Legs

/-!
# Narrower tails

The band of a tail of a coupon of a ribbon diagram can be narrowed around its middle column:
`RibbonGraphB.Diagram.Tail.narrow`, and `RibbonGraphB.Diagram.TailSystem.narrow` for a system of
tails. The continuations of the legs of the coupon then run down columns that are closer to the
middle column.

* `RibbonGraphB.Diagram.TailSystem.fan`: the compact plane set swept by the continuations of the
  legs of a coupon while their columns move to the middle column of the band. It contains the
  continuations of the legs for every narrower band.
* `RibbonGraphB.Diagram.TailSystem.IsFanClear`: the system of tails is clear with the fans in
  place of the continuations of the legs. Such a system is clear
  (`RibbonGraphB.Diagram.TailSystem.IsFanClear.isClear`) and stays so when its bands are narrowed
  (`RibbonGraphB.Diagram.TailSystem.IsFanClear.narrow`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- The half width `w`, cut off at the half width of the tail; the half width of the tail if `w`
is not positive. -/
def narrowWidth (w : ℝ) : ℝ :=
  if 0 < w then min w T.halfWidth else T.halfWidth

theorem narrowWidth_pos (w : ℝ) : 0 < T.narrowWidth w := by
  unfold narrowWidth
  split_ifs with h
  exacts [lt_min h T.halfWidth_pos, T.halfWidth_pos]

theorem narrowWidth_le (w : ℝ) : T.narrowWidth w ≤ T.halfWidth := by
  unfold narrowWidth
  split_ifs
  exacts [min_le_right _ _, le_rfl]

theorem narrowWidth_of_le {w : ℝ} (hw : 0 < w) (hle : w ≤ T.halfWidth) : T.narrowWidth w = w := by
  rw [narrowWidth, if_pos hw, min_eq_left hle]

/-- The tail with its band narrowed to the half width `w` around its middle column, for
`0 < w ≤ halfWidth`; the chart, the depth and the foot of the middle column are kept. A larger
`w` is cut off at the half width of the tail, and for `w ≤ 0` the tail is not changed. -/
def narrow (w : ℝ) : D.Tail c where
  chart := T.chart
  column := T.column
  halfWidth := T.narrowWidth w
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := T.chart_contDiff
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := T.narrowWidth_pos w
  column_pos := by linarith [T.column_pos, T.narrowWidth_le w]
  lt_column x hx := by linarith [T.lt_column x hx, T.narrowWidth_le w]
  column_lt := by linarith [T.column_lt, T.narrowWidth_le w]
  chart_eq := T.chart_eq
  chart_foot := T.chart_foot
  foot_pos := by linarith [T.foot_pos, T.narrowWidth_le w]
  foot_lt := by linarith [T.foot_lt, T.narrowWidth_le w]
  chart_immersion q hq := T.chart_immersion q <| hq.imp_right fun h =>
    ⟨⟨by linarith [h.1.1, T.narrowWidth_le w], by linarith [h.1.2, T.narrowWidth_le w]⟩, h.2⟩
  chart_mem_openCube q hq := T.chart_mem_openCube q
    ⟨⟨by linarith [hq.1.1, T.narrowWidth_le w], by linarith [hq.1.2, T.narrowWidth_le w]⟩, hq.2⟩

@[simp] theorem narrow_chart (w : ℝ) : (T.narrow w).chart = T.chart := rfl

@[simp] theorem narrow_column (w : ℝ) : (T.narrow w).column = T.column := rfl

@[simp] theorem narrow_depth (w : ℝ) : (T.narrow w).depth = T.depth := rfl

@[simp] theorem narrow_shift (w : ℝ) : (T.narrow w).shift = T.shift := rfl

@[simp] theorem narrow_margin (w : ℝ) : (T.narrow w).margin = T.margin := rfl

theorem narrow_halfWidth_le (w : ℝ) : (T.narrow w).halfWidth ≤ T.halfWidth :=
  T.narrowWidth_le w

theorem narrow_halfWidth {w : ℝ} (hw : 0 < w) (hle : w ≤ T.halfWidth) :
    (T.narrow w).halfWidth = w :=
  T.narrowWidth_of_le hw hle

/-- The band of the narrowed tail is a part of the band of the tail. -/
theorem band_narrow_subset (w : ℝ) : (T.narrow w).band ⊆ T.band := by
  rintro q ⟨⟨h1, h2⟩, h3⟩
  have h := T.narrowWidth_le w
  change T.column - T.narrowWidth w ≤ q.1 at h1
  change q.1 ≤ T.column + T.narrowWidth w at h2
  exact ⟨⟨by linarith, by linarith⟩, h3⟩

variable {T} in
/-- A narrowed descending tail descends. -/
theorem IsMonotone.narrow (h : T.IsMonotone) (w : ℝ) : (T.narrow w).IsMonotone := fun q hq =>
  h q (T.band_narrow_subset w hq)

end Tail

namespace TailSystem

variable (τ : D.TailSystem)

/-- The system of tails with the bands narrowed to the half widths `w c`
(`RibbonGraphB.Diagram.Tail.narrow`). -/
def narrow (w : Fin D.graph.coupons → ℝ) : D.TailSystem := fun c => (τ c).narrow (w c)

@[simp] theorem narrow_apply (w : Fin D.graph.coupons → ℝ) (c : Fin D.graph.coupons) :
    τ.narrow w c = (τ c).narrow (w c) := rfl

/-- The column towards which the continuation of a leg runs when the offset of its column from
the middle column of the band is scaled by `θ`. -/
def fanColumn (ℓ : D.graph.Leg) (θ : ℝ) : ℝ :=
  (τ ℓ.coupon).column + θ * (τ.legColumn ℓ - (τ ℓ.coupon).column)

@[simp] theorem fanColumn_one (ℓ : D.graph.Leg) : τ.fanColumn ℓ 1 = τ.legColumn ℓ := by
  simp [fanColumn]

@[simp] theorem fanColumn_zero (ℓ : D.graph.Leg) : τ.fanColumn ℓ 0 = (τ ℓ.coupon).column := by
  simp [fanColumn]

/-- The column of a leg for the narrowed bands: its offset from the middle column is scaled by
the ratio of the half widths. -/
theorem legColumn_narrow (w : Fin D.graph.coupons → ℝ) (ℓ : D.graph.Leg) :
    (τ.narrow w).legColumn ℓ =
      τ.fanColumn ℓ ((τ ℓ.coupon).narrowWidth (w ℓ.coupon) / (τ ℓ.coupon).halfWidth) := by
  have h := (τ ℓ.coupon).halfWidth_pos.ne'
  change (τ ℓ.coupon).column + (τ ℓ.coupon).narrowWidth (w ℓ.coupon) *
      ((2 * (τ.legIndex ℓ : ℝ) + 1 - (τ ℓ.coupon).numLegs) / (τ ℓ.coupon).numLegs) =
    (τ ℓ.coupon).column + (τ ℓ.coupon).narrowWidth (w ℓ.coupon) / (τ ℓ.coupon).halfWidth *
      ((τ ℓ.coupon).column + (τ ℓ.coupon).halfWidth *
        ((2 * (τ.legIndex ℓ : ℝ) + 1 - (τ ℓ.coupon).numLegs) / (τ ℓ.coupon).numLegs) -
          (τ ℓ.coupon).column)
  field_simp
  ring

/-- The fan of the coupon `c`: the plane set swept by the continuations of the legs of `c` in the
chart while their columns move to the middle column of the band. -/
def fan (c : Fin D.graph.coupons) : Set (ℝ × ℝ) :=
  ⋃ ℓ : D.graph.Leg, ⋃ (_ : ℓ.coupon = c),
    (fun z : ℝ × ℝ => D.legCurveAt ℓ (τ.fanColumn ℓ z.1) z.2) ''
      Icc (0 : ℝ) 1 ×ˢ Icc 0 (τ.legTime ℓ)

theorem isCompact_fan (c : Fin D.graph.coupons) : IsCompact (τ.fan c) := by
  refine isCompact_iUnion fun ℓ => isCompact_iUnion fun _ =>
    (isCompact_Icc.prod isCompact_Icc).image ?_
  have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ => τ.fanColumn ℓ z.1 :=
    contDiff_const.add (contDiff_fst.mul contDiff_const)
  unfold legCurveAt
  split_ifs
  · exact (contDiff_shiftCurve contDiff_const hp contDiff_snd).continuous
  · exact (contDiff_turnCurve _ _ contDiff_const hp contDiff_snd).continuous

/-- The continuations of the legs of a coupon lie in its fan. -/
theorem core_subset_fan (c : Fin D.graph.coupons) : τ.core c ⊆ τ.fan c := by
  intro q hq
  obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
  obtain ⟨rfl, s, hs, rfl⟩ := mem_iUnion.1 hq
  refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, (1, s), ⟨⟨zero_le_one, le_rfl⟩, hs⟩, ?_⟩⟩
  simp only [fanColumn_one]
  rfl

/-- The fan of a coupon for narrower bands is a part of its fan. -/
theorem fan_narrow_subset (w : Fin D.graph.coupons → ℝ) (c : Fin D.graph.coupons) :
    (τ.narrow w).fan c ⊆ τ.fan c := by
  intro q hq
  obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
  obtain ⟨rfl, ⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := mem_iUnion.1 hq
  have hpos := (τ ℓ.coupon).halfWidth_pos
  have hρ0 : 0 ≤ (τ ℓ.coupon).narrowWidth (w ℓ.coupon) / (τ ℓ.coupon).halfWidth :=
    div_nonneg ((τ ℓ.coupon).narrowWidth_pos _).le hpos.le
  have hρ1 : (τ ℓ.coupon).narrowWidth (w ℓ.coupon) / (τ ℓ.coupon).halfWidth ≤ 1 :=
    (div_le_one hpos).2 ((τ ℓ.coupon).narrowWidth_le _)
  refine mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl,
    (θ * ((τ ℓ.coupon).narrowWidth (w ℓ.coupon) / (τ ℓ.coupon).halfWidth), s),
    ⟨⟨mul_nonneg hθ.1 hρ0, mul_le_one₀ hθ.2 hρ0 hρ1⟩, hs⟩, ?_⟩⟩
  simp only
  congr 1
  simp only [fanColumn, legColumn_narrow, narrow_apply, Tail.narrow_column]
  ring

/-- A system of tails is clear for all narrower bands: no band meets a ribbon of the diagram, no
band meets the image of the fan of another coupon, and the chart of every coupon is injective on
the union of its band and its fan. -/
structure IsFanClear : Prop where
  strand_notMem : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∉ (τ c).chart '' (τ c).band
  disjoint : ∀ c c', c ≠ c' →
    Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' τ.fan c')
  injOn : ∀ c, InjOn (τ c).chart (τ.fan c ∪ (τ c).band)

variable {τ}

/-- A system of tails that is clear for all narrower bands is clear. -/
theorem IsFanClear.isClear (h : τ.IsFanClear) : τ.IsClear where
  strand_notMem := h.strand_notMem
  disjoint c c' hne := (h.disjoint c c' hne).mono_right (image_mono (τ.core_subset_fan c'))
  injOn c := (h.injOn c).mono (union_subset_union_left _ (τ.core_subset_fan c))

/-- Narrowing the bands keeps a system of tails clear for all narrower bands. -/
theorem IsFanClear.narrow (h : τ.IsFanClear) (w : Fin D.graph.coupons → ℝ) :
    (τ.narrow w).IsFanClear where
  strand_notMem c r s hs hmem :=
    h.strand_notMem c r s hs (image_mono ((τ c).band_narrow_subset (w c)) hmem)
  disjoint c c' hne := (h.disjoint c c' hne).mono
    (image_mono ((τ c).band_narrow_subset (w c))) (image_mono (τ.fan_narrow_subset w c'))
  injOn c := (h.injOn c).mono
    (union_subset_union (τ.fan_narrow_subset w c) ((τ c).band_narrow_subset (w c)))

end TailSystem

end Diagram

end RibbonGraphB

end
