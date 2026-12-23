/-
The picture near the bottom face of a diagram whose coupons are pushed to one height.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushSetting
import Canon.Lemmas.RibbonGraph.Pushdown.RowData
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Lemmas.RibbonGraph.TangleBridge.Param

/-!
# The picture of the pushed coupons

Over a window of heights around the pushed squares the pushed diagram shows a row: the ribbons
that end at the bottom face left of all feet, and for each coupon the descents of the legs of its
bottom base in the reversed order, the pushed square, and vertical legs below and above it.

## Main definitions

* `RibbonGraphB.Diagram.PushSetting.rowData`: the lists of this row.

## Main results

* `RibbonGraphB.Diagram.PushSetting.isOrdered`: the row is ordered.
* `RibbonGraphB.Diagram.PushSetting.isRowWindow`: the pushed diagram shows it.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown
open RibbonDiagramB (boundary ends rowY rowEnd signedObj)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of a planar ribbon over one height. -/
theorem mem_planarFigure_singleton_iff {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a : C × Bool}
    {l : ℝ} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (planarFigure {l} g a).1 ↔ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = ((1 / 2, g l, l), (x * outward a.2) • (0, deriv g l, 1),
        y • (1, 0, 0) + w • (0, deriv g l, 1), a.1) := by
  have hd : deriv (fun h => (((1 : ℝ) / 2, g h, h) : ℝ × ℝ × ℝ)) l = (0, deriv g l, 1) :=
    ((hasDerivAt_const l _).prodMk ((hg l).hasDerivAt.prodMk (hasDerivAt_id l))).deriv
  constructor
  · rintro ⟨s, rfl, x, hx, y, hy, w, rfl⟩
    exact ⟨x, hx, y, hy, w, by rw [hd]⟩
  · rintro ⟨x, hx, y, hy, w, rfl⟩
    exact ⟨l, rfl, x, hx, y, hy, w, by rw [hd]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A planar ribbon is the union of its points over single heights. -/
theorem mem_planarFigure_iff_exists_singleton {I : Set ℝ} {g : ℝ → ℝ} {a : C × Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (planarFigure I g a).1 ↔ z.1.2.2 ∈ I ∧ z ∈ (planarFigure {z.1.2.2} g a).1 := by
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    exact ⟨hs, s, rfl, x, hx, y, hy, w, rfl⟩
  · rintro ⟨hI, s, hs, h⟩
    rw [mem_singleton_iff] at hs
    exact ⟨s, hs ▸ hI, h⟩

namespace Diagram.PushSetting

variable {T : Diagram (boundary X) (boundary Y)} (S : PushSetting T)

/-- The lowest height of the window. -/
def lo : ℝ :=
  S.numbers.bot - 2 * S.numbers.scale

/-- The height of the pushed top bases. -/
def top : ℝ :=
  S.numbers.bot + S.numbers.scale

/-- The highest height of the window. -/
def hi : ℝ :=
  S.numbers.bot + 3 * S.numbers.scale

/-- The window lies low in the cube, around the pushed squares. -/
theorem window_bounds : 0 < S.lo ∧ S.lo < S.numbers.bot ∧ S.numbers.bot < S.top ∧
    S.top < S.hi ∧ S.hi ≤ 7 * S.numbers.margin / 8 ∧ S.hi < 1 := by
  have h1 := S.numbers.scale_lt
  have h2 := S.numbers.margin_le
  have h3 := S.numbers.margin_pos
  simp only [lo, top, hi, TailSystem.PushNumbers.bot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2]

/-- The position of a leg of a pushed square. -/
def straightPos (ℓ : T.graph.Leg) : ℝ :=
  (S.tails ℓ.coupon).shift + (S.numbers.sizes ℓ.coupon).straightY (T.legX ℓ)

/-- The descent of a leg of a bottom base, read in space. -/
def descentPos (ℓ : T.graph.Leg) (l : ℝ) : ℝ :=
  (S.tails ℓ.coupon).shift + S.descent ℓ (l - (S.tails ℓ.coupon).depth)

/-- The points of the pushed figure that come from the point at the height `h` of the straight
leg `ℓ`. -/
def legImage (ℓ : T.graph.Leg) (h : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (S.move (S.chart ℓ.coupon (0, T.legX ℓ, h)),
      fderiv ℝ S.move (S.chart ℓ.coupon (0, T.legX ℓ, h))
        ((a * outward (T.legLabel ℓ).2) •
          fderiv ℝ (S.chart ℓ.coupon) (0, T.legX ℓ, h) (0, 0, 1)),
      fderiv ℝ S.move (S.chart ℓ.coupon (0, T.legX ℓ, h))
        (b • fderiv ℝ (S.chart ℓ.coupon) (0, T.legX ℓ, h) (1, 0, 0) +
          e • fderiv ℝ (S.chart ℓ.coupon) (0, T.legX ℓ, h) (0, 0, 1)),
      (T.legLabel ℓ).1)}

/-- A pushed point of a straight leg is a point of the pushed figure. -/
theorem legImage_subset {ℓ : T.graph.Leg} {h : ℝ} (hh : h ∈ legHeights S.numbers.η ℓ.top) :
    S.legImage ℓ h ⊆ (S.straightened.figure.map S.move).1 := by
  rintro _ ⟨a, ha, b, hb, e, rfl⟩
  exact mem_image_of_mem _ ((S.tube ℓ.coupon _).2 ⟨ℓ, rfl, h, hh, a, ha, b, hb, e, rfl⟩).1

/-- A low pushed point of a straight leg in the window is a point of a planar ribbon with the
same height, position and slope, and conversely. -/
theorem legImage_eq {ℓ : T.graph.Leg} {h l d : ℝ} {g : ℝ → ℝ} {lab : C × Bool}
    (hg : Differentiable ℝ g) (hh : h ∈ legHeights S.numbers.η ℓ.top) (hl : l ≤ S.hi)
    (hpush : S.push ℓ.coupon (0, T.legX ℓ, h) =
      (0, g l - (S.tails ℓ.coupon).shift, l - (S.tails ℓ.coupon).depth))
    (hvel : fderiv ℝ (S.push ℓ.coupon) (0, T.legX ℓ, h) (0, 0, 1) = (0, deriv g l * d, d))
    (hlab : lab.1 = (T.legLabel ℓ).1)
    (hd : 0 < d * (outward (T.legLabel ℓ).2 * outward lab.2)) :
    S.legImage ℓ h = (planarFigure {l} g lab).1 := by
  have hv := TailSystem.LegWindows.legPoint_mem (τ := S.tails) ℓ S.numbers.η_pos hh
  have hlow : (S.push ℓ.coupon (0, T.legX ℓ, h)).2.2 <
      S.numbers.margin - (S.tails ℓ.coupon).depth := by
    rw [hpush]
    show l - _ < _
    linarith [S.window_bounds.2.2.2.2.1, S.numbers.margin_pos]
  obtain ⟨e1, e2⟩ := S.move_foot hv hlow
  obtain ⟨κ, hκ, hfront⟩ := (S.numbers.sizes ℓ.coupon).fderiv_pushMap_front S.ε_pos
    (S.ε_le_radius ℓ.coupon) (T.legX ℓ, h)
  have hp : S.move (S.chart ℓ.coupon (0, T.legX ℓ, h)) = (1 / 2, g l, l) := by
    rw [e1, hpush, footPoint]
    simp
  have hne : d ≠ 0 := fun h0 => by rw [h0, zero_mul] at hd; exact lt_irrefl _ hd
  have hσ : outward lab.2 * outward lab.2 = 1 := outward_mul_self _
  have hv1 : fderiv ℝ (S.push ℓ.coupon) (0, T.legX ℓ, h) (0, 0, 1) =
      d • (0, deriv g l, 1) := by
    rw [hvel]
    simp [mul_comm]
  have hv2 : fderiv ℝ (S.push ℓ.coupon) (0, T.legX ℓ, h) (1, 0, 0) = κ • (1, 0, 0) := by
    rw [show fderiv ℝ (S.push ℓ.coupon) (0, T.legX ℓ, h) (1, 0, 0) = (κ, 0, 0) from hfront]
    simp
  ext z
  simp only [legImage, mem_ofPred_eq, mem_planarFigure_singleton_iff hg, hp, hlab, map_add,
    map_smul, e2, hv1, hv2, smul_smul]
  constructor
  · rintro ⟨a, ha, b, hb, e, rfl⟩
    refine ⟨a * (d * (outward (T.legLabel ℓ).2 * outward lab.2)), mul_pos ha hd, b * κ,
      mul_pos hb hκ, e * d, ?_⟩
    rw [show a * (d * (outward (T.legLabel ℓ).2 * outward lab.2)) * outward lab.2 =
      a * outward (T.legLabel ℓ).2 * d * (outward lab.2 * outward lab.2) by ring, hσ, mul_one]
  · rintro ⟨x, hx, y, hy, w, rfl⟩
    refine ⟨x / (d * (outward (T.legLabel ℓ).2 * outward lab.2)), div_pos hx hd, y / κ,
      div_pos hy hκ, w / d, ?_⟩
    have h1 := outward_ne_zero (T.legLabel ℓ).2
    have h2 := outward_ne_zero lab.2
    simp only [div_mul_cancel₀ _ hκ.ne', div_mul_cancel₀ _ hne, Prod.mk.injEq, true_and, and_true]
    congr 1
    field_simp
    rw [sq, hσ]

/-- The hypotheses on a leg of a bottom base under which the lines are read. -/
theorem bottom_leg {ℓ : T.graph.Leg} (hℓ : ℓ.top = false) :
    T.legX ℓ ∈ Icc (0 : ℝ) 1 ∧
      T.legX ℓ ≤ (S.numbers.sizes ℓ.coupon).column - 2 * (S.numbers.sizes ℓ.coupon).width ∧
      S.ε ≤ (S.numbers.sizes ℓ.coupon).edge / 2 := by
  refine ⟨Ioo_subset_Icc_self (T.legPos_mem_Ioo _ _ (T.legX_mem_legPos ℓ)), ?_, ?_⟩
  · show T.legX ℓ ≤ (S.tails ℓ.coupon).column - 2 * ((S.tails ℓ.coupon).halfWidth / 2)
    linarith [S.windows.gap_lt_column ℓ hℓ, S.windows.gap_pos]
  · show S.ε ≤ S.numbers.η / 4 / 2
    linarith [S.ε_le]

/-- A height of the window, read in a tube, lies in the interior of the window of its push. -/
theorem mem_window {l : ℝ} (hl : l ∈ Icc S.lo S.hi) (c : Fin T.graph.coupons) :
    l - (S.tails c).depth ∈ Ioo ((S.numbers.sizes c).botHeight - 3 * (S.numbers.sizes c).scale)
      ((S.numbers.sizes c).botHeight + 4 * (S.numbers.sizes c).scale) := by
  rw [S.numbers.sizes_botHeight, S.numbers.sizes_scale]
  obtain ⟨h1, h2⟩ : S.numbers.bot - 2 * S.numbers.scale ≤ l ∧
      l ≤ S.numbers.bot + 3 * S.numbers.scale := hl
  constructor <;> linarith [S.numbers.scale_lt.1]

/-- The straight line of a leg. -/
theorem legImage_straight {ℓ : T.graph.Leg} {h l : ℝ} (hh : h ∈ legHeights S.numbers.η ℓ.top)
    (hl : l ≤ S.hi)
    (hpush : S.push ℓ.coupon (0, T.legX ℓ, h) =
      (0, (S.numbers.sizes ℓ.coupon).straightY (T.legX ℓ), l - (S.tails ℓ.coupon).depth))
    (hvel : ∃ d > (0 : ℝ), fderiv ℝ (S.push ℓ.coupon) (0, T.legX ℓ, h) (0, 0, 1) = (0, 0, d)) :
    S.legImage ℓ h = (planarFigure {l} (fun _ => S.straightPos ℓ) (T.legLabel ℓ)).1 := by
  obtain ⟨d, hd, hvel⟩ := hvel
  refine S.legImage_eq (d := d) (differentiable_const _) hh hl ?_ ?_ rfl ?_
  · rw [hpush, straightPos, add_sub_cancel_left]
  · rw [hvel, deriv_const, zero_mul]
  · rwa [outward_mul_self, mul_one]

/-- The descents are smooth. -/
theorem contDiff_descentPos {ℓ : T.graph.Leg} (hℓ : ℓ.top = false) :
    ContDiff ℝ ∞ (S.descentPos ℓ) :=
  contDiff_const.add ((S.isDescent ℓ hℓ).contDiff.comp (contDiff_id.sub contDiff_const))

/-- The descending line of a leg. -/
theorem legImage_descent {ℓ : T.graph.Leg} (hℓ : ℓ.top = false) {h l : ℝ}
    (hh : h ∈ legHeights S.numbers.η ℓ.top) (hl : l ≤ S.hi)
    (hpush : S.push ℓ.coupon (0, T.legX ℓ, h) =
      (0, S.descent ℓ (l - (S.tails ℓ.coupon).depth), l - (S.tails ℓ.coupon).depth))
    (hvel : ∃ d < (0 : ℝ), fderiv ℝ (S.push ℓ.coupon) (0, T.legX ℓ, h) (0, 0, 1) =
      (0, deriv (S.descent ℓ) (l - (S.tails ℓ.coupon).depth) * d, d)) :
    S.legImage ℓ h =
      (planarFigure {l} (S.descentPos ℓ) ((T.legLabel ℓ).1, !(T.legLabel ℓ).2)).1 := by
  obtain ⟨d, hd, hvel⟩ := hvel
  refine S.legImage_eq (d := d) ((S.contDiff_descentPos hℓ).differentiable (by simp)) hh hl ?_ ?_
    rfl ?_
  · rw [hpush, descentPos, add_sub_cancel_left]
  · rw [hvel, show S.descentPos ℓ =
      fun x => (S.tails ℓ.coupon).shift + S.descent ℓ (x - (S.tails ℓ.coupon).depth) from rfl,
      deriv_const_add, deriv_comp_sub_const]
  · rw [outward_not, mul_neg, outward_mul_self]
    linarith

/-- The pushed points of the legs of a bottom base in the window. -/
theorem bottom_cases {ℓ : T.graph.Leg} (hℓ : ℓ.top = false) {h : ℝ}
    (hh : h ∈ legHeights S.numbers.η ℓ.top)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ S.legImage ℓ h)
    (hl : z.1.2.2 ∈ Icc S.lo S.hi) :
    z ∈ (planarFigure (Icc S.lo S.numbers.bot) (fun _ => S.straightPos ℓ) (T.legLabel ℓ)).1 ∨
      z ∈ (planarFigure (Icc S.lo S.hi) (S.descentPos ℓ)
        ((T.legLabel ℓ).1, !(T.legLabel ℓ).2)).1 := by
  have hv := TailSystem.LegWindows.legPoint_mem (τ := S.tails) ℓ S.numbers.η_pos hh
  have hp : z.1 = S.move (S.chart ℓ.coupon (0, T.legX ℓ, h)) := by
    obtain ⟨a, -, b, -, e, rfl⟩ := hz
    rfl
  have e1 := (S.move_foot hv (S.lt_of_height_le hv
    (by rw [← hp]; exact hl.2.trans S.window_bounds.2.2.2.2.1))).1
  have hwz : (S.push ℓ.coupon (0, T.legX ℓ, h)).2.2 = z.1.2.2 - (S.tails ℓ.coupon).depth := by
    rw [hp, e1]
    simp [footPoint]
  obtain ⟨h0, h1⟩ : 0 ≤ -h ∧ -h < S.numbers.η := by
    simpa [legHeights, hℓ, outward, level] using hh
  obtain ⟨hy, hyc, hεe⟩ := S.bottom_leg hℓ
  have hzl : (S.numbers.sizes ℓ.coupon).botHeight + 4 * (S.numbers.sizes ℓ.coupon).scale < h := by
    rw [S.numbers.sizes_botHeight, S.numbers.sizes_scale]
    linarith [S.numbers.margin_lt_depth ℓ.coupon, S.numbers.scale_lt.2, S.numbers.η_lt,
      show S.numbers.bot = 3 * S.numbers.margin / 4 from rfl, S.numbers.margin_pos]
  rcases (S.numbers.sizes ℓ.coupon).line_below_cases S.ε_pos (S.numbers.hasRoom _) hεe hy hyc
    (S.isDescent ℓ hℓ) (z := h) (by linarith) hzl (hwz ▸ S.mem_window hl _) with
    ⟨l, hle, e, hvel⟩ | ⟨l, e, hvel⟩
  · obtain rfl : l = z.1.2.2 - (S.tails ℓ.coupon).depth := by
      rw [← hwz]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e).symm
    rw [S.numbers.sizes_botHeight] at hle
    refine Or.inl (mem_planarFigure_iff_exists_singleton.2 ⟨⟨hl.1, by linarith⟩, ?_⟩)
    rw [← S.legImage_straight hh hl.2 e hvel]
    exact hz
  · obtain rfl : l = z.1.2.2 - (S.tails ℓ.coupon).depth := by
      rw [← hwz]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e).symm
    refine Or.inr (mem_planarFigure_iff_exists_singleton.2 ⟨hl, ?_⟩)
    rw [← S.legImage_descent hℓ hh hl.2 e hvel]
    exact hz

/-- The pushed points of the legs of a top base in the window. -/
theorem top_case {ℓ : T.graph.Leg} (hℓ : ℓ.top = true) {h : ℝ}
    (hh : h ∈ legHeights S.numbers.η ℓ.top)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ S.legImage ℓ h)
    (hl : z.1.2.2 ∈ Icc S.lo S.hi) :
    z ∈ (planarFigure (Icc S.top S.hi) (fun _ => S.straightPos ℓ) (T.legLabel ℓ)).1 := by
  have hv := TailSystem.LegWindows.legPoint_mem (τ := S.tails) ℓ S.numbers.η_pos hh
  have hp : z.1 = S.move (S.chart ℓ.coupon (0, T.legX ℓ, h)) := by
    obtain ⟨a, -, b, -, e, rfl⟩ := hz
    rfl
  have e1 := (S.move_foot hv (S.lt_of_height_le hv
    (by rw [← hp]; exact hl.2.trans S.window_bounds.2.2.2.2.1))).1
  have hwz : (S.push ℓ.coupon (0, T.legX ℓ, h)).2.2 = z.1.2.2 - (S.tails ℓ.coupon).depth := by
    rw [hp, e1]
    simp [footPoint]
  obtain ⟨h0, -⟩ : 0 ≤ h - 1 ∧ h - 1 < S.numbers.η := by
    simpa [legHeights, hℓ, outward, level] using hh
  obtain ⟨l, hle, e, hvel⟩ := (S.numbers.sizes ℓ.coupon).line_above S.ε_pos (S.numbers.hasRoom _)
    (Ioo_subset_Icc_self (T.legPos_mem_Ioo _ _ (T.legX_mem_legPos ℓ))) (z := h) (by linarith)
    (hwz ▸ (S.mem_window hl _).2.le)
  obtain rfl : l = z.1.2.2 - (S.tails ℓ.coupon).depth := by
    rw [← hwz]
    exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e).symm
  rw [S.numbers.sizes_botHeight, S.numbers.sizes_scale] at hle
  refine mem_planarFigure_iff_exists_singleton.2 ⟨⟨?_, hl.2⟩, ?_⟩
  · show S.numbers.bot + S.numbers.scale ≤ _
    linarith
  · rw [← S.legImage_straight hh hl.2 e hvel]
    exact hz

/-- The line below a pushed square is taken by its leg. -/
theorem exists_below {ℓ : T.graph.Leg} (hℓ : ℓ.top = false)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (planarFigure (Icc S.lo S.numbers.bot) (fun _ => S.straightPos ℓ)
      (T.legLabel ℓ)).1) :
    ∃ h ∈ legHeights S.numbers.η ℓ.top, z ∈ S.legImage ℓ h := by
  obtain ⟨hI, hz⟩ := mem_planarFigure_iff_exists_singleton.1 hz
  have hhi : z.1.2.2 ≤ S.hi := by
    linarith [hI.2, S.window_bounds.2.2.1, S.window_bounds.2.2.2.1]
  obtain ⟨h, hh, e, hvel⟩ := (S.numbers.sizes ℓ.coupon).exists_straight_below S.ε_pos
    (S.numbers.hasRoom _) (S.bottom_leg hℓ).1 (l := z.1.2.2 - (S.tails ℓ.coupon).depth)
    ⟨(S.mem_window ⟨hI.1, hhi⟩ _).1.le, by rw [S.numbers.sizes_botHeight]; linarith [hI.2]⟩
  have hh' : h ∈ legHeights S.numbers.η ℓ.top := by
    obtain ⟨h0, h1⟩ : -(S.numbers.η / 4 / 2) - S.ε ≤ h ∧ h ≤ 0 := hh
    simp only [legHeights, hℓ, outward, level, Bool.false_eq_true, if_false, mem_ofPred_eq]
    constructor <;> linarith [S.ε_le, S.numbers.η_pos]
  exact ⟨h, hh', (S.legImage_straight hh' hhi e hvel).symm.subset hz⟩

/-- The line above a pushed square is taken by its leg. -/
theorem exists_above {ℓ : T.graph.Leg} (hℓ : ℓ.top = true)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (planarFigure (Icc S.top S.hi) (fun _ => S.straightPos ℓ) (T.legLabel ℓ)).1) :
    ∃ h ∈ legHeights S.numbers.η ℓ.top, z ∈ S.legImage ℓ h := by
  obtain ⟨hI, hz⟩ := mem_planarFigure_iff_exists_singleton.1 hz
  have hlo : S.lo ≤ z.1.2.2 := by
    linarith [hI.1, S.window_bounds.2.1, S.window_bounds.2.2.1]
  obtain ⟨h, hh, e, hvel⟩ := (S.numbers.sizes ℓ.coupon).exists_straight_above S.ε_pos
    (S.numbers.hasRoom _) (Ioo_subset_Icc_self (T.legPos_mem_Ioo _ _ (T.legX_mem_legPos ℓ)))
    (l := z.1.2.2 - (S.tails ℓ.coupon).depth) ⟨by
      rw [S.numbers.sizes_botHeight, S.numbers.sizes_scale]
      linarith [show S.numbers.bot + S.numbers.scale ≤ z.1.2.2 from hI.1],
      (S.mem_window ⟨hlo, hI.2⟩ _).2.le⟩
  have hh' : h ∈ legHeights S.numbers.η ℓ.top := by
    obtain ⟨h0, h1⟩ : 1 ≤ h ∧ h ≤ 1 + S.numbers.η / 4 / 2 + S.ε := hh
    simp only [legHeights, hℓ, outward, level, if_true, mem_ofPred_eq]
    constructor <;> linarith [S.ε_le, S.numbers.η_pos]
  exact ⟨h, hh', (S.legImage_straight hh' hI.2 e hvel).symm.subset hz⟩

/-- A descending line is taken by its leg. -/
theorem exists_descending {ℓ : T.graph.Leg} (hℓ : ℓ.top = false)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (planarFigure (Icc S.lo S.hi) (S.descentPos ℓ)
      ((T.legLabel ℓ).1, !(T.legLabel ℓ).2)).1) :
    ∃ h ∈ legHeights S.numbers.η ℓ.top, z ∈ S.legImage ℓ h := by
  obtain ⟨hI, hz⟩ := mem_planarFigure_iff_exists_singleton.1 hz
  obtain ⟨hy, hyc, hεe⟩ := S.bottom_leg hℓ
  obtain ⟨h, hh, e, hvel⟩ := (S.numbers.sizes ℓ.coupon).exists_descending S.ε_pos
    (S.numbers.hasRoom _) hεe hy hyc (S.isDescent ℓ hℓ) (S.mem_window hI _)
  have hh' : h ∈ legHeights S.numbers.η ℓ.top := by
    obtain ⟨h0, h1⟩ : -(S.numbers.η / 4 / 2) - S.ε ≤ h ∧ h ≤ 0 := hh
    simp only [legHeights, hℓ, outward, level, Bool.false_eq_true, if_false, mem_ofPred_eq]
    constructor <;> linarith [S.ε_le, S.numbers.η_pos]
  exact ⟨h, hh', (S.legImage_descent hℓ hh' hI.2 e hvel).symm.subset hz⟩

/-! ### The lists -/

/-- The labelled lines next to a pushed base of a coupon, from the left. -/
def straightLines (c : Fin T.graph.coupons) (top : Bool) : List ((C × Bool) × (ℝ → ℝ)) :=
  List.ofFn fun i : Fin (T.graph.legs c top).length =>
    (T.legLabel ⟨c, top, i⟩, fun _ => S.straightPos ⟨c, top, i⟩)

/-- The labelled descents of the legs of a bottom base, from the left. -/
def descendingLines (c : Fin T.graph.coupons) : List ((C × Bool) × (ℝ → ℝ)) :=
  List.ofFn fun i : Fin (T.graph.legs c false).length =>
    (((T.legLabel ⟨c, false, i.rev⟩).1, !(T.legLabel ⟨c, false, i.rev⟩).2),
      S.descentPos ⟨c, false, i.rev⟩)

/-- The labelled ribbons that end at the bottom face. -/
def faceLines (X : FreeMonoidalCategory (C × Bool)) : List ((C × Bool) × (ℝ → ℝ)) :=
  List.ofFn fun j => (rowEnd X j, fun _ => rowY X j)

/-- The objects of the lines next to a base are those of the base. -/
theorem map_signedObj_straightLines (c : Fin T.graph.coupons) (top : Bool) :
    ((S.straightLines c top).map Prod.fst).map signedObj =
      (T.graph.legs c top).map (T.graph.legColour T.colouring.ribbon !top) := by
  refine List.ext_getElem (by simp [straightLines]) fun i h₁ h₂ => ?_
  simp only [straightLines, List.getElem_map, List.getElem_ofFn, legColour, legLabel, legEnd,
    List.get_eq_getElem]
  cases T.graph.upward _ (!top) <;> rfl

/-- The lists of the row of the pushed coupons. -/
def rowData : RowData C T.graph.coupons where
  through c := (if (c : ℕ) = 0 then faceLines X else []) ++ S.descendingLines c
  below c := S.straightLines c false
  above c := S.straightLines c true
  left c := (S.tails c).shift + (S.numbers.sizes c).straightY 0
  right c := (S.tails c).shift + (S.numbers.sizes c).straightY 1
  coupon c := eqToHom (congrArg tensorList (S.map_signedObj_straightLines c false)) ≫
    T.colouring.coupon c ≫
      eqToHom (congrArg tensorList (S.map_signedObj_straightLines c true)).symm

/-- The straight lines of a coupon increase between the edges of its square. -/
theorem straightLines_values (c : Fin T.graph.coupons) (top : Bool) (h : ℝ) :
    (RowData.values (S.straightLines c top) h).Pairwise (· < ·) ∧
      ∀ x ∈ RowData.values (S.straightLines c top) h,
        x ∈ Ioo (S.rowData.left c) (S.rowData.right c) := by
  have hs : 0 < S.numbers.scale := S.numbers.scale_lt.1
  have hmono : ∀ {y y' : ℝ}, y < y' →
      (S.numbers.sizes c).straightY y < (S.numbers.sizes c).straightY y' := fun {y y'} hyy => by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hyy (S.numbers.sizes c).column)
      (S.numbers.sizes c).scale_pos
    simp only [PushSizes.straightY]
    linarith
  simp only [RowData.values, straightLines, List.map_ofFn, List.pairwise_ofFn, Function.comp_apply,
    List.mem_ofFn, straightPos, forall_exists_index]
  refine ⟨fun i j hij => by linarith [hmono (T.legX_lt_legX hij)], ?_⟩
  rintro _ i rfl
  obtain ⟨h0, h1⟩ := T.legPos_mem_Ioo _ _ (T.legX_mem_legPos ⟨c, top, i⟩)
  exact ⟨by simp only [rowData]; linarith [hmono h0], by simp only [rowData]; linarith [hmono h1]⟩

/-- The edges of a pushed square lie between the bounds of its foot. -/
theorem edges_mem (c : Fin T.graph.coupons) :
    (S.tails c).shift + (S.tails c).column - (S.tails c).halfWidth < S.rowData.left c ∧
      S.rowData.right c < (S.tails c).shift + (S.tails c).column + (S.tails c).halfWidth ∧
      S.rowData.left c < S.rowData.right c := by
  have hk := S.numbers.scale_lt.1
  have hc0 := (S.tails c).column_pos
  have hc1 := (S.tails c).column_lt
  have hw := (S.tails c).halfWidth_pos
  have hle : S.numbers.scale < (S.tails c).halfWidth := by
    have := mul_le_of_le_one_left S.numbers.ratio_pos.le
      (show S.numbers.ratio' ≤ 1 by linarith [S.numbers.ratio'_le])
    rw [TailSystem.PushNumbers.scale]
    linarith [S.numbers.ratio_lt_width c]
  have h1 := mul_lt_of_lt_one_right hk (show (S.tails c).column < 1 by linarith)
  have h2 := mul_pos hk (show 0 < (S.tails c).column by linarith)
  simp only [rowData, PushSizes.straightY, S.numbers.sizes_scale,
    show (S.numbers.sizes c).column = (S.tails c).column from rfl]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The descents of a coupon increase left of its square inside the bounds of its foot. -/
theorem descendingLines_values (c : Fin T.graph.coupons) {h : ℝ} (hh : h ∈ Icc S.lo S.hi) :
    (RowData.values (S.descendingLines c) h).Pairwise (· < ·) ∧
      ∀ x ∈ RowData.values (S.descendingLines c) h,
        x ∈ Ioo ((S.tails c).shift + (S.tails c).column - (S.tails c).halfWidth)
          (S.rowData.left c) := by
  have hw := Ioo_subset_Icc_self (S.mem_window hh c)
  simp only [RowData.values, descendingLines, List.map_ofFn, List.pairwise_ofFn,
    Function.comp_apply, List.mem_ofFn, descentPos, forall_exists_index]
  refine ⟨fun i j hij => ?_, ?_⟩
  · obtain ⟨-, hyc, hεe⟩ := S.bottom_leg (ℓ := ⟨c, false, i.rev⟩) rfl
    have := PushSizes.IsDescent.lt S.ε_pos (S.numbers.hasRoom c) hεe
      (T.legX_lt_legX (Fin.rev_lt_rev.2 hij)) hyc (S.isDescent ⟨c, false, j.rev⟩ rfl)
      (S.isDescent ⟨c, false, i.rev⟩ rfl) hw
    linarith
  · rintro _ i rfl
    obtain ⟨-, hyc, hεe⟩ := S.bottom_leg (ℓ := ⟨c, false, i.rev⟩) rfl
    obtain ⟨h1, h2⟩ := PushSizes.IsDescent.mem_Ioo S.ε_pos (S.numbers.hasRoom c) hεe hyc
      (S.isDescent ⟨c, false, i.rev⟩ rfl) hw
    have hk := S.numbers.scale_lt.1
    have := mul_lt_of_lt_one_right hk
      (show (S.tails c).column < 1 by linarith [(S.tails c).column_lt, (S.tails c).halfWidth_pos])
    simp only [rowData, PushSizes.straightY, S.numbers.sizes_scale] at h2 ⊢
    refine ⟨?_, ?_⟩
    · have h1' : (S.tails c).column - 2 * ((S.tails c).halfWidth / 2) <
        S.descent ⟨c, false, i.rev⟩ (h - (S.tails c).depth) := h1
      linarith
    · show _ < (S.tails c).shift + ((S.tails c).column +
        S.numbers.scale * (0 - (S.tails c).column))
      have h2' : S.descent ⟨c, false, i.rev⟩ (h - (S.tails c).depth) <
        (S.tails c).column - S.numbers.scale := h2
      linarith

/-- **The row is ordered.** -/
theorem isOrdered :
    S.rowData.picture.IsOrdered S.lo S.numbers.bot S.top S.hi := by
  obtain ⟨-, w1, w2, w3, -, -⟩ := S.window_bounds
  set lb : Fin T.graph.coupons → ℝ := fun c => if (c : ℕ) = 0 then 0 else
    (S.tails c).shift + (S.tails c).column - (S.tails c).halfWidth with hlb
  have hlb0 : ∀ c, 0 ≤ lb c ∧
      lb c ≤ (S.tails c).shift + (S.tails c).column - (S.tails c).halfWidth := fun c => by
    have := (S.tails c).foot_pos
    simp only [hlb]
    split_ifs <;> constructor <;> linarith
  refine S.rowData.isOrdered w1 w2 w3
    (ub := fun c => (S.tails c).shift + (S.tails c).column + (S.tails c).halfWidth)
    (lb := lb) (fun k k' hkk => ?_) (fun c => (hlb0 c).1) (fun c => (S.tails c).foot_lt.le)
    (fun c => ⟨(hlb0 c).2.trans_lt (S.edges_mem c).1, (S.edges_mem c).2⟩) (fun c p hp => ?_)
    (fun c h hh => ?_) (fun c h _ => S.straightLines_values c false h)
    (fun c h _ => S.straightLines_values c true h)
  · have hne : (k' : ℕ) ≠ 0 := by
      have : (k : ℕ) < k' := hkk
      omega
    simp only [hlb, if_neg hne]
    exact (S.order k k' hkk).le
  · simp only [rowData, List.mem_append, straightLines, descendingLines, faceLines,
      List.mem_ofFn] at hp
    rcases hp with ((hp | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · split_ifs at hp
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
        exact contDiff_const
      · simp at hp
    · exact S.contDiff_descentPos rfl
    · exact contDiff_const
    · exact contDiff_const
  · obtain ⟨hd1, hd2⟩ := S.descendingLines_values c hh
    simp only [rowData, RowData.values, List.map_append, List.pairwise_append]
    split_ifs with h0
    · simp only [hlb, if_pos h0, faceLines, List.map_ofFn, List.pairwise_ofFn, List.mem_append,
        Function.comp_apply, List.mem_ofFn]
      refine ⟨⟨fun i j hij => RibbonDiagramB.strictMono_rowY X hij, hd1, ?_⟩, ?_⟩
      · rintro _ ⟨j, rfl⟩ y hy
        exact (S.left_of_feet c j).trans (hd2 y hy).1
      · rintro x (⟨j, rfl⟩ | hx)
        · exact ⟨(RibbonDiagramB.rowY_mem X j).1,
            (S.left_of_feet c j).trans (S.edges_mem c).1⟩
        · have := (S.tails c).foot_pos
          exact ⟨by linarith [(hd2 x hx).1], (hd2 x hx).2⟩
    · simp only [hlb, if_neg h0, List.map_nil, List.Pairwise.nil, true_and, List.nil_append,
        List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hd1, hd2⟩

/-- A pushed square is the square of the row. -/
theorem move_plaque (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    S.move (T.plaque c q) = S.rowData.picture.square S.numbers.bot S.top c q := by
  obtain ⟨⟨hq0, hq1⟩, hq2, hq3⟩ := hq
  have hε := S.ε_pos
  have he := (S.numbers.sizes c).edge_pos
  have hb := S.numbers.sizes_botHeight c
  have hG : S.push c (0, q.1, q.2) = (0, (S.numbers.sizes c).straightY q.1,
      S.numbers.bot - (S.tails c).depth + S.numbers.scale * q.2) := by
    rw [push, (S.numbers.sizes c).pushMap_square hε (S.ε_le_radius c)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, mul_zero,
      mul_zero, ← hb]
    simp only [PushSizes.straightY, PushSizes.scale, PushSizes.botHeight,
      TailSystem.PushNumbers.scale, show (S.numbers.sizes c).ratio = S.numbers.ratio from rfl,
      show (S.numbers.sizes c).ratio' = S.numbers.ratio' from rfl, Prod.mk.injEq, true_and]
    constructor <;> ring
  have hlow : (S.push c (0, q.1, q.2)).2.2 < S.numbers.margin - (S.tails c).depth := by
    rw [hG]
    have := mul_le_of_le_one_right S.numbers.scale_lt.1.le hq3
    show S.numbers.bot - _ + _ < _
    linarith [S.numbers.scale_lt.2, show S.numbers.bot = 3 * S.numbers.margin / 4 from rfl,
      S.numbers.margin_pos]
  rw [← (S.tails c).chart_eq_plaque ⟨⟨hq0, hq1⟩, hq2, hq3⟩, ← frontTube_zero (S.tails c).chart q]
  show S.move (S.chart c (0, q.1, q.2)) = _
  rw [(S.move_foot (S.square_mem c ⟨⟨hq0, hq1⟩, hq2, hq3⟩) hlow).1, hG, footPoint]
  simp only [RowPicture.square, RowData.picture, rowData, PushSizes.straightY, top,
    Prod.mk_add_mk, zero_add, Prod.mk.injEq, true_and]
  constructor <;> ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Transporting the ends of a morphism keeps its arrow. -/
theorem arrow_mk_eqToHom_comp {a b a' b' : C} (h : a' = a) (h' : b = b') (f : a ⟶ b) :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

/-- **The pushed diagram shows the row.** -/
theorem isRowWindow (hpos : 0 < T.graph.coupons) {T' : Diagram (boundary X) (boundary Y)}
    (hT' : T'.figure = S.straightened.figure.map S.move) :
    T'.IsRowWindow S.rowData.picture S.lo S.numbers.bot S.top S.hi := by
  obtain ⟨wlo, w1, w2, w3, w4, -⟩ := S.window_bounds
  refine ⟨fun z => ?_, ?_⟩
  · rw [hT', RowData.mem_figure_iff]
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hh⟩
      by_cases hin : ∃ c, z₀.1 ∈ S.chart c '' S.tubeSet c
      · obtain ⟨c, hc⟩ := hin
        obtain ⟨ℓ, rfl, h, hhℓ, a, ha, b, hb, e, rfl⟩ := (S.tube c z₀).1 ⟨hz₀, hc⟩
        have hz := show _ ∈ S.legImage ℓ h from ⟨a, ha, b, hb, e, rfl⟩
        obtain ⟨cc, tp, i⟩ := ℓ
        cases tp with
        | false =>
          rcases S.bottom_cases rfl hhℓ hz hh with hm | hm
          · exact ⟨cc, Or.inr (Or.inl ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hm⟩)⟩
          · exact ⟨cc, Or.inl ⟨(((T.legLabel ⟨cc, false, i⟩).1, !(T.legLabel ⟨cc, false, i⟩).2),
              S.descentPos ⟨cc, false, i⟩), List.mem_append_right _
              (List.mem_ofFn.2 ⟨i.rev, by simp [Fin.rev_rev]⟩), hm⟩⟩
        | true =>
          exact ⟨cc, Or.inr (Or.inr ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, S.top_case rfl hhℓ hz hh⟩)⟩
      · obtain ⟨e1, e2⟩ := S.move_outside (not_exists.1 hin)
        simp only [e1, e2] at hh ⊢
        have hcyl := (S.low_figure z₀ (by linarith [hh.2, S.numbers.margin_pos])).1 hz₀
        obtain ⟨j, hj⟩ := (RibbonDiagramB.mem_cylinder_boundary_iff X).1 hcyl
        refine ⟨⟨0, hpos⟩, Or.inl ⟨(rowEnd X j, fun _ => rowY X j),
          List.mem_append_left _ ?_, ?_⟩⟩
        · rw [if_pos rfl]
          exact List.mem_ofFn.2 ⟨j, rfl⟩
        · obtain ⟨t, -, x, hx, y, hy, w, rfl⟩ := hj
          exact ⟨t, hh, x, hx, y, hy, w, rfl⟩
    · have hmem : ∀ {I : Set ℝ} {g : ℝ → ℝ} {a : C × Bool}, I ⊆ Icc S.lo S.hi →
          z ∈ (planarFigure I g a).1 → z.1.2.2 ∈ Icc S.lo S.hi :=
        fun hI hz => hI (mem_planarFigure_iff_exists_singleton.1 hz).1
      rintro ⟨c, ⟨p, hp, hz⟩ | ⟨p, hp, hz⟩ | ⟨p, hp, hz⟩⟩
      · refine ⟨?_, hmem subset_rfl hz⟩
        rcases List.mem_append.1 hp with hp | hp
        · split_ifs at hp
          swap
          · simp at hp
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
          have hh := hmem subset_rfl hz
          have hm : z.1.2.2 ≤ S.numbers.margin := by linarith [hh.2, S.numbers.margin_pos]
          have hcyl : z ∈ (boundary X).cylinder.1 := by
            obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := hz
            exact (RibbonDiagramB.mem_cylinder_boundary_iff X).2
              ⟨j, t, ⟨by linarith [ht.1], by linarith [ht.2, S.numbers.margin_le,
                S.numbers.margin_pos]⟩, x, hx, y, hy, w, rfl⟩
          have hE := (S.low_figure z hm).2 hcyl
          obtain ⟨e1, e2⟩ := S.move_outside (p := z.1) fun c' hc' => by
            obtain ⟨ℓ, rfl, h, hhℓ, a, ha, b, hb, e, rfl⟩ := (S.tube c' z).1 ⟨hE, hc'⟩
            refine absurd (S.high ℓ.coupon (0, T.legX ℓ, h) ?_) (not_lt.2 hm)
            refine Metric.mem_thickening_iff.2
              ⟨(0, T.legX ℓ, level ℓ.top), ⟨rfl, T.legBase_mem_unitSquare ℓ⟩, ?_⟩
            rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq]
            refine max_lt S.numbers.η_pos (max_lt S.numbers.η_pos ?_)
            obtain ⟨h0, h1⟩ := hhℓ
            cases ht : ℓ.top <;>
              simp only [ht, outward, level, Bool.false_eq_true, if_false, if_true] at h0 h1 ⊢ <;>
              rw [abs_lt] <;> constructor <;> linarith
          exact ⟨z, hE, by simp [e1, e2]⟩
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
          obtain ⟨h, hh, hm⟩ := S.exists_descending (ℓ := ⟨c, false, i.rev⟩) rfl hz
          exact S.legImage_subset hh hm
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨h, hh, hm⟩ := S.exists_below (ℓ := ⟨c, false, i⟩) rfl hz
        exact ⟨S.legImage_subset hh hm, hmem (Icc_subset_Icc le_rfl (by linarith)) hz⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        obtain ⟨h, hh, hm⟩ := S.exists_above (ℓ := ⟨c, true, i⟩) rfl hz
        exact ⟨S.legImage_subset hh hm, hmem (Icc_subset_Icc (by linarith) le_rfl) hz⟩
  · rw [hT']
    show (fun w => (S.move ∘ w.1, w.2)) '' (range fun c =>
      (unitSquare.domRestrict (T.plaque c), Arrow.mk (T.colouring.coupon c))) = range fun c =>
        (unitSquare.domRestrict (S.rowData.picture.square S.numbers.bot S.top c),
          Arrow.mk (S.rowData.coupon c))
    rw [← range_comp]
    refine congrArg range (funext fun c => Prod.ext (funext fun q => ?_) ?_)
    · exact S.move_plaque c q.2
    · exact (arrow_mk_eqToHom_comp _ _ _).symm

end Diagram.PushSetting

end RibbonGraphB

end
