/-
The raised tails of a ribbon diagram retracted to the upper half of the cube form a clear system.
-/
import Canon.Lemmas.RibbonGraph.Tail.Raise
import Canon.Lemmas.RibbonGraph.Tail.Follow
import Canon.Lemmas.RibbonGraph.TailExists.Width

/-!
# Raised systems of tails

Let `D'` be a ribbon diagram that consists of a ribbon diagram `D` retracted to the upper half
of the cube and of vertical ribbons through the lower half under the bottom ends of `D`. A
system of tails of `D` that is clear for all narrower bands, and whose feet lie on the right of
the bottom ends of `D`, gives such a system of tails of `D'`: the raised tails.

In the chart of a coupon the raised band and the plane curves of the continuations of the legs
are carried by the reparametrisation `Tail.stretch` into the band and the plane curves of the
given system, or below the lower edge of the band, where the chart is the vertical plane over
the centre line. The clauses of clearness follow from those of the given system, because the
chart of a tail is above the bottom face on its region and below it further down.

## Main statements

* `RibbonGraphB.Diagram.TailSystem.IsRaise`: a system of tails of `D'` consists of the raised
  tails of a system of tails of `D`.
* `RibbonGraphB.Diagram.TailSystem.IsRaise.isFanClear`, `IsRaise.isClear`: the raised system is
  clear (for all narrower bands) if the given system is.
* `RibbonGraphB.Diagram.TailSystem.IsRaise.exists_chart_of_le`,
  `IsRaise.half_lt_chart_height`: up to a height above `1 / 2` the raised bands are vertical
  strips over the centre line, and above these strips they lie in the upper half of the cube.
* `RibbonGraphB.Diagram.TailSystem.exists_raise`: the raised system exists.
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

/-- At the lower edge of the band and below it, the chart of a tail is the vertical plane over
the centre line. -/
theorem chart_of_le {p : ℝ × ℝ} (hp : p.2 ≤ -T.depth) :
    T.chart p = (1 / 2, T.shift + p.1, p.2 + T.depth) :=
  T.chart_foot p (by have := T.margin_pos; linarith)

/-- On the unit square and the band, away from the lower edge of the band, the chart of a tail
is above the bottom face. -/
theorem chart_height_pos {p : ℝ × ℝ} (hp : p ∈ T.region) (h : p.2 ≠ -T.depth) :
    0 < (T.chart p).2.2 := by
  rcases hp with hp | hp
  · rw [T.chart_eq_plaque hp]
    exact (D.plaque_mem_openCube c p hp).2.1
  · exact (T.chart_mem_openCube p hp (lt_of_le_of_ne hp.2.1 (Ne.symm h))).2.1

/-- On the unit square and the band the chart of a tail is not below the bottom face. -/
theorem chart_height_nonneg {p : ℝ × ℝ} (hp : p ∈ T.region) : 0 ≤ (T.chart p).2.2 := by
  by_cases h : p.2 = -T.depth
  · rw [T.chart_of_le h.le, h]
    simp
  · exact (T.chart_height_pos hp h).le

end Tail

namespace TailSystem

/-- **The continuation of a leg under the reparametrisation.** Let the continuation of a leg in
the chart of its coupon run down a column `p` for the time that the raised tail gives it. The
reparametrisation carries each of its points to a point that it passes in the time that the
tail gives it, or below the point at which it reaches the lower edge of the band. -/
theorem stretch_legCurveAt (τ : D.TailSystem) (ℓ : D.graph.Leg) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hpx : ℓ.top = false → D.legX ℓ ≤ p) {s : ℝ}
    (hs : s ∈ Icc 0 (D.legTimeAt ℓ + (τ ℓ.coupon).raiseDepth)) :
    (∃ t ∈ Icc 0 (τ.legTime ℓ),
        ((D.legCurveAt ℓ p s).1, (τ ℓ.coupon).stretch (D.legCurveAt ℓ p s).2) =
          D.legCurveAt ℓ p t) ∨
      ((τ ℓ.coupon).stretch (D.legCurveAt ℓ p s).2 < -(τ ℓ.coupon).depth ∧
        ((D.legCurveAt ℓ p s).1, -(τ ℓ.coupon).depth) = D.legCurveAt ℓ p (τ.legTime ℓ)) := by
  have hd := (τ ℓ.coupon).depth_pos
  have ht0 := D.legTimeAt_nonneg ℓ
  have hT := τ.legTime_eq_legTimeAt ℓ
  rcases le_or_gt s (D.legTimeAt ℓ) with hle | hlt
  · have hsq := D.legCurveAt_mem_unitSquare ℓ hp hpx ⟨hs.1, hle⟩
    refine Or.inl ⟨s, ⟨hs.1, by linarith⟩, ?_⟩
    rw [(τ ℓ.coupon).stretch_of_ge
      (by have := hsq.2.1; have := (τ ℓ.coupon).margin_pos; linarith)]
  · rw [D.legCurveAt_of_ge ℓ p hlt.le]
    have hy0 : (τ ℓ.coupon).stretch (D.legTimeAt ℓ - s) ≤ 0 := by
      rw [← (τ ℓ.coupon).stretch_zero]
      exact (τ ℓ.coupon).strictMono_stretch.monotone (by linarith)
    rcases lt_or_ge ((τ ℓ.coupon).stretch (D.legTimeAt ℓ - s)) (-(τ ℓ.coupon).depth)
      with h1 | h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [D.legCurveAt_of_ge ℓ p (by linarith), hT]
      simp
    · refine Or.inl ⟨D.legTimeAt ℓ - (τ ℓ.coupon).stretch (D.legTimeAt ℓ - s),
        ⟨by linarith, by linarith⟩, ?_⟩
      rw [D.legCurveAt_of_ge ℓ p (by linarith)]
      simp

variable {D' : Diagram A' B'}

/-- `τ'.IsRaise τ ι`: the system of tails `τ'` of a diagram `D'` consists of the raised tails of
the system `τ` of `D`, along the correspondence `ι` of the coupons: the chart of every tail of
`τ'` is the raised chart of the tail of `τ`, with the same column, width and shift and the depth
of the raised tail. -/
structure IsRaise (τ' : D'.TailSystem) (τ : D.TailSystem)
    (ι : Fin D.graph.coupons ≃ Fin D'.graph.coupons) : Prop where
  chart : ∀ c, (τ' (ι c)).chart = (τ c).raiseChart
  column : ∀ c, (τ' (ι c)).column = (τ c).column
  halfWidth : ∀ c, (τ' (ι c)).halfWidth = (τ c).halfWidth
  depth : ∀ c, (τ' (ι c)).depth = (τ c).raiseDepth
  shift : ∀ c, (τ' (ι c)).shift = (τ c).shift

/-- The raised tails of a system of tails of `D` form a system of tails of a diagram `D'` whose
squares are the retracted squares of `D`, with the legs at the same positions. -/
theorem exists_isRaise (τ : D.TailSystem) (ι : Fin D.graph.coupons ≃ Fin D'.graph.coupons)
    (hpl : ∀ c, D'.plaque (ι c) = fun q => squeeze true (D.plaque c q))
    (hpos : ∀ c top, D'.legPos (ι c) top = D.legPos c top) :
    ∃ τ' : D'.TailSystem, τ'.IsRaise τ ι ∧
      ((∀ c, (τ c).IsMonotone) → ∀ c', (τ' c').IsMonotone) := by
  have key : ∀ c' : Fin D'.graph.coupons, ∃ T' : D'.Tail c', ∀ c, ι c = c' →
      T'.chart = (τ c).raiseChart ∧ T'.column = (τ c).column ∧
        T'.halfWidth = (τ c).halfWidth ∧ T'.depth = (τ c).raiseDepth ∧
          T'.shift = (τ c).shift ∧ ((τ c).IsMonotone → T'.IsMonotone) := by
    intro c'
    obtain ⟨c, rfl⟩ := ι.surjective c'
    refine ⟨(τ c).raise (ι c) (hpl c) fun x hx => (τ c).lt_column x (hpos c false ▸ hx), ?_⟩
    intro c₁ h
    obtain rfl := ι.injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun hT => hT.raise _ _ _⟩
  choose τ' hτ' using key
  refine ⟨τ', ⟨fun c => (hτ' _ c rfl).1, fun c => (hτ' _ c rfl).2.1,
    fun c => (hτ' _ c rfl).2.2.1, fun c => (hτ' _ c rfl).2.2.2.1,
    fun c => (hτ' _ c rfl).2.2.2.2.1⟩, fun hm c' => ?_⟩
  obtain ⟨c, rfl⟩ := ι.surjective c'
  exact (hτ' _ c rfl).2.2.2.2.2 (hm c)

namespace IsRaise

variable {τ' : D'.TailSystem} {τ : D.TailSystem} {ι : Fin D.graph.coupons ≃ Fin D'.graph.coupons}

/-- The band of a raised tail is the rectangle over the interval of half-width `(τ c).halfWidth`
about the column `(τ c).column`, between the heights `-(τ c).raiseDepth` and `0`. -/
theorem band (h : τ'.IsRaise τ ι) (c : Fin D.graph.coupons) :
    (τ' (ι c)).band = Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth) ×ˢ
      Icc (-(τ c).raiseDepth) 0 := by
  unfold Tail.band
  rw [h.column, h.halfWidth, h.depth]

/-- The reparametrisation carries a point of the rectangle of a raised band into the rectangle
of the band, or below a point of its lower edge. -/
theorem stretch_mem_of_mem_band (h : τ'.IsRaise τ ι) {c : Fin D.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ (τ' (ι c)).band) :
    (q.1, (τ c).stretch q.2) ∈ (τ c).band ∨
      ((τ c).stretch q.2 < -(τ c).depth ∧ (q.1, -(τ c).depth) ∈ (τ c).band) := by
  rw [h.band] at hq
  rcases (τ c).stretch_mem hq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, hq.1, le_refl _, neg_nonpos.2 (τ c).depth_pos.le⟩

/-- A leg of a coupon of `D'` has the continuations of the leg of `D` at the same place, for
every column, it runs down the same column, and it reaches the lower edge of the raised band at
the time at which it crosses the bottom base of the square plus the depth of the raised tail. -/
theorem exists_leg (h : τ'.IsRaise τ ι) (hpos : ∀ c top, D'.legPos (ι c) top = D.legPos c top)
    {ℓ' : D'.graph.Leg} {c : Fin D.graph.coupons} (hc : ℓ'.coupon = ι c) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ D'.legCurveAt ℓ' = D.legCurveAt ℓ ∧
      τ'.legColumn ℓ' = τ.legColumn ℓ ∧ τ'.fanColumn ℓ' = τ.fanColumn ℓ ∧
        τ'.legTime ℓ' = D.legTimeAt ℓ + (τ c).raiseDepth := by
  obtain ⟨c', top, i⟩ := ℓ'
  simp only at hc
  subst hc
  have hn : ∀ b, (D'.graph.legs (ι c) b).length = (D.graph.legs c b).length := fun b => by
    rw [← D'.length_legPos, ← D.length_legPos, hpos]
  have hcol : τ'.legColumn ⟨ι c, top, i⟩ = τ.legColumn ⟨c, top, Fin.cast (hn top) i⟩ :=
    legColumn_congr τ' τ (ℓ' := ⟨ι c, top, i⟩) (ℓ := ⟨c, top, Fin.cast (hn top) i⟩)
      (h.column c) (h.halfWidth c) rfl rfl hn
  refine ⟨⟨c, top, Fin.cast (hn top) i⟩, rfl, ?_, hcol, ?_, ?_⟩
  · funext p s
    simp only [legCurveAt, turnHeightOf, turnSizeOf, legX, hpos, hn, Fin.val_cast]
  · funext θ
    simp only [fanColumn, hcol, h.column]
  · rw [τ'.legTime_eq_legTimeAt, h.depth]
    simp only [legTimeAt, turnHeightOf, turnSizeOf, hn, Fin.val_cast]

/-- The reparametrisation carries a point of the plane curves of the legs of a raised tail to a
point of the plane curves of the legs of the tail, or below the point at which one of them
reaches the lower edge of the band. -/
theorem stretch_mem_of_mem_core (h : τ'.IsRaise τ ι)
    (hpos : ∀ c top, D'.legPos (ι c) top = D.legPos c top) {c : Fin D.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ τ'.core (ι c)) :
    (q.1, (τ c).stretch q.2) ∈ τ.core c ∨
      ((τ c).stretch q.2 < -(τ c).depth ∧ (q.1, -(τ c).depth) ∈ τ.core c) := by
  obtain ⟨ℓ', hq⟩ := mem_iUnion.1 hq
  obtain ⟨hc, s, hs, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨ℓ, rfl, hcurve, hcol, -, htime⟩ := h.exists_leg hpos hc
  have e : τ'.legCurve ℓ' s = D.legCurveAt ℓ (τ.legColumn ℓ) s := by
    rw [← hcol, ← hcurve]
    rfl
  rw [e]
  rw [htime] at hs
  have hp := τ.legColumn_mem_Ioo ℓ
  have hpx : ℓ.top = false → D.legX ℓ ≤ τ.legColumn ℓ := fun htop => by
    have hx := D.legX_mem_legPos ℓ
    rw [htop] at hx
    linarith [(τ ℓ.coupon).lt_column _ hx, (τ.legColumn_mem ℓ).1]
  have hmem : ∀ t ∈ Icc 0 (τ.legTime ℓ),
      D.legCurveAt ℓ (τ.legColumn ℓ) t ∈ τ.core ℓ.coupon := fun t ht =>
    mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, t, ht, rfl⟩⟩
  rcases τ.stretch_legCurveAt ℓ ⟨hp.1.le, hp.2.le⟩ hpx hs with ⟨t, ht, e1⟩ | ⟨h1, e1⟩
  · rw [e1]
    exact Or.inl (hmem t ht)
  · rw [e1]
    exact Or.inr ⟨h1, hmem _ ⟨(τ.legTime_pos ℓ).le, le_rfl⟩⟩

/-- The reparametrisation carries a point of the fan of a raised tail to a point of the fan of
the tail, or below a point at which the fan reaches the lower edge of the band. -/
theorem stretch_mem_of_mem_fan (h : τ'.IsRaise τ ι)
    (hpos : ∀ c top, D'.legPos (ι c) top = D.legPos c top) {c : Fin D.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ τ'.fan (ι c)) :
    (q.1, (τ c).stretch q.2) ∈ τ.fan c ∨
      ((τ c).stretch q.2 < -(τ c).depth ∧ (q.1, -(τ c).depth) ∈ τ.fan c) := by
  obtain ⟨ℓ', hq⟩ := mem_iUnion.1 hq
  obtain ⟨hc, ⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨ℓ, rfl, hcurve, -, hfan, htime⟩ := h.exists_leg hpos hc
  simp only at hθ hs ⊢
  rw [hcurve, hfan]
  rw [htime] at hs
  have hcol := τ.legColumn_mem ℓ
  have hp : |τ.fanColumn ℓ θ - (τ ℓ.coupon).column| < (τ ℓ.coupon).halfWidth := by
    rw [fanColumn, add_sub_cancel_left, abs_mul, abs_of_nonneg hθ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hθ.2)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hp' := abs_lt.1 hp
  have hpI : τ.fanColumn ℓ θ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(τ ℓ.coupon).column_pos], by linarith [(τ ℓ.coupon).column_lt]⟩
  have hpx : ℓ.top = false → D.legX ℓ ≤ τ.fanColumn ℓ θ := fun htop => by
    have hx := D.legX_mem_legPos ℓ
    rw [htop] at hx
    linarith [(τ ℓ.coupon).lt_column _ hx]
  have hmem : ∀ t ∈ Icc 0 (τ.legTime ℓ),
      D.legCurveAt ℓ (τ.fanColumn ℓ θ) t ∈ τ.fan ℓ.coupon := fun t ht =>
    mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, (θ, t), ⟨hθ, ht⟩, rfl⟩⟩
  rcases τ.stretch_legCurveAt ℓ hpI hpx hs with ⟨t, ht, e1⟩ | ⟨h1, e1⟩
  · rw [e1]
    exact Or.inl (hmem t ht)
  · rw [e1]
    exact Or.inr ⟨h1, hmem _ ⟨(τ.legTime_pos ℓ).le, le_rfl⟩⟩

/-- The chart of a raised tail is injective on the union of its band and of a plane set that
the reparametrisation carries into a set, or below it, on whose union with the band the chart
of the tail is injective. -/
theorem injOn_of (h : τ'.IsRaise τ ι) {c : Fin D.graph.coupons} {S S' : Set (ℝ × ℝ)}
    (hS : S ⊆ (τ c).region)
    (hS' : ∀ q ∈ S', (q.1, (τ c).stretch q.2) ∈ S ∨
      ((τ c).stretch q.2 < -(τ c).depth ∧ (q.1, -(τ c).depth) ∈ S))
    (hinj : InjOn (τ c).chart (S ∪ (τ c).band)) :
    InjOn (τ' (ι c)).chart (S' ∪ (τ' (ι c)).band) := by
  have key : ∀ q ∈ S' ∪ (τ' (ι c)).band,
      (q.1, (τ c).stretch q.2) ∈ S ∪ (τ c).band ∨ (τ c).stretch q.2 < -(τ c).depth := by
    rintro q (hq | hq)
    · rcases hS' q hq with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h1.1
    · rcases h.stretch_mem_of_mem_band hq with h1 | h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1.1
  have hreg : S ∪ (τ c).band ⊆ (τ c).region := union_subset hS (τ c).subset_region_right
  intro q₁ hq₁ q₂ hq₂ he
  rw [h.chart] at he
  have he' : (τ c).chart (q₁.1, (τ c).stretch q₁.2) = (τ c).chart (q₂.1, (τ c).stretch q₂.2) :=
    squeeze_injective true he
  rcases key q₁ hq₁ with h1 | h1 <;> rcases key q₂ hq₂ with h2 | h2
  · have h3 := Prod.mk.inj (hinj h1 h2 he')
    exact Prod.ext h3.1 ((τ c).strictMono_stretch.injective h3.2)
  · have hn := (τ c).chart_height_nonneg (hreg h1)
    rw [he', (τ c).chart_of_le (p := (q₂.1, (τ c).stretch q₂.2)) h2.le] at hn
    simp only at hn
    linarith
  · have hn := (τ c).chart_height_nonneg (hreg h2)
    rw [← he', (τ c).chart_of_le (p := (q₁.1, (τ c).stretch q₁.2)) h1.le] at hn
    simp only at hn
    linarith
  · rw [(τ c).chart_of_le (p := (q₁.1, (τ c).stretch q₁.2)) h1.le,
      (τ c).chart_of_le (p := (q₂.1, (τ c).stretch q₂.2)) h2.le] at he'
    simp only [Prod.mk.injEq, true_and] at he'
    exact Prod.ext (by linarith) ((τ c).strictMono_stretch.injective (by linarith))

/-- The band of a raised tail does not meet the image, under the chart of the raised tail of
another coupon, of a plane set that the reparametrisation carries into a set, or below it, whose
image the band of the tail does not meet. -/
theorem disjoint_of (h : τ'.IsRaise τ ι) {c₁ c₂ : Fin D.graph.coupons} {S S' : Set (ℝ × ℝ)}
    (hS : S ⊆ (τ c₂).region)
    (hS' : ∀ q ∈ S', (q.1, (τ c₂).stretch q.2) ∈ S ∨
      ((τ c₂).stretch q.2 < -(τ c₂).depth ∧ (q.1, -(τ c₂).depth) ∈ S))
    (hd : Disjoint ((τ c₁).chart '' (τ c₁).band) ((τ c₂).chart '' S)) :
    Disjoint ((τ' (ι c₁)).chart '' (τ' (ι c₁)).band) ((τ' (ι c₂)).chart '' S') := by
  rw [Set.disjoint_left] at hd ⊢
  rintro x ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, he⟩
  rw [h.chart, h.chart] at he
  have he' : (τ c₂).chart (q₂.1, (τ c₂).stretch q₂.2) =
      (τ c₁).chart (q₁.1, (τ c₁).stretch q₁.2) := squeeze_injective true he
  rcases h.stretch_mem_of_mem_band hq₁ with h1 | ⟨h1, h1'⟩ <;>
    rcases hS' q₂ hq₂ with h2 | ⟨h2, h2'⟩
  · exact hd ⟨_, h1, rfl⟩ ⟨_, h2, he'⟩
  · have hn := (τ c₁).chart_height_nonneg ((τ c₁).subset_region_right h1)
    rw [← he', (τ c₂).chart_of_le (p := (q₂.1, (τ c₂).stretch q₂.2)) h2.le] at hn
    simp only at hn
    linarith
  · have hn := (τ c₂).chart_height_nonneg (hS h2)
    rw [he', (τ c₁).chart_of_le (p := (q₁.1, (τ c₁).stretch q₁.2)) h1.le] at hn
    simp only at hn
    linarith
  · rw [(τ c₂).chart_of_le (p := (q₂.1, (τ c₂).stretch q₂.2)) h2.le,
      (τ c₁).chart_of_le (p := (q₁.1, (τ c₁).stretch q₁.2)) h1.le] at he'
    simp only [Prod.mk.injEq, true_and] at he'
    refine hd ⟨_, h1', rfl⟩ ⟨_, h2', ?_⟩
    rw [(τ c₂).chart_of_le (p := (q₂.1, -(τ c₂).depth)) le_rfl,
      (τ c₁).chart_of_le (p := (q₁.1, -(τ c₁).depth)) le_rfl]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨he'.1, by ring⟩

/-- The band of a raised tail does not meet a point that is a retracted point of a ribbon of
`D`, or lies below the height `1 / 2` over a bottom end of `D`, if the band of the tail meets no
ribbon and its foot lies on the right of the bottom ends. -/
theorem notMem_image_band (h : τ'.IsRaise τ ι) {c : Fin D.graph.coupons}
    (hτ : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, D.strand r u ∉ (τ c).chart '' (τ c).band)
    (hr : ∀ a ∈ A.pts, a.1.2 < (τ c).shift + (τ c).column - (τ c).halfWidth) {p : ℝ × ℝ × ℝ}
    (hp : (∃ r, ∃ u ∈ Icc (0 : ℝ) 1, p = squeeze true (D.strand r u)) ∨
      (p.2.2 ≤ 1 / 2 ∧ ∃ a ∈ A.pts, (p.1, p.2.1) = a.1)) :
    p ∉ (τ' (ι c)).chart '' (τ' (ι c)).band := by
  rintro ⟨q, hq, he⟩
  rw [h.chart] at he
  rcases hp with ⟨r, u, hu, rfl⟩ | ⟨hle, a, ha, hxa⟩
  · have he' : (τ c).chart (q.1, (τ c).stretch q.2) = D.strand r u := squeeze_injective true he
    rcases h.stretch_mem_of_mem_band hq with h1 | ⟨h1, -⟩
    · exact hτ r u hu ⟨_, h1, he'⟩
    · have hh := (D.strand_height_mem r hu).1
      rw [← he', (τ c).chart_of_le (p := (q.1, (τ c).stretch q.2)) h1.le] at hh
      simp only at hh
      linarith
  · have hheight : ((τ c).chart (q.1, (τ c).stretch q.2)).2.2 ≤ 0 := by
      have e : p.2.2 = (1 + ((τ c).chart (q.1, (τ c).stretch q.2)).2.2) / 2 := by
        rw [← he]
        simp [Tail.raiseChart, squeeze, level]
      linarith
    have hle' : (τ c).stretch q.2 ≤ -(τ c).depth := by
      rcases h.stretch_mem_of_mem_band hq with h1 | ⟨h1, -⟩
      · by_contra hcon
        have := (τ c).chart_height_pos ((τ c).subset_region_right h1) fun e => hcon e.le
        linarith
      · exact h1.le
    have hy : p.2.1 = (τ c).shift + q.1 := by
      rw [← he, Tail.raiseChart, (τ c).chart_of_le (p := (q.1, (τ c).stretch q.2)) hle']
      rfl
    have hq1 : (τ c).column - (τ c).halfWidth ≤ q.1 := by
      rw [h.band] at hq
      exact hq.1.1
    have h3 := hr a ha
    have h4 : a.1.2 = p.2.1 := by rw [← hxa]
    linarith

section Clear

variable (h : τ'.IsRaise τ ι) (hpos : ∀ c top, D'.legPos (ι c) top = D.legPos c top)
  (hstr : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1,
    (∃ r, ∃ u ∈ Icc (0 : ℝ) 1, D'.strand r' s = squeeze true (D.strand r u)) ∨
      ((D'.strand r' s).2.2 ≤ 1 / 2 ∧
        ∃ a ∈ A.pts, ((D'.strand r' s).1, (D'.strand r' s).2.1) = a.1))
  (hr : ∀ a ∈ A.pts, ∀ c, a.1.2 < (τ c).shift + (τ c).column - (τ c).halfWidth)
include h hpos hstr hr

/-- **The raised system of a clear system of tails is clear**, if the legs of `D'` sit at the
positions of the legs of `D`, the ribbons of `D'` consist of retracted points of the ribbons of
`D` and of points below the height `1 / 2` over the bottom ends of `D`, and the feet of the
tails lie on the right of the bottom ends of `D`. -/
theorem isClear (hτ : τ.IsClear) : τ'.IsClear where
  strand_notMem c' r' s hs := by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    exact h.notMem_image_band (hτ.strand_notMem c) (fun a ha => hr a ha c) (hstr r' s hs)
  disjoint c₁' c₂' hne := by
    obtain ⟨c₁, rfl⟩ := ι.surjective c₁'
    obtain ⟨c₂, rfl⟩ := ι.surjective c₂'
    exact h.disjoint_of (τ.core_subset_region c₂) (fun q => h.stretch_mem_of_mem_core hpos)
      (hτ.disjoint c₁ c₂ fun e => hne (congrArg ι e))
  injOn c' := by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    exact h.injOn_of (τ.core_subset_region c) (fun q => h.stretch_mem_of_mem_core hpos)
      (hτ.injOn c)

/-- **The raised system of a system of tails that is clear for all narrower bands is clear for
all narrower bands**, under the hypotheses of `IsRaise.isClear`. -/
theorem isFanClear (hτ : τ.IsFanClear) : τ'.IsFanClear where
  strand_notMem c' r' s hs := by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    exact h.notMem_image_band (hτ.strand_notMem c) (fun a ha => hr a ha c) (hstr r' s hs)
  disjoint c₁' c₂' hne := by
    obtain ⟨c₁, rfl⟩ := ι.surjective c₁'
    obtain ⟨c₂, rfl⟩ := ι.surjective c₂'
    exact h.disjoint_of (τ.fan_subset_region c₂) (fun q => h.stretch_mem_of_mem_fan hpos)
      (hτ.disjoint c₁ c₂ fun e => hne (congrArg ι e))
  injOn c' := by
    obtain ⟨c, rfl⟩ := ι.surjective c'
    exact h.injOn_of (τ.fan_subset_region c) (fun q => h.stretch_mem_of_mem_fan hpos)
      (hτ.injOn c)

end Clear

/-- Up to a height above `1 / 2` the band of a raised tail is the vertical strip over the centre
line, run at unit speed. -/
theorem chart_of_le (h : τ'.IsRaise τ ι) {c : Fin D.graph.coupons} {q : ℝ × ℝ}
    (hq : q.2 ≤ 1 / 2 + (τ c).margin / 5 - (τ' (ι c)).depth) :
    (τ' (ι c)).chart q = (1 / 2, (τ c).shift + q.1, q.2 + (τ' (ι c)).depth) := by
  have hm := (τ c).margin_pos
  have hd := (τ c).margin_lt
  rw [h.depth, Tail.raiseDepth] at hq
  rw [h.chart, h.depth]
  exact (τ c).raiseChart_of_le (by linarith) (by linarith)

/-- Up to one height above `1 / 2` the bands of all raised tails are vertical strips over the
centre line. -/
theorem exists_chart_of_le (h : τ'.IsRaise τ ι) :
    ∃ ε > 0, ∀ c q, q.2 ≤ 1 / 2 + ε - (τ' (ι c)).depth →
      (τ' (ι c)).chart q = (1 / 2, (τ c).shift + q.1, q.2 + (τ' (ι c)).depth) := by
  have key : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ∀ c, ε ≤ (τ c).margin / 5 :=
    Filter.eventually_all.2 fun c =>
      (eventually_le_nhds (div_pos (τ c).margin_pos (by norm_num))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε, hle, hε⟩ := (key.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, fun c q hq => h.chart_of_le (by linarith [hle c])⟩

/-- Above its vertical strip, a raised tail lies in the upper half of the cube, on the square of
the coupon and on the band. -/
theorem half_lt_chart_height (h : τ'.IsRaise τ ι) {c : Fin D.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ (τ' (ι c)).region) (hlt : 1 / 2 - (τ' (ι c)).depth < q.2) :
    1 / 2 < ((τ' (ι c)).chart q).2.2 := by
  have hm := (τ c).margin_pos
  have key : 0 < ((τ c).chart (q.1, (τ c).stretch q.2)).2.2 := by
    rcases hq with hq | hq
    · rw [(τ c).stretch_of_ge (by have := hq.2.1; linarith)]
      exact (τ c).chart_height_pos (Or.inl hq) (by
        have := hq.2.1
        have := (τ c).depth_pos
        intro e
        linarith)
    · rw [h.depth] at hlt
      rw [h.band] at hq
      have h1 : -(τ c).depth < (τ c).stretch q.2 := by
        rw [← (τ c).stretch_half_sub_raiseDepth]
        exact (τ c).strictMono_stretch hlt
      have h2 : (τ c).stretch q.2 ≤ 0 := by
        rw [← (τ c).stretch_zero]
        exact (τ c).strictMono_stretch.monotone hq.2.2
      exact ((τ c).chart_mem_openCube (q.1, (τ c).stretch q.2) ⟨hq.1, h1.le, h2⟩ h1).2.1
  rw [h.chart]
  have e : ((τ c).raiseChart q).2.2 = (1 + ((τ c).chart (q.1, (τ c).stretch q.2)).2.2) / 2 := by
    simp [Tail.raiseChart, squeeze, level]
  rw [e]
  linarith

end IsRaise

/-- **The raised system of tails.** Let `D'` be a diagram whose squares are the squares of a
diagram `D` retracted to the upper half of the cube, with the legs at the same positions, and
whose ribbons consist of retracted points of the ribbons of `D` and of points below the height
`1 / 2` over the bottom ends of `D`. A system of tails of `D` that is clear for all narrower
bands, descends, and has its feet on the right of the bottom ends of `D`, gives such a system of
tails of `D'`: its raised system. -/
theorem exists_raise {D : Diagram A B} {D' : Diagram A' B'} (τ : D.TailSystem)
    (ι : Fin D.graph.coupons ≃ Fin D'.graph.coupons)
    (hpl : ∀ c, D'.plaque (ι c) = fun q => squeeze true (D.plaque c q))
    (hpos : ∀ c top, D'.legPos (ι c) top = D.legPos c top)
    (hstr : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ r, ∃ u ∈ Icc (0 : ℝ) 1, D'.strand r' s = squeeze true (D.strand r u)) ∨
        ((D'.strand r' s).2.2 ≤ 1 / 2 ∧
          ∃ a ∈ A.pts, ((D'.strand r' s).1, (D'.strand r' s).2.1) = a.1))
    (hτ : τ.IsFanClear) (hm : ∀ c, (τ c).IsMonotone)
    (hr : ∀ a ∈ A.pts, ∀ c, a.1.2 < (τ c).shift + (τ c).column - (τ c).halfWidth) :
    ∃ τ' : D'.TailSystem, τ'.IsRaise τ ι ∧ τ'.IsFanClear ∧ ∀ c', (τ' c').IsMonotone := by
  obtain ⟨τ', h, hmono⟩ := exists_isRaise τ ι hpl hpos
  exact ⟨τ', h, h.isFanClear hpos hstr hr hτ, hmono hm⟩

end TailSystem

end Diagram

end RibbonGraphB

end
