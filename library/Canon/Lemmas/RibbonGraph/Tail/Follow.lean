/-
Tails of coupons follow a moving diagram.
-/
import Canon.Lemmas.RibbonGraph.Tail.Chart
import Canon.Lemmas.Analysis.ImmersionMoving

/-!
# Tails that follow a moving diagram

A tail of a coupon is prescribed by the square of the coupon only near the bottom base: above
the height `-margin` of its chart. When the square moves, the chart is moved with it there and
kept below: the difference of the new square and the old one is added to the chart, cut off by a
step in the second coordinate of the chart. The new chart is a tail of the moved coupon as long
as it is still an immersion, stays in the cube, and the ribbons attached to the bottom base stay
on the left of the band. In a family of diagrams on one graph whose ribbons are continuous and
whose squares are continuously differentiable in the parameter, all this holds for the
parameters near a given one, and a clear system of tails is followed by clear systems.

## Main definitions

* `RibbonGraphB.Diagram.Tail.Blend`: a step in the second coordinate of the chart of a tail,
  with a new margin.
* `RibbonGraphB.Diagram.Tail.halfBlend`, `keepBlend`: the step that halves the margin, and the
  step that keeps the margin of a tail that is more than twice as deep as its margin.
* `RibbonGraphB.Diagram.Tail.followChart`: the chart moved with the square.
* `RibbonGraphB.Diagram.Tail.follow`: the tail of the moved coupon with that chart; it has the
  column, width, depth and shift of the given tail.
* `RibbonGraphB.Diagram.TailSystem.Follows`: a tail system of a diagram with the graph of `D`
  follows a tail system of `D`: its charts are the moved charts, with the same numbers.

## Main statements

* `RibbonGraphB.Diagram.Tail.contDiff_followChart_family`: the moved charts are jointly as
  differentiable as the family of squares.
* `RibbonGraphB.Diagram.eventually_forall_mem_of_legX`: the positions of the legs depend
  continuously on the parameter.
* `RibbonGraphB.Diagram.TailSystem.eventually_exists_follows`: near a parameter at which the
  family is the diagram `D`, every diagram of the family has a tail system that follows a given
  tail system of `D`.
* `RibbonGraphB.Diagram.TailSystem.eventually_isClear_of_follows`,
  `eventually_isMonotone_of_follows`: near that parameter the following systems are clear if
  the given system is, and their tails descend if the given tails do.
* `RibbonGraphB.Diagram.TailSystem.eventually_exists_follows_isClear`: the three together.

The continuations of the legs of the following system are the plane curves of the given system
with the legs attached at their positions in the new diagram
(`RibbonGraphB.Diagram.TailSystem.legCurveFrom`); these positions are near the old ones, and
the three clauses of clearness are open conditions on the parameter and the positions.
-/

open CategoryTheory MonoidalCategory Set Function Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Legs of equal graphs -/

section Cast

variable {Γ' Γ : RibbonGraphB}

theorem length_legs_cast (e : Γ' = Γ) (c : Fin Γ'.coupons) (top : Bool) :
    (Γ.legs (Fin.cast (congrArg coupons e) c) top).length = (Γ'.legs c top).length := by
  subst e
  rfl

/-- The leg of a ribbon graph that is a given leg of an equal ribbon graph. -/
def Leg.cast (e : Γ' = Γ) (ℓ : Γ'.Leg) : Γ.Leg where
  coupon := Fin.cast (congrArg coupons e) ℓ.coupon
  top := ℓ.top
  idx := Fin.cast (length_legs_cast e ℓ.coupon ℓ.top).symm ℓ.idx

@[simp] theorem Leg.cast_cast (e : Γ' = Γ) (ℓ : Γ'.Leg) : (ℓ.cast e).cast e.symm = ℓ := by
  subst e
  rfl

theorem legEnd_cast (e : Γ' = Γ) (ℓ : Γ'.Leg) :
    Γ.legEnd (ℓ.cast e) = (Fin.cast (congrArg ribbons e) (Γ'.legEnd ℓ).1, (Γ'.legEnd ℓ).2) := by
  subst e
  rfl

theorem upward_cast (e : Γ' = Γ) (b : Fin Γ'.ribbons × Bool) (below : Bool) :
    Γ.upward (Fin.cast (congrArg ribbons e) b.1, b.2) below = Γ'.upward b below := by
  subst e
  rfl

end Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C} {D : Diagram A B} {c : Fin D.graph.coupons}

namespace Tail

/-! ### Blends -/

/-- A blend for a tail: a smooth step in the second coordinate of the chart, equal to `1` above
the height `-margin` and to `0` below the height `margin - depth`, for a new margin that is at
most the margin of the tail. A chart that follows a moving square is the sum of the chart of the
tail and of the motion of the square multiplied by the step. -/
structure Blend (T : D.Tail c) where
  /-- The new margin. -/
  margin : ℝ
  /-- The step. -/
  step : ℝ → ℝ
  margin_pos : 0 < margin
  margin_le : margin ≤ T.margin
  step_contDiff : ContDiff ℝ ∞ step
  step_of_ge : ∀ t, -margin ≤ t → step t = 1
  step_of_le : ∀ t, t ≤ margin - T.depth → step t = 0

/-- The blend that halves the margin: the step is `0` below the height `-margin` and `1` above
the height `-margin / 2`. -/
def halfBlend (T : D.Tail c) : T.Blend where
  margin := T.margin / 2
  step := smoothStep (max (-T.margin) (T.margin / 2 - T.depth)) (-(T.margin / 2))
  margin_pos := half_pos T.margin_pos
  margin_le := by
    have h := T.margin_pos
    linarith
  step_contDiff := contDiff_smoothStep _ _
  step_of_ge t ht := by
    have h1 := T.margin_pos
    have h2 := T.margin_lt
    exact smoothStep_of_ge (max_lt (by linarith) (by linarith)) ht
  step_of_le t ht := by
    have h1 := T.margin_pos
    have h2 := T.margin_lt
    exact smoothStep_of_le (max_lt (by linarith) (by linarith)) (ht.trans (le_max_right _ _))

@[simp] theorem halfBlend_margin (T : D.Tail c) : T.halfBlend.margin = T.margin / 2 := rfl

/-- The blend that keeps the margin, for a tail that is more than twice as deep as its margin:
the step is `0` below the height `-2 * margin` and `1` above the height `-margin`. -/
def keepBlend (T : D.Tail c) (h : 2 * T.margin < T.depth) : T.Blend where
  margin := T.margin
  step := smoothStep (max (-(2 * T.margin)) (T.margin - T.depth)) (-T.margin)
  margin_pos := T.margin_pos
  margin_le := le_rfl
  step_contDiff := contDiff_smoothStep _ _
  step_of_ge t ht := by
    have h1 := T.margin_pos
    exact smoothStep_of_ge (max_lt (by linarith) (by linarith)) ht
  step_of_le t ht := by
    have h1 := T.margin_pos
    exact smoothStep_of_le (max_lt (by linarith) (by linarith)) (ht.trans (le_max_right _ _))

@[simp] theorem keepBlend_margin (T : D.Tail c) (h : 2 * T.margin < T.depth) :
    (T.keepBlend h).margin = T.margin := rfl

/-! ### The chart that follows a square -/

/-- The chart of a tail moved with the square of its coupon: to the chart is added the
difference of the new square `κ` and the square of the coupon, multiplied by the step of the
blend in the second coordinate. Above the height `-β.margin` it is the new square, and where the
step vanishes it is the chart of the tail. -/
def followChart (T : D.Tail c) (β : T.Blend) (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.chart q + β.step q.2 • (κ q - D.plaque c q)

variable (T : D.Tail c) (β : T.Blend)

theorem followChart_of_step_eq_zero (κ : ℝ × ℝ → ℝ × ℝ × ℝ) {q : ℝ × ℝ}
    (h : β.step q.2 = 0) : T.followChart β κ q = T.chart q := by
  simp [followChart, h]

theorem followChart_of_le (κ : ℝ × ℝ → ℝ × ℝ × ℝ) {q : ℝ × ℝ}
    (h : q.2 ≤ β.margin - T.depth) : T.followChart β κ q = T.chart q :=
  T.followChart_of_step_eq_zero β κ (β.step_of_le _ h)

theorem followChart_of_ge (κ : ℝ × ℝ → ℝ × ℝ × ℝ) {q : ℝ × ℝ}
    (h : -β.margin < q.2) : T.followChart β κ q = κ q := by
  have h1 := β.margin_le
  rw [followChart, β.step_of_ge _ h.le, T.chart_eq q (by linarith), one_smul]
  abel

/-- The chart that follows the square of the coupon itself is the chart of the tail. -/
@[simp] theorem followChart_plaque : T.followChart β (D.plaque c) = T.chart := by
  funext q
  simp [followChart]

theorem contDiff_followChart {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (T.followChart β κ) := by
  unfold followChart
  exact T.chart_contDiff.add
    ((β.step_contDiff.comp contDiff_snd).smul (hκ.sub (D.plaque_contDiff c)))

/-- The derivative of the followed chart along the first coordinate: the step is constant in
that direction. -/
theorem fderiv_followChart_fst {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (hκ : DifferentiableAt ℝ κ q) :
    fderiv ℝ (T.followChart β κ) q (1, 0) = fderiv ℝ T.chart q (1, 0) +
      β.step q.2 • (fderiv ℝ κ q (1, 0) - fderiv ℝ (D.plaque c) q (1, 0)) := by
  have hc : HasFDerivAt T.chart (fderiv ℝ T.chart q) q :=
    (T.chart_contDiff.differentiable (by simp) q).hasFDerivAt
  have hs : HasFDerivAt (fun q : ℝ × ℝ => β.step q.2)
      (deriv β.step q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (β.step_contDiff.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd
  have hf : HasFDerivAt (fun q => κ q - D.plaque c q)
      (fderiv ℝ κ q - fderiv ℝ (D.plaque c) q) q :=
    hκ.hasFDerivAt.sub ((D.plaque_contDiff c).differentiable (by simp) q).hasFDerivAt
  have h : HasFDerivAt (T.followChart β κ) _ q := hc.add (hs.smul hf)
  rw [h.fderiv]
  simp

/-- **A tail follows a moved coupon.** Let `T` be a tail of the coupon `c` of a diagram, with a
blend, and let `c'` be a coupon of a second diagram. If the ribbons attached to the bottom base
of `c'` are on the left of the band of `T`, and the chart of `T` moved with the square of `c'`
is an immersion on the unit square and the rectangle of the band and maps the rectangle, above
its lower edge, into the open cube, then that chart is a tail of `c'`, with the column, the
width, the depth and the shift of `T` and with the margin of the blend. -/
def follow {D' : Diagram A' B'} (c' : Fin D'.graph.coupons)
    (hpos : ∀ x ∈ D'.legPos c' false, x < T.column - T.halfWidth)
    (himm : ∀ q ∈ T.region, Injective (fderiv ℝ (T.followChart β (D'.plaque c')) q))
    (hcube : ∀ q ∈ T.band, -T.depth < q.2 → T.followChart β (D'.plaque c') q ∈ openCube) :
    D'.Tail c' where
  chart := T.followChart β (D'.plaque c')
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := β.margin
  chart_contDiff := T.contDiff_followChart β (D'.plaque_contDiff c')
  margin_pos := β.margin_pos
  margin_lt := β.margin_le.trans_lt T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := hpos
  column_lt := T.column_lt
  chart_eq q hq := T.followChart_of_ge β _ hq
  chart_foot q hq := by
    have h1 := β.margin_le
    rw [T.followChart_of_le β _ hq.le]
    exact T.chart_foot q (by linarith)
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := himm
  chart_mem_openCube := hcube

section follow

variable {D' : Diagram A' B'} (c' : Fin D'.graph.coupons)
  (hpos : ∀ x ∈ D'.legPos c' false, x < T.column - T.halfWidth)
  (himm : ∀ q ∈ T.region, Injective (fderiv ℝ (T.followChart β (D'.plaque c')) q))
  (hcube : ∀ q ∈ T.band, -T.depth < q.2 → T.followChart β (D'.plaque c') q ∈ openCube)

@[simp] theorem follow_chart :
    (T.follow β c' hpos himm hcube).chart = T.followChart β (D'.plaque c') := rfl

@[simp] theorem follow_column : (T.follow β c' hpos himm hcube).column = T.column := rfl

@[simp] theorem follow_halfWidth :
    (T.follow β c' hpos himm hcube).halfWidth = T.halfWidth := rfl

@[simp] theorem follow_depth : (T.follow β c' hpos himm hcube).depth = T.depth := rfl

@[simp] theorem follow_shift : (T.follow β c' hpos himm hcube).shift = T.shift := rfl

@[simp] theorem follow_margin : (T.follow β c' hpos himm hcube).margin = β.margin := rfl

@[simp] theorem follow_band : (T.follow β c' hpos himm hcube).band = T.band := rfl

end follow

/-! ### Families of squares -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The charts that follow a family of squares are jointly as differentiable as the family. -/
theorem contDiff_followChart_family {n : WithTop ℕ∞} (hn : n ≤ ∞) {κ : P → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ContDiff ℝ n (uncurry κ)) :
    ContDiff ℝ n (uncurry fun p => T.followChart β (κ p)) := by
  have h : (uncurry fun p => T.followChart β (κ p)) = fun z : P × (ℝ × ℝ) =>
      T.chart z.2 + β.step z.2.2 • (uncurry κ z - D.plaque c z.2) := by
    funext z
    rfl
  rw [h]
  have h1 : ContDiff ℝ n fun z : P × (ℝ × ℝ) => T.chart z.2 :=
    (T.chart_contDiff.of_le hn).comp contDiff_snd
  have h2 : ContDiff ℝ n fun z : P × (ℝ × ℝ) => β.step z.2.2 :=
    (β.step_contDiff.of_le hn).comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ n fun z : P × (ℝ × ℝ) => D.plaque c z.2 :=
    ((D.plaque_contDiff c).of_le hn).comp contDiff_snd
  exact h1.add (h2.smul (hκ.sub h3))

/-- The charts that follow a family of squares are jointly continuously differentiable at the
points where the family is. -/
theorem contDiffAt_followChart_family {κ : P → ℝ × ℝ → ℝ × ℝ × ℝ} {z : P × (ℝ × ℝ)}
    (hκ : ContDiffAt ℝ 1 (uncurry κ) z) :
    ContDiffAt ℝ 1 (uncurry fun p => T.followChart β (κ p)) z := by
  have h : (uncurry fun p => T.followChart β (κ p)) = fun z : P × (ℝ × ℝ) =>
      T.chart z.2 + β.step z.2.2 • (uncurry κ z - D.plaque c z.2) := by
    funext z
    rfl
  rw [h]
  have h1 : ContDiffAt ℝ 1 (fun z : P × (ℝ × ℝ) => T.chart z.2) z :=
    ((T.chart_contDiff.of_le (by simp)).comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun z : P × (ℝ × ℝ) => β.step z.2.2) z :=
    ((β.step_contDiff.of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun z : P × (ℝ × ℝ) => D.plaque c z.2) z :=
    (((D.plaque_contDiff c).of_le (by simp)).comp contDiff_snd).contDiffAt
  exact h1.add (h2.smul (hκ.sub h3))

theorem isCompact_band : IsCompact T.band :=
  isCompact_Icc.prod isCompact_Icc

theorem isCompact_region : IsCompact T.region :=
  (isCompact_Icc.prod isCompact_Icc).union T.isCompact_band

variable {κ : P → ℝ × ℝ → ℝ × ℝ × ℝ} {p₀ : P}

/-- **The followed charts stay immersions.** For a family of squares that is continuously
differentiable in the parameter and the point, and is the square of the coupon at the parameter
`p₀`, the charts that follow the squares are immersions on the unit square and the rectangle of
the band for the parameters near `p₀`. -/
theorem eventually_injective_fderiv_followChart
    (hκ : ∀ q, ContDiffAt ℝ 1 (uncurry κ) (p₀, q)) (hκ₀ : κ p₀ = D.plaque c) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ T.region, Injective (fderiv ℝ (T.followChart β (κ p)) q) := by
  have h0 : T.followChart β (κ p₀) = T.chart := by rw [hκ₀, followChart_plaque]
  refine ImmersionOpen.eventually_injective_fderiv T.isCompact_region
    (fun q _ => T.contDiffAt_followChart_family β (hκ q)) ?_
  rw [h0]
  exact T.chart_immersion

/-- The followed charts keep the band, above its lower edge, in the open cube for the
parameters near `p₀`. -/
theorem eventually_followChart_mem_openCube (hκ : ∀ q, ContDiffAt ℝ 1 (uncurry κ) (p₀, q))
    (hκ₀ : κ p₀ = D.plaque c) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ T.band, -T.depth < q.2 → T.followChart β (κ p) q ∈ openCube := by
  have h0 : T.followChart β (κ p₀) = T.chart := by rw [hκ₀, followChart_plaque]
  have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk continuous_snd.fst)).inter (isOpen_Ioo.preimage continuous_snd.snd)
  have hS : IsCompact (Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ
      Icc (β.margin - T.depth) 0) := isCompact_Icc.prod isCompact_Icc
  have key : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ
      Icc (β.margin - T.depth) 0, T.followChart β (κ p) q ∈ openCube := by
    refine hS.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : ContinuousAt (uncurry fun p => T.followChart β (κ p)) (p₀, q) :=
      (T.contDiffAt_followChart_family β (hκ q)).continuousAt
    refine hc.eventually (hopen.mem_nhds ?_)
    show T.followChart β (κ p₀) q ∈ openCube
    rw [h0]
    have hm := β.margin_pos
    exact T.chart_mem_openCube q ⟨hq.1, ⟨by linarith [hq.2.1], hq.2.2⟩⟩ (by linarith [hq.2.1])
  filter_upwards [key] with p hp q hq hq'
  rcases le_or_gt (β.margin - T.depth) q.2 with h | h
  · exact hp q ⟨hq.1, h, hq.2.2⟩
  · rw [T.followChart_of_le β _ h.le]
    exact T.chart_mem_openCube q hq hq'

/-- The followed charts of a descending tail descend for the parameters near `p₀`. -/
theorem eventually_followChart_monotone (hκ : ∀ q, ContDiffAt ℝ 1 (uncurry κ) (p₀, q))
    (hκ₀ : κ p₀ = D.plaque c) (hT : T.IsMonotone) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ T.band, 0 < (fderiv ℝ (T.followChart β (κ p)) q (0, 1)).2.2 := by
  have h0 : T.followChart β (κ p₀) = T.chart := by rw [hκ₀, followChart_plaque]
  refine T.isCompact_band.eventually_forall_of_forall_eventually fun q hq => ?_
  have hc : ContinuousAt
      (fun z : P × (ℝ × ℝ) => (fderiv ℝ (T.followChart β (κ z.1)) z.2 (0, 1)).2.2) (p₀, q) := by
    have h1 := ImmersionOpen.continuousAt_fderiv
      (K := fun p => T.followChart β (κ p)) (T.contDiffAt_followChart_family β (hκ q))
    have h2 : ContinuousAt
        (fun z : P × (ℝ × ℝ) => fderiv ℝ (T.followChart β (κ z.1)) z.2 (0, 1)) (p₀, q) :=
      h1.clm_apply continuousAt_const
    exact (continuous_snd.comp continuous_snd).continuousAt.comp h2
  refine hc.eventually (isOpen_Ioi.mem_nhds ?_)
  show 0 < (fderiv ℝ (T.followChart β (κ p₀)) q (0, 1)).2.2
  rw [h0]
  exact hT q hq

end Family

end Tail

/-! ### The positions of the legs in a family of diagrams -/

section LegPositions

/-- In a diagram `D'` with the graph of `D`, the ribbons `γ` and the squares `κ`, the leg that
corresponds to a leg `ℓ` of `D` is attached at a position in `[0, 1]`, at which the square of
its coupon passes through the end of its ribbon. -/
theorem legX_cast_spec {D' : Diagram A' B'} (e : D'.graph = D.graph)
    {γ : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r s)
    (hκ : ∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c) (ℓ : D.graph.Leg) :
    D'.legX (ℓ.cast e.symm) ∈ Icc (0 : ℝ) 1 ∧
      κ ℓ.coupon (D'.legX (ℓ.cast e.symm), level ℓ.top) =
        γ (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) := by
  have h1 := D'.legX_mem_Ioo (ℓ.cast e.symm)
  have h2 := D'.strand_legEnd (ℓ.cast e.symm)
  rw [legEnd_cast e.symm ℓ, hγ _ _ (level_mem_Icc _)] at h2
  rw [← hκ]
  exact ⟨⟨h1.1.le, h1.2.le⟩, h2.symm⟩

variable {P : Type*} [TopologicalSpace P] {γ : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {p₀ : P}

/-- **The legs stay near their positions.** For the parameters near one at which the family is
the diagram, every system of positions in `[0, 1]` at which the squares of the family pass
through the ends of the ribbons of the legs is near the positions of the legs of the
diagram. -/
theorem eventually_forall_mem_of_legX
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContinuousAt (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    {U : Set (D.graph.Leg → ℝ)} (hU : U ∈ 𝓝 D.legX) :
    ∀ᶠ p in 𝓝 p₀, ∀ x : D.graph.Leg → ℝ,
      (∀ ℓ, x ℓ ∈ Icc (0 : ℝ) 1 ∧ κ ℓ.coupon p (x ℓ, level ℓ.top) =
        γ (D.graph.legEnd ℓ).1 p (level (D.graph.legEnd ℓ).2)) → x ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, -, t, ht, hsub⟩ := hU
  have key : ∀ ℓ : D.graph.Leg, ∀ᶠ p in 𝓝 p₀, ∀ y ∈ Icc (0 : ℝ) 1,
      κ ℓ.coupon p (y, level ℓ.top) = γ (D.graph.legEnd ℓ).1 p (level (D.graph.legEnd ℓ).2) →
        y ∈ t ℓ := by
    intro ℓ
    refine ImmersionOpen.eventually_forall_mem_of_eq
      (K := fun p y => κ ℓ.coupon p (y, level ℓ.top))
      (g := fun p => γ (D.graph.legEnd ℓ).1 p (level (D.graph.legEnd ℓ).2)) isCompact_Icc
      (ht ℓ) ?_ ?_ ?_
    · intro y _
      exact ContinuousAt.comp (g := uncurry (κ ℓ.coupon))
        (f := fun z : P × ℝ => (z.1, (z.2, level ℓ.top))) (x := (p₀, y))
        (hκ ℓ.coupon _) (by fun_prop)
    · exact ContinuousAt.comp (g := uncurry (γ (D.graph.legEnd ℓ).1))
        (f := fun p : P => (p, level (D.graph.legEnd ℓ).2)) (x := p₀)
        (hγ _ _ (level_mem_Icc _)) (by fun_prop)
    · intro y hy hyeq
      have h1 : D.plaque ℓ.coupon (y, level ℓ.top) = D.plaque ℓ.coupon (D.legBase ℓ) := by
        rw [← D.strand_legEnd ℓ, ← hγ₀ _ _ (level_mem_Icc _), ← hκ₀]
        exact hyeq
      exact congrArg Prod.fst (D.plaque_injective _ _ _ _ ⟨hy, level_mem_Icc _⟩
        (D.legBase_mem_unitSquare ℓ) h1).2
  filter_upwards [eventually_all.2 key] with p hp x hx
  exact hsub fun ℓ _ => hp ℓ (x ℓ) (hx ℓ).1 (hx ℓ).2

end LegPositions

namespace TailSystem

/-! ### Continuations of legs attached at other positions -/

section LegCurveFrom

variable (τ : D.TailSystem)

/-- The continuation in the chart of its coupon of a leg that is attached at the position `x`
of its base: the plane curve `legCurve` with `x` in the place of the position of the leg. -/
def legCurveFrom (ℓ : D.graph.Leg) (x s : ℝ) : ℝ × ℝ :=
  if ℓ.top then shiftCurve x (τ.legColumn ℓ) s
  else turnCurve (τ ℓ.coupon).turnSize x (τ.legColumn ℓ) (τ.turnHeight ℓ) s

theorem legCurveFrom_legX (ℓ : D.graph.Leg) : τ.legCurveFrom ℓ (D.legX ℓ) = τ.legCurve ℓ := rfl

theorem continuous_legCurveFrom (ℓ : D.graph.Leg) :
    Continuous fun z : ℝ × ℝ => τ.legCurveFrom ℓ z.1 z.2 := by
  unfold legCurveFrom
  split_ifs
  · exact (contDiff_shiftCurve (E := ℝ × ℝ) contDiff_fst contDiff_const contDiff_snd).continuous
  · exact (contDiff_turnCurve (E := ℝ × ℝ) _ _ contDiff_fst contDiff_const
      contDiff_snd).continuous

/-- The points of the chart of a coupon that lie on the continuations of its legs, when the leg
`ℓ` is attached at the position `x ℓ`. -/
def coreFrom (x : D.graph.Leg → ℝ) (c : Fin D.graph.coupons) : Set (ℝ × ℝ) :=
  ⋃ ℓ : D.graph.Leg, ⋃ (_ : ℓ.coupon = c), τ.legCurveFrom ℓ (x ℓ) '' Icc 0 (τ.legTime ℓ)

end LegCurveFrom

/-! ### Tail systems of two diagrams with the same numbers -/

section Congr

variable {D' : Diagram A' B'} (τ' : D'.TailSystem) (τ : D.TailSystem) {ℓ' : D'.graph.Leg}
  {ℓ : D.graph.Leg}

/-- Two legs at the same place of two coupons with the same numbers of legs, whose tails have
the same column and width, have the same column. -/
theorem legColumn_congr (hc : (τ' ℓ'.coupon).column = (τ ℓ.coupon).column)
    (hw : (τ' ℓ'.coupon).halfWidth = (τ ℓ.coupon).halfWidth) (ht : ℓ'.top = ℓ.top)
    (hi : (ℓ'.idx : ℕ) = ℓ.idx)
    (hn : ∀ b, (D'.graph.legs ℓ'.coupon b).length = (D.graph.legs ℓ.coupon b).length) :
    τ'.legColumn ℓ' = τ.legColumn ℓ := by
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain ⟨c, top, i⟩ := ℓ
  simp only at hc hw ht hi hn
  subst ht
  simp only [legColumn, Tail.cableColumn, legIndex, Tail.numLegs, hc, hw, hi, hn]

/-- The continuations in the chart of two legs at the same place of two coupons with the same
numbers of legs, whose tails have the same column and width, are the same plane curves. -/
theorem legCurveFrom_congr (hc : (τ' ℓ'.coupon).column = (τ ℓ.coupon).column)
    (hw : (τ' ℓ'.coupon).halfWidth = (τ ℓ.coupon).halfWidth) (ht : ℓ'.top = ℓ.top)
    (hi : (ℓ'.idx : ℕ) = ℓ.idx)
    (hn : ∀ b, (D'.graph.legs ℓ'.coupon b).length = (D.graph.legs ℓ.coupon b).length) :
    τ'.legCurveFrom ℓ' = τ.legCurveFrom ℓ := by
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain ⟨c, top, i⟩ := ℓ
  simp only at hc hw ht hi hn
  subst ht
  funext x s
  simp only [legCurveFrom, legColumn, Tail.cableColumn, legIndex, Tail.numLegs, turnHeight,
    Tail.turnSize, Tail.numBottom, hc, hw, hi, hn]

/-- The continuations of two legs at the same place of two coupons with the same numbers of
legs, whose tails have the same depth, reach the lower edge of the band at the same time. -/
theorem legTime_congr (hd : (τ' ℓ'.coupon).depth = (τ ℓ.coupon).depth) (ht : ℓ'.top = ℓ.top)
    (hi : (ℓ'.idx : ℕ) = ℓ.idx)
    (hn : ∀ b, (D'.graph.legs ℓ'.coupon b).length = (D.graph.legs ℓ.coupon b).length) :
    τ'.legTime ℓ' = τ.legTime ℓ := by
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain ⟨c, top, i⟩ := ℓ
  simp only at hd ht hi hn
  subst ht
  simp only [legTime, turnHeight, Tail.turnSize, Tail.numBottom, hd, hi, hn]

end Congr

/-! ### Tail systems that follow a tail system -/

/-- `τ'.Follows τ β e`: the tail system `τ'` of a diagram `D'` with the graph of `D` is the tail
system `τ` of `D` moved with the squares of the coupons of `D'` by the blends `β`: the chart of
every tail of `τ'` is the chart of the tail of `τ` moved with the square of the coupon, with the
same column, width, depth and shift, and its margin is the margin of the blend. -/
structure Follows {D' : Diagram A' B'} (τ' : D'.TailSystem) (τ : D.TailSystem)
    (β : ∀ c, (τ c).Blend) (e : D'.graph = D.graph) : Prop where
  chart : ∀ c, (τ' (Fin.cast (congrArg coupons e.symm) c)).chart =
    (τ c).followChart (β c) (D'.plaque (Fin.cast (congrArg coupons e.symm) c))
  column : ∀ c, (τ' (Fin.cast (congrArg coupons e.symm) c)).column = (τ c).column
  halfWidth : ∀ c, (τ' (Fin.cast (congrArg coupons e.symm) c)).halfWidth = (τ c).halfWidth
  depth : ∀ c, (τ' (Fin.cast (congrArg coupons e.symm) c)).depth = (τ c).depth
  shift : ∀ c, (τ' (Fin.cast (congrArg coupons e.symm) c)).shift = (τ c).shift
  margin : ∀ c, (τ' (Fin.cast (congrArg coupons e.symm) c)).margin = (β c).margin

namespace Follows

variable {D' : Diagram A' B'} {τ' : D'.TailSystem} {τ : D.TailSystem} {β : ∀ c, (τ c).Blend}
  {e : D'.graph = D.graph}

theorem band (h : τ'.Follows τ β e) (c : Fin D.graph.coupons) :
    (τ' (Fin.cast (congrArg coupons e.symm) c)).band = (τ c).band := by
  unfold Tail.band
  rw [h.column, h.halfWidth, h.depth]

/-- The continuation in the chart of a leg of the following system is the continuation of the
leg of the followed system, attached at the position of the leg in the new diagram. -/
theorem legCurve (h : τ'.Follows τ β e) (ℓ : D.graph.Leg) :
    τ'.legCurve (ℓ.cast e.symm) = τ.legCurveFrom ℓ (D'.legX (ℓ.cast e.symm)) := by
  rw [← τ'.legCurveFrom_legX]
  exact congrFun (legCurveFrom_congr τ' τ (h.column ℓ.coupon) (h.halfWidth ℓ.coupon) rfl rfl
    fun b => length_legs_cast e.symm ℓ.coupon b) _

theorem legTime (h : τ'.Follows τ β e) (ℓ : D.graph.Leg) :
    τ'.legTime (ℓ.cast e.symm) = τ.legTime ℓ :=
  legTime_congr τ' τ (h.depth ℓ.coupon) rfl rfl fun b => length_legs_cast e.symm ℓ.coupon b

/-- The continuations of the legs of a coupon of the following system lie on the continuations
of the legs of the followed system, attached at their positions in the new diagram. -/
theorem core_subset (h : τ'.Follows τ β e) (c : Fin D.graph.coupons) :
    τ'.core (Fin.cast (congrArg coupons e.symm) c) ⊆
      τ.coreFrom (fun ℓ => D'.legX (ℓ.cast e.symm)) c := by
  intro q hq
  obtain ⟨ℓ', hq⟩ := mem_iUnion.1 hq
  obtain ⟨hℓ', hq⟩ := mem_iUnion.1 hq
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : D.graph.Leg, ℓ.cast e.symm = ℓ' := ⟨ℓ'.cast e, Leg.cast_cast e ℓ'⟩
  have hc : ℓ.coupon = c := Fin.cast_injective _ hℓ'
  rw [h.legCurve, h.legTime] at hq
  exact mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨hc, hq⟩⟩

theorem legColumn (h : τ'.Follows τ β e) (ℓ : D.graph.Leg) :
    τ'.legColumn (ℓ.cast e.symm) = τ.legColumn ℓ :=
  legColumn_congr τ' τ (h.column ℓ.coupon) (h.halfWidth ℓ.coupon) rfl rfl
    fun b => length_legs_cast e.symm ℓ.coupon b

/-- If the ribbons of the two diagrams have the same colours, the legs of the following system
have the feet of the legs of the followed system. -/
theorem foot (h : τ'.Follows τ β e)
    (hcol : ∀ r, D'.colouring.ribbon (Fin.cast (congrArg ribbons e.symm) r) =
      D.colouring.ribbon r) (ℓ : D.graph.Leg) : τ'.foot (ℓ.cast e.symm) = τ.foot ℓ := by
  have h1 := legEnd_cast e.symm ℓ
  have h2 := h.legColumn ℓ
  have h3 : (τ' (ℓ.cast e.symm).coupon).shift = (τ ℓ.coupon).shift := h.shift ℓ.coupon
  have h4 := hcol (D.graph.legEnd ℓ).1
  have h5 := upward_cast e.symm (D.graph.legEnd ℓ) false
  simp only [TailSystem.foot, h1, h2, h3, h4, h5]

/-- If the ribbons of the two diagrams have the same colours, the following system has the feet
of the followed system. -/
theorem feet_eq (h : τ'.Follows τ β e)
    (hcol : ∀ r, D'.colouring.ribbon (Fin.cast (congrArg ribbons e.symm) r) =
      D.colouring.ribbon r) : τ'.feet = τ.feet := by
  ext z
  constructor
  · rintro ⟨ℓ', rfl⟩
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ : D.graph.Leg, ℓ.cast e.symm = ℓ' := ⟨ℓ'.cast e, Leg.cast_cast e ℓ'⟩
    exact ⟨ℓ, (h.foot hcol ℓ).symm⟩
  · rintro ⟨ℓ, rfl⟩
    exact ⟨ℓ.cast e.symm, h.foot hcol ℓ⟩

end Follows

/-! ### Families of diagrams -/

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (τ : D.TailSystem)
  (β : ∀ c, (τ c).Blend) {γ : Fin D.graph.ribbons → P → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin D.graph.coupons → P → ℝ × ℝ → ℝ × ℝ × ℝ} {p₀ : P}

/-- The ribbons of a continuous family stay off the bands of the followed charts, for the
parameters near one at which they are the ribbons of the diagram and the bands of the tails
meet no ribbon. -/
theorem eventually_strand_notMem_followChart
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (h : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∉ (τ c).chart '' (τ c).band) :
    ∀ᶠ p in 𝓝 p₀, ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1,
      γ r p s ∉ (τ c).followChart (β c) (κ c p) '' (τ c).band := by
  refine eventually_all.2 fun c => eventually_all.2 fun r => ?_
  have h0 : (τ c).followChart (β c) (κ c p₀) = (τ c).chart := by
    rw [hκ₀, Tail.followChart_plaque]
  have hd : Disjoint (γ r p₀ '' Icc (0 : ℝ) 1)
      ((τ c).followChart (β c) (κ c p₀) '' (τ c).band) := by
    rw [h0]
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ hmem
    exact h c r s hs (hγ₀ r s hs ▸ hmem)
  filter_upwards [ImmersionOpen.eventually_disjoint_image_image
    (L := fun p => (τ c).followChart (β c) (κ c p)) isCompact_Icc (τ c).isCompact_band (hγ r)
    (fun q _ => ((τ c).contDiffAt_followChart_family (β c) (hκ c q)).continuousAt) hd]
    with p hp s hs hmem
  exact disjoint_left.1 hp (mem_image_of_mem _ hs) hmem

/-- The positions near those of the legs of the bottom bases are on the left of the bands. -/
theorem eventually_lt_column : ∀ᶠ x in 𝓝 (D.legX : D.graph.Leg → ℝ), ∀ ℓ : D.graph.Leg,
    ℓ.top = false → x ℓ < (τ ℓ.coupon).column - (τ ℓ.coupon).halfWidth := by
  refine eventually_all.2 fun ℓ => ?_
  by_cases hℓ : ℓ.top = false
  · have h1 : D.legX ℓ < (τ ℓ.coupon).column - (τ ℓ.coupon).halfWidth := by
      have h := D.legX_mem_legPos ℓ
      rw [hℓ] at h
      exact (τ ℓ.coupon).lt_column _ h
    have h2 : ContinuousAt (fun x : D.graph.Leg → ℝ => x ℓ) D.legX :=
      (continuous_apply ℓ).continuousAt
    exact (h2.eventually (isOpen_Iio.mem_nhds h1)).mono fun x hx _ => hx
  · exact Eventually.of_forall fun x h => absurd h hℓ

/-- **The followed charts stay injective on the continuations and the bands.** If the chart of
every tail is injective on its band and the continuations of the legs of its coupon, then for
the parameters near `p₀` and the positions near those of the legs, the followed charts are
injective on their bands and the continuations of the legs attached at these positions. -/
theorem eventually_injOn_coreFrom (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hinj : ∀ c, InjOn (τ c).chart (τ.core c ∪ (τ c).band)) :
    ∀ᶠ y : P × (D.graph.Leg → ℝ) in 𝓝 (p₀, D.legX), ∀ c,
      InjOn ((τ c).followChart (β c) (κ c y.1)) (τ.coreFrom y.2 c ∪ (τ c).band) := by
  refine eventually_all.2 fun c => ?_
  have h0 : (τ c).followChart (β c) (κ c p₀) = (τ c).chart := by
    rw [hκ₀, Tail.followChart_plaque]
  have hunion : ∀ x : D.graph.Leg → ℝ, (⋃ i : Option D.graph.Leg,
      (fun z : ℝ × ℝ => i.elim z fun ℓ => τ.legCurveFrom ℓ (x ℓ) z.1) ''
        i.elim (τ c).band fun ℓ =>
          {z | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) (τ.legTime ℓ) ×ˢ ({0} : Set ℝ)}) =
      τ.coreFrom x c ∪ (τ c).band := by
    intro x
    ext q
    simp only [mem_iUnion, mem_union, coreFrom, mem_image]
    constructor
    · rintro ⟨_ | ℓ, z, hz, rfl⟩
      · exact Or.inr hz
      · exact Or.inl ⟨ℓ, hz.1, z.1, hz.2.1, rfl⟩
    · rintro (⟨ℓ, hc, s, hs, rfl⟩ | hq)
      · exact ⟨some ℓ, (s, 0), ⟨hc, hs, rfl⟩, rfl⟩
      · exact ⟨none, q, hq, rfl⟩
  have key := ImmersionOpen.eventually_injOn_iUnion_image (ι := Option D.graph.Leg)
    (K := fun p => (τ c).followChart (β c) (κ c p))
    (π := fun y : P × (D.graph.Leg → ℝ) => y.1)
    (G := fun i y z => i.elim z fun ℓ => τ.legCurveFrom ℓ (y.2 ℓ) z.1)
    (S := fun i => i.elim (τ c).band fun ℓ =>
      {z | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) (τ.legTime ℓ) ×ˢ ({0} : Set ℝ)})
    (x₀ := (p₀, D.legX)) ?_ continuousAt_fst ?_ ?_ ?_ ?_
  · filter_upwards [key] with y hy
    rw [← hunion y.2]
    exact hy
  · rintro (_ | ℓ)
    · exact (τ c).isCompact_band
    · show IsCompact {z : ℝ × ℝ | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) (τ.legTime ℓ) ×ˢ ({0} : Set ℝ)}
      by_cases hc : ℓ.coupon = c
      · have h : {z : ℝ × ℝ | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) (τ.legTime ℓ) ×ˢ ({0} : Set ℝ)} =
            Icc (0 : ℝ) (τ.legTime ℓ) ×ˢ ({0} : Set ℝ) :=
          Set.ext fun z => and_iff_right hc
        rw [h]
        exact isCompact_Icc.prod isCompact_singleton
      · have h : {z : ℝ × ℝ | ℓ.coupon = c ∧ z ∈ Icc (0 : ℝ) (τ.legTime ℓ) ×ˢ ({0} : Set ℝ)} =
            ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz => hc hz.1
        rw [h]
        exact isCompact_empty
  · rintro (_ | ℓ) z _
    · exact continuousAt_snd
    · exact ((τ.continuous_legCurveFrom ℓ).comp (by fun_prop :
        Continuous fun w : (P × (D.graph.Leg → ℝ)) × (ℝ × ℝ) => (w.1.2 ℓ, w.2.1))).continuousAt
  · intro i z _
    exact (τ c).contDiffAt_followChart_family (β c) (hκ c _)
  · rintro (_ | ℓ) z hz
    · show Injective (fderiv ℝ ((τ c).followChart (β c) (κ c p₀)) z)
      rw [h0]
      exact (τ c).chart_immersion z (Or.inr hz)
    · show Injective (fderiv ℝ ((τ c).followChart (β c) (κ c p₀))
        (τ.legCurveFrom ℓ (D.legX ℓ) z.1))
      rw [h0]
      obtain ⟨hc, hz1, -⟩ := hz
      subst hc
      exact (τ ℓ.coupon).chart_immersion _ (τ.legCurve_mem_region ℓ hz1)
  · show InjOn ((τ c).followChart (β c) (κ c p₀)) _
    rw [h0]
    have h := hunion D.legX
    rw [h]
    exact hinj c

/-- **The bands of the followed charts stay off the continuations of the other coupons.** -/
theorem eventually_disjoint_coreFrom (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hdis : ∀ c c', c ≠ c' →
      Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' τ.core c')) :
    ∀ᶠ y : P × (D.graph.Leg → ℝ) in 𝓝 (p₀, D.legX), ∀ c c', c ≠ c' →
      Disjoint ((τ c).followChart (β c) (κ c y.1) '' (τ c).band)
        ((τ c').followChart (β c') (κ c' y.1) '' τ.coreFrom y.2 c') := by
  refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
  by_cases hcc : c = c'
  · exact Eventually.of_forall fun y h => absurd hcc h
  have h0 : ∀ c, (τ c).followChart (β c) (κ c p₀) = (τ c).chart := fun c => by
    rw [hκ₀, Tail.followChart_plaque]
  have key : ∀ ℓ : D.graph.Leg, ∀ᶠ y : P × (D.graph.Leg → ℝ) in 𝓝 (p₀, D.legX),
      ℓ.coupon = c' → Disjoint ((τ c).followChart (β c) (κ c y.1) '' (τ c).band)
        ((fun s => (τ c').followChart (β c') (κ c' y.1) (τ.legCurveFrom ℓ (y.2 ℓ) s)) ''
          Icc 0 (τ.legTime ℓ)) := by
    intro ℓ
    by_cases hℓ : ℓ.coupon = c'
    swap
    · exact Eventually.of_forall fun y h => absurd h hℓ
    refine (ImmersionOpen.eventually_disjoint_image_image
      (K := fun y : P × (D.graph.Leg → ℝ) => (τ c).followChart (β c) (κ c y.1))
      (L := fun (y : P × (D.graph.Leg → ℝ)) (s : ℝ) =>
        (τ c').followChart (β c') (κ c' y.1) (τ.legCurveFrom ℓ (y.2 ℓ) s))
      (τ c).isCompact_band isCompact_Icc ?_ ?_ ?_).mono fun y hy _ => hy
    · intro q _
      exact ContinuousAt.comp (g := uncurry fun p => (τ c).followChart (β c) (κ c p))
        (f := fun w : (P × (D.graph.Leg → ℝ)) × (ℝ × ℝ) => (w.1.1, w.2))
        (x := ((p₀, D.legX), q))
        ((τ c).contDiffAt_followChart_family (β c) (hκ c q)).continuousAt (by fun_prop)
    · intro s _
      exact ContinuousAt.comp (g := uncurry fun p => (τ c').followChart (β c') (κ c' p))
        (f := fun w : (P × (D.graph.Leg → ℝ)) × ℝ =>
          (w.1.1, τ.legCurveFrom ℓ (w.1.2 ℓ) w.2))
        (x := ((p₀, D.legX), s))
        ((τ c').contDiffAt_followChart_family (β c') (hκ c' _)).continuousAt
        (continuousAt_fst.fst.prodMk ((τ.continuous_legCurveFrom ℓ).comp (by fun_prop :
          Continuous fun w : (P × (D.graph.Leg → ℝ)) × ℝ => (w.1.2 ℓ, w.2))).continuousAt)
    · show Disjoint ((τ c).followChart (β c) (κ c p₀) '' (τ c).band)
        ((fun s => (τ c').followChart (β c') (κ c' p₀) (τ.legCurveFrom ℓ (D.legX ℓ) s)) ''
          Icc 0 (τ.legTime ℓ))
      rw [h0 c, h0 c']
      refine (hdis c c' hcc).mono_right ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨τ.legCurve ℓ s, mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨hℓ, s, hs, rfl⟩⟩, rfl⟩
  filter_upwards [eventually_all.2 key] with y hy _
  simp only [coreFrom, image_iUnion, disjoint_iUnion_right, image_image]
  exact hy

/-! ### Tail systems follow a family of diagrams -/

/-- **A tail system follows a family of diagrams.** Let `τ` be a tail system of a diagram `D`,
with a blend for every tail, and let `γ r p` and `κ c p` be families of curves and of squares,
the curves continuous and the squares continuously differentiable in the parameter and the
point, that are the ribbons and the squares of `D` at the parameter `p₀`. Then for all
parameters `p` near `p₀`, every diagram with the graph of `D`, the ribbons `γ r p` and the
squares `κ c p` has a tail system that follows `τ`. -/
theorem eventually_exists_follows
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c) :
    ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r p s) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∃ τ' : D'.TailSystem, τ'.Follows τ β e := by
  have h1 := eventually_forall_mem_of_legX hγ (fun c q => (hκ c q).continuousAt) hγ₀ hκ₀ τ.eventually_lt_column
  have h2 := eventually_all.2 fun c =>
    (τ c).eventually_injective_fderiv_followChart (β c) (hκ c) (hκ₀ c)
  have h3 := eventually_all.2 fun c =>
    (τ c).eventually_followChart_mem_openCube (β c) (hκ c) (hκ₀ c)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 A' B' D' e hs hpl
  have hW := hp1 _ (legX_cast_spec e hs hpl)
  have hplaque : ∀ c' : Fin D'.graph.coupons,
      D'.plaque c' = κ (Fin.cast (congrArg coupons e) c') p :=
    fun c' => hpl (Fin.cast (congrArg coupons e) c')
  refine ⟨fun c' => (τ (Fin.cast (congrArg coupons e) c')).follow (β _) c' ?_ ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hx
    have h4 : D'.legX (((⟨c', false, Fin.cast (D'.length_legPos c' false) n⟩ :
        D'.graph.Leg).cast e).cast e.symm) < _ :=
      hW ((⟨c', false, Fin.cast (D'.length_legPos c' false) n⟩ : D'.graph.Leg).cast e) rfl
    rw [Leg.cast_cast, D'.legX_eq_get] at h4
    exact h4
  · rw [hplaque c']
    exact hp2 _
  · rw [hplaque c']
    exact hp3 _
  · exact ⟨fun c => rfl, fun c => rfl, fun c => rfl, fun c => rfl, fun c => rfl, fun c => rfl⟩

/-- **Clear tail systems are followed by clear tail systems.** In the situation of
`eventually_exists_follows`, if `τ` is clear, then for all parameters `p` near `p₀` every tail
system that follows `τ` in a diagram with the graph of `D`, the ribbons `γ r p` and the squares
`κ c p` is clear. -/
theorem eventually_isClear_of_follows
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hτ : τ.IsClear) :
    ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r p s) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∀ τ' : D'.TailSystem, τ'.Follows τ β e → τ'.IsClear := by
  have h1 := τ.eventually_strand_notMem_followChart β hγ hκ hγ₀ hκ₀ hτ.strand_notMem
  have h2 := (τ.eventually_injOn_coreFrom β hκ hκ₀ hτ.injOn).and
    (τ.eventually_disjoint_coreFrom β hκ hκ₀ hτ.disjoint)
  rw [nhds_prod_eq] at h2
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h2
  have h3 := eventually_forall_mem_of_legX hγ (fun c q => (hκ c q).continuousAt) hγ₀ hκ₀ hpb
  filter_upwards [h1, hpa, h3] with p hp1 hp2 hp3 A' B' D' e hs hpl τ' hf
  obtain ⟨hinj, hdis⟩ := hab hp2 (hp3 _ (legX_cast_spec e hs hpl))
  have hc : ∀ c' : Fin D'.graph.coupons, ∃ c, Fin.cast (congrArg coupons e.symm) c = c' :=
    fun c' => ⟨Fin.cast (congrArg coupons e) c', rfl⟩
  have hr : ∀ r' : Fin D'.graph.ribbons, ∃ r, Fin.cast (congrArg ribbons e.symm) r = r' :=
    fun r' => ⟨Fin.cast (congrArg ribbons e) r', rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c' r' s hs'
    obtain ⟨c, rfl⟩ := hc c'
    obtain ⟨r, rfl⟩ := hr r'
    rw [hs r s hs', hf.chart, hf.band, hpl]
    exact hp1 c r s hs'
  · intro c₁' c₂' hne
    obtain ⟨c₁, rfl⟩ := hc c₁'
    obtain ⟨c₂, rfl⟩ := hc c₂'
    have hne' : c₁ ≠ c₂ := fun h => hne (congrArg _ h)
    rw [hf.chart, hf.band, hf.chart, hpl, hpl]
    exact (hdis c₁ c₂ hne').mono_right (image_mono (hf.core_subset c₂))
  · intro c'
    obtain ⟨c, rfl⟩ := hc c'
    rw [hf.chart, hf.band, hpl]
    exact (hinj c).mono (union_subset_union_left _ (hf.core_subset c))

/-- **Descending tails are followed by descending tails.** If the tails of `τ` descend, then
for all parameters `p` near `p₀` the tails of every tail system that follows `τ` in a diagram
with the graph of `D` and the squares `κ c p` descend. -/
theorem eventually_isMonotone_of_follows (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hκ₀ : ∀ c, κ c p₀ = D.plaque c) (hτ : ∀ c, (τ c).IsMonotone) :
    ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∀ τ' : D'.TailSystem, τ'.Follows τ β e → ∀ c', (τ' c').IsMonotone := by
  have h1 := eventually_all.2 fun c =>
    (τ c).eventually_followChart_monotone (β c) (hκ c) (hκ₀ c) (hτ c)
  filter_upwards [h1] with p hp A' B' D' e hpl τ' hf c'
  obtain ⟨c, rfl⟩ : ∃ c, Fin.cast (congrArg coupons e.symm) c = c' :=
    ⟨Fin.cast (congrArg coupons e) c', rfl⟩
  unfold Tail.IsMonotone
  rw [hf.chart, hf.band, hpl]
  exact hp c

/-- **Clear descending tail systems follow a family of diagrams.** Let `τ` be a clear tail
system with descending tails of a diagram `D`, with a blend for every tail, and let `γ r p` and
`κ c p` be families of curves and of squares, the curves continuous and the squares continuously
differentiable in the parameter and the point, that are the ribbons and the squares of `D` at
the parameter `p₀`. Then for all parameters `p` near `p₀`, every diagram with the graph of `D`,
the ribbons `γ r p` and the squares `κ c p` has a clear tail system with descending tails that
follows `τ`. -/
theorem eventually_exists_follows_isClear
    (hγ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (uncurry (γ r)) (p₀, s))
    (hκ : ∀ c q, ContDiffAt ℝ 1 (uncurry (κ c)) (p₀, q))
    (hγ₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r p₀ s = D.strand r s) (hκ₀ : ∀ c, κ c p₀ = D.plaque c)
    (hτ : τ.IsClear) (hm : ∀ c, (τ c).IsMonotone) :
    ∀ᶠ p in 𝓝 p₀, ∀ {A' B' : Boundary C} (D' : Diagram A' B') (e : D'.graph = D.graph),
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        D'.strand (Fin.cast (congrArg ribbons e.symm) r) s = γ r p s) →
      (∀ c, D'.plaque (Fin.cast (congrArg coupons e.symm) c) = κ c p) →
      ∃ τ' : D'.TailSystem, τ'.Follows τ β e ∧ τ'.IsClear ∧ ∀ c', (τ' c').IsMonotone := by
  filter_upwards [τ.eventually_exists_follows β hγ hκ hγ₀ hκ₀,
    τ.eventually_isClear_of_follows β hγ hκ hγ₀ hκ₀ hτ,
    τ.eventually_isMonotone_of_follows β hκ hκ₀ hm] with p h1 h2 h3 A' B' D' e hs hpl
  obtain ⟨τ', hf⟩ := h1 D' e hs hpl
  exact ⟨τ', hf, h2 D' e hs hpl τ' hf, h3 D' e hpl τ' hf⟩

end Family

end TailSystem

end Diagram

end RibbonGraphB

end
