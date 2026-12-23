/-
Tails of the coupons of a ribbon diagram, and the ribbons of the diagram cut along its tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.Planar
import Canon.Lemmas.RibbonGraph.TangleBridge.Family

/-!
# Tails of coupons and the cut of a ribbon diagram

A tail of a coupon of a ribbon diagram is a band that hangs from the bottom base of the coupon
and ends on the centre line of the bottom face of the cube. The diagram is cut along a system of
tails: the coupons are removed, and every ribbon attached to a coupon is continued across the
square of the coupon and down its tail to the bottom face, where it ends at a foot. The result
has no coupons; its bottom consists of the bottom of the diagram and of the feet.

## Main definitions

* `RibbonGraphB.Leg`, `RibbonGraphB.legEnd`, `RibbonGraphB.legOf`: the places at which bases of
  ribbons are attached to the coupons of a ribbon graph.
* `RibbonGraphB.cut`: the ribbon graph with the same ribbons and no coupons.
* `RibbonGraphB.Diagram.Tail`: a tail of a coupon, given by an extension of the square of the
  coupon to a chart of the band.
* `RibbonGraphB.Diagram.TailSystem`, `RibbonGraphB.Diagram.TailSystem.IsClear`: a tail for every
  coupon; the system is clear when every band meets only the continuations that run down it and
  these are embedded.
* `RibbonGraphB.Diagram.TailSystem.IsSeparated`: the continuations are embedded, pairwise
  disjoint and meet the ribbons only inside the squares.
* `RibbonGraphB.Diagram.TailSystem.legCurve`, `cont`, `contFrame`: the continuation of a ribbon
  attached to a coupon, in the chart and in space, with its framing.
* `RibbonGraphB.Diagram.TailSystem.cutStrand`, `cutFraming`: the ribbons of the cut diagram.
* `RibbonGraphB.Diagram.TailSystem.feet`: the feet, as coloured framed points of the square.

In the chart of the coupon `c`, with `n` ribbons attached to the bottom base and `m` to the top
base, the band is the rectangle below the bottom base over the columns between
`column - halfWidth` and `column + halfWidth`. The continuations run down the `n + m` columns
`cableColumn k`, from left to right: the ribbons of the bottom base in the reversed order, each
after a turn inside the square, and then the ribbons of the top base in their order.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Legs of a ribbon graph -/

/-- A leg of a ribbon graph: a coupon, one of its two bases, and a place in the list of the bases
of ribbons attached to it. -/
structure Leg (Γ : RibbonGraphB) where
  /-- The coupon of the leg. -/
  coupon : Fin Γ.coupons
  /-- Whether the leg is attached to the top base of its coupon. -/
  top : Bool
  /-- The place of the leg along the base. -/
  idx : Fin (Γ.legs coupon top).length

/-- Legs as triples. -/
def legEquiv (Γ : RibbonGraphB) :
    Γ.Leg ≃ Σ c : Fin Γ.coupons, Σ top : Bool, Fin (Γ.legs c top).length where
  toFun ℓ := ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (Γ : RibbonGraphB) : Fintype Γ.Leg :=
  Fintype.ofEquiv _ Γ.legEquiv.symm

/-- The base of a ribbon that is attached at a leg. -/
def legEnd (Γ : RibbonGraphB) (ℓ : Γ.Leg) : Fin Γ.ribbons × Bool :=
  (Γ.legs ℓ.coupon ℓ.top).get ℓ.idx

/-- The leg at which a base of a ribbon is attached, if it is attached to a coupon. -/
def legOf (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) : Option Γ.Leg :=
  if h : ∃ ℓ, Γ.legEnd ℓ = b then some (Classical.choose h) else none

/-- The ribbon graph with the same ribbons and no coupons: the graph of a diagram from which
the coupons have been cut out. -/
def cut (Γ : RibbonGraphB) : RibbonGraphB where
  ribbons := Γ.ribbons
  coupons := 0
  dir := Γ.dir
  annular := Γ.annular
  legs c _ := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- The vector product of two vectors of space. -/
def cross3 (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The normal vector of a chart of a surface at a point: the vector product of its two partial
derivatives. -/
def chartNormal (K : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cross3 (fderiv ℝ K q (1, 0)) (fderiv ℝ K q (0, 1))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The positions along a base of a coupon of the ribbons attached to it, in their order. -/
def legPos (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) : List ℝ :=
  Classical.choose (D.legs_attached c top)

/-- The position of a leg along its base. -/
def legX (D : Diagram A B) (ℓ : D.graph.Leg) : ℝ :=
  (D.legPos ℓ.coupon ℓ.top).getD ℓ.idx 0

/-- The point of the unit square at which a leg is attached. -/
def legBase (D : Diagram A B) (ℓ : D.graph.Leg) : ℝ × ℝ :=
  (D.legX ℓ, level ℓ.top)

/-- A tail of the coupon `c` of a ribbon diagram: a band that hangs from the bottom base of the
coupon, on the right of the ribbons attached to that base, and ends on the centre line of the
bottom face of the cube.

The band is given by a chart that continues the square of the coupon: `chart` is a smooth map of
the plane that agrees with the square of the coupon above the height `-margin`, and the band is
the image of the rectangle of the points `(q₁, q₂)` with `|q₁ - column| ≤ halfWidth` and
`-depth ≤ q₂ ≤ 0`. The chart is an immersion on the union of the unit square and this
rectangle. Below the height `margin - depth` it is the map `(q₁, q₂) ↦ (1 / 2, shift + q₁,
q₂ + depth)`, so that the band ends vertically on the centre line `x = 1 / 2` of the bottom face
with its front towards the first coordinate direction. Above its lower edge the band lies in the
open cube. -/
structure Tail (D : Diagram A B) (c : Fin D.graph.coupons) where
  /-- The chart of the coupon and of the band. -/
  chart : ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The middle column of the band. -/
  column : ℝ
  /-- Half the width of the band. -/
  halfWidth : ℝ
  /-- The length of the band in the chart. -/
  depth : ℝ
  /-- The position on the centre line of the bottom face of the foot of the column `0`. -/
  shift : ℝ
  /-- The size of the two ends of the band where the chart is prescribed. -/
  margin : ℝ
  chart_contDiff : ContDiff ℝ ∞ chart
  margin_pos : 0 < margin
  margin_lt : margin < depth
  halfWidth_pos : 0 < halfWidth
  column_pos : 0 < column - halfWidth
  lt_column : ∀ x ∈ D.legPos c false, x < column - halfWidth
  column_lt : column + halfWidth < 1
  chart_eq : ∀ q : ℝ × ℝ, -margin < q.2 → chart q = D.plaque c q
  chart_foot : ∀ q : ℝ × ℝ, q.2 < margin - depth → chart q = (1 / 2, shift + q.1, q.2 + depth)
  foot_pos : 0 < shift + column - halfWidth
  foot_lt : shift + column + halfWidth < 1
  chart_immersion : ∀ q ∈ unitSquare ∪
    Icc (column - halfWidth) (column + halfWidth) ×ˢ Icc (-depth) 0,
      Function.Injective (fderiv ℝ chart q)
  chart_mem_openCube : ∀ q ∈ Icc (column - halfWidth) (column + halfWidth) ×ˢ Icc (-depth) 0,
    -depth < q.2 → chart q ∈ openCube

namespace Tail

variable {D : Diagram A B} {c : Fin D.graph.coupons}

/-- The rectangle of the chart whose image is the band. -/
def band (T : D.Tail c) : Set (ℝ × ℝ) :=
  Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ Icc (-T.depth) 0

/-- The part of the chart that is used: the unit square and the rectangle of the band. -/
def region (T : D.Tail c) : Set (ℝ × ℝ) :=
  unitSquare ∪ T.band

/-- The tail descends: along the band the height in the cube decreases with the second
coordinate of the chart. -/
def IsMonotone (T : D.Tail c) : Prop :=
  ∀ q ∈ T.band, 0 < (fderiv ℝ T.chart q (0, 1)).2.2

/-- The number of ribbons attached to the bottom base of the coupon. -/
def numBottom (_ : D.Tail c) : ℕ :=
  (D.graph.legs c false).length

/-- The number of ribbons attached to the coupon. -/
def numLegs (_ : D.Tail c) : ℕ :=
  (D.graph.legs c false).length + (D.graph.legs c true).length

/-- The column of the band down which the continuation number `k` runs, counted from the left:
the columns divide the width of the band evenly. -/
def cableColumn (T : D.Tail c) (k : ℕ) : ℝ :=
  T.column + T.halfWidth * ((2 * k + 1 - T.numLegs) / T.numLegs)

/-- The size of the turns of the continuations of the ribbons attached to the bottom base. -/
def turnSize (T : D.Tail c) : ℝ :=
  1 / (6 * (T.numBottom + 1))

end Tail

/-- A system of tails of a ribbon diagram: a tail for every coupon. -/
abbrev TailSystem (D : Diagram A B) : Type :=
  ∀ c : Fin D.graph.coupons, D.Tail c

namespace TailSystem

variable {D : Diagram A B} (τ : D.TailSystem)

/-- The number of the column of the band down which the continuation of a leg runs: the legs of
the bottom base in the reversed order, then the legs of the top base. -/
def legIndex (_ : D.TailSystem) (ℓ : D.graph.Leg) : ℕ :=
  if ℓ.top then (D.graph.legs ℓ.coupon false).length + ℓ.idx
  else (D.graph.legs ℓ.coupon false).length - 1 - ℓ.idx

/-- The column of the band down which the continuation of a leg runs. -/
def legColumn (ℓ : D.graph.Leg) : ℝ :=
  (τ ℓ.coupon).cableColumn (τ.legIndex ℓ)

/-- The height of the turn of the continuation of a leg of the bottom base: the outer turns are
higher. -/
def turnHeight (ℓ : D.graph.Leg) : ℝ :=
  2 * (τ ℓ.coupon).turnSize * ((D.graph.legs ℓ.coupon false).length - ℓ.idx)

/-- The continuation of a leg in the chart of its coupon, run at unit speed from the point where
the leg is attached: a shift down to its column for a leg of the top base, and a turn onto its
column for a leg of the bottom base. -/
def legCurve (ℓ : D.graph.Leg) (s : ℝ) : ℝ × ℝ :=
  if ℓ.top then shiftCurve (D.legX ℓ) (τ.legColumn ℓ) s
  else turnCurve (τ ℓ.coupon).turnSize (D.legX ℓ) (τ.legColumn ℓ) (τ.turnHeight ℓ) s

/-- The time at which the continuation of a leg in the chart reaches the lower edge of the
band. -/
def legTime (ℓ : D.graph.Leg) : ℝ :=
  if ℓ.top then 1 + (τ ℓ.coupon).depth else 2 * τ.turnHeight ℓ + (τ ℓ.coupon).depth

/-- The normal vector of the coupon at the point where a leg is attached. -/
def legNormal (ℓ : D.graph.Leg) : ℝ × ℝ × ℝ :=
  chartNormal (τ ℓ.coupon).chart (D.legBase ℓ)

/-- The speed at which the ribbon of a leg crosses the base of the coupon, measured in the
chart. The continuation of the leg is run at this speed. -/
def legSpeed (ℓ : D.graph.Leg) : ℝ :=
  -outward ℓ.top *
    det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
      (outward (D.graph.legEnd ℓ).2 •
        deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2))
      (τ.legNormal ℓ) /
    det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
      (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.legNormal ℓ)

/-- The continuation of a leg in space, as a function of the time after the ribbon has reached
the coupon. -/
def cont (ℓ : D.graph.Leg) (t : ℝ) : ℝ × ℝ × ℝ :=
  (τ ℓ.coupon).chart (τ.legCurve ℓ (τ.legSpeed ℓ * t))

/-- The framing along the continuation of a leg: the normal vector of the chart. -/
def contFrame (ℓ : D.graph.Leg) (t : ℝ) : ℝ × ℝ × ℝ :=
  chartNormal (τ ℓ.coupon).chart (τ.legCurve ℓ (τ.legSpeed ℓ * t))

/-- The time that the continuation of a leg takes to reach the bottom face. -/
def lead (ℓ : D.graph.Leg) : ℝ :=
  τ.legTime ℓ / τ.legSpeed ℓ

/-- The points of the chart of a coupon that lie on the continuations of its legs. -/
def core (c : Fin D.graph.coupons) : Set (ℝ × ℝ) :=
  ⋃ ℓ : D.graph.Leg, ⋃ (_ : ℓ.coupon = c), τ.legCurve ℓ '' Icc 0 (τ.legTime ℓ)

/-- A system of tails is clear: no band meets a ribbon of the diagram, no band meets the
continuation of a leg of another coupon, and the chart of every coupon is injective on the union
of its band and of the plane curves of the continuations of its legs. A band may cross the
squares of the coupons away from these continuations. -/
structure IsClear : Prop where
  strand_notMem : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∉ (τ c).chart '' (τ c).band
  disjoint : ∀ c c', c ≠ c' →
    Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' τ.core c')
  injOn : ∀ c, InjOn (τ c).chart (τ.core c ∪ (τ c).band)

/-- A system of tails is separated: the continuations of the legs are embedded and pairwise
disjoint, and they meet the ribbons of the diagram only inside the squares of the coupons. This
is what the cut of the diagram along the tails uses; a clear system of tails is separated. -/
structure IsSeparated : Prop where
  injOn : ∀ c, InjOn (τ c).chart (τ.core c)
  disjoint : ∀ c c', c ≠ c' →
    Disjoint ((τ c).chart '' τ.core c) ((τ c').chart '' τ.core c')
  strand : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ τ.core c,
    D.strand r s = (τ c).chart q → q ∈ unitSquare

/-! ### The cut ribbons -/

/-- The time by which a ribbon is prolonged beyond its base `b`: the time that the continuation
takes to reach the bottom face, if the base is attached to a coupon. -/
def endLead (b : Fin D.graph.ribbons × Bool) : ℝ :=
  match D.graph.legOf b with
  | some ℓ => τ.lead ℓ
  | none => 0

/-- The continuation of a ribbon beyond its base `b`, if the base is attached to a coupon. -/
def endCont (b : Fin D.graph.ribbons × Bool) : ℝ → ℝ × ℝ × ℝ :=
  match D.graph.legOf b with
  | some ℓ => τ.cont ℓ
  | none => fun _ => 0

/-- The framing of the continuation of a ribbon beyond its base `b`. -/
def endFrame (b : Fin D.graph.ribbons × Bool) : ℝ → ℝ × ℝ × ℝ :=
  match D.graph.legOf b with
  | some ℓ => τ.contFrame ℓ
  | none => fun _ => 0

/-- The number `1` if the base `b` is attached to a coupon, and `0` otherwise. -/
def endOn (_ : D.TailSystem) (b : Fin D.graph.ribbons × Bool) : ℝ :=
  match D.graph.legOf b with
  | some _ => 1
  | none => 0

/-- The ribbon `r` of the cut diagram, in the parameter of the ribbon of the diagram: on
`[0, 1]` it is the ribbon itself, and beyond an end attached to a coupon it passes, between the
times `δ` and `2 * δ` after the end, to the continuation of the leg. -/
def cutPath (δ : ℝ) (r : Fin D.graph.ribbons) (u : ℝ) : ℝ × ℝ × ℝ :=
  D.strand r u +
    (τ.endOn (r, true) * smoothStep δ (2 * δ) (u - 1)) •
      (τ.endCont (r, true) (u - 1) - D.strand r u) +
    (τ.endOn (r, false) * smoothStep δ (2 * δ) (-u)) •
      (τ.endCont (r, false) (-u) - D.strand r u)

/-- The framing of the ribbon `r` of the cut diagram, in the parameter of the ribbon of the
diagram. -/
def cutFramePath (δ : ℝ) (r : Fin D.graph.ribbons) (u : ℝ) : ℝ × ℝ × ℝ :=
  D.framing r u +
    (τ.endOn (r, true) * smoothStep δ (2 * δ) (u - 1)) •
      (τ.endFrame (r, true) (u - 1) - D.framing r u) +
    (τ.endOn (r, false) * smoothStep δ (2 * δ) (-u)) •
      (τ.endFrame (r, false) (-u) - D.framing r u)

/-- The parameter of the ribbon of the diagram that corresponds to the parameter `s` of the
ribbon of the cut diagram. -/
def cutParam (r : Fin D.graph.ribbons) (s : ℝ) : ℝ :=
  -τ.endLead (r, false) + s * (1 + τ.endLead (r, false) + τ.endLead (r, true))

/-- The ribbon `r` of the diagram cut along the tails, with the splicing width `δ`. -/
def cutStrand (δ : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  τ.cutPath δ r (τ.cutParam r s)

/-- The framing of the ribbon `r` of the diagram cut along the tails. -/
def cutFraming (δ : ℝ) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  τ.cutFramePath δ r (τ.cutParam r s)

/-- The foot of a leg: the point of the centre line of the square under which the continuation
of the leg ends, framed by the first coordinate direction, with the colour of the ribbon of the
leg and the direction in which that ribbon passes the bottom face. -/
def foot (ℓ : D.graph.Leg) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, (τ ℓ.coupon).shift + τ.legColumn ℓ), (1, 0), D.colouring.ribbon (D.graph.legEnd ℓ).1,
    D.graph.upward (D.graph.legEnd ℓ) false)

/-- The feet of a system of tails. -/
def feet : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :=
  range τ.foot

end TailSystem

end Diagram

end RibbonGraphB

end
