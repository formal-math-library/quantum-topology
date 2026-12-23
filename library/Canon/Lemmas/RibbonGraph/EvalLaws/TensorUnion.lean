/-
Ribbon diagrams with further ribbons that are attached to no coupon: legs, tails and cut ribbons.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelLegs
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.Tail.Narrow

/-!
# Extensions of a ribbon diagram by ribbons attached to no coupon

A ribbon diagram `P` extends a ribbon diagram `D` when it consists of the ribbons and coupons
of `D`, as the same maps, and of further ribbons that are attached to no coupon. The two
diagrams may lie between different boundaries. The union of a diagram with a diagram without
coupons that is disjoint from it is such an extension.

An extension carries the legs of `D` to the legs of `P`, with the same positions, and a system of
tails of `D` to a system of tails of `P` with the same charts. Everything that is built from the
tails is the same: the continuations of the legs, the feet, and the cut ribbons of the ribbons of
`D`. The further ribbons are their own cut ribbons.

## Main definitions and results

* `RibbonGraphB.Diagram.Extension`: extensions of a diagram.
* `RibbonGraphB.Diagram.Extension.legPos_extend`: the positions of the legs are the same.
* `RibbonGraphB.Diagram.Extension.tails`: the tails, as tails of the extension.
* `RibbonGraphB.Diagram.Extension.cutStrand_tails`, `cutFraming_tails`: the cut ribbons of the
  ribbons of the diagram; `cutStrand_tails_of_forall_ne`, `cutFraming_tails_of_forall_ne`: those
  of the further ribbons.
* `RibbonGraphB.Diagram.Extension.feet_tails`, `isClear_tails`, `isFanClear_tails`: the same
  feet; clear systems stay clear when the further ribbons miss the bands.
* `RibbonGraphB.Diagram.extensionUnion`: the union with a diagram without coupons.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B X Y : Boundary C}

/-- An extension of the diagram `D` to the diagram `P`: the ribbons and the coupons of `D` are
ribbons and coupons of `P`, given by the same maps and with the same colours, directions and
attachments, every coupon of `P` is a coupon of `D`, and no base of a ribbon of `P` that is not
a ribbon of `D` is attached to a coupon. -/
structure Extension (D : Diagram A B) (P : Diagram X Y) where
  /-- The number in `P` of a ribbon of `D`. -/
  ribbon : Fin D.graph.ribbons → Fin P.graph.ribbons
  /-- The number in `P` of a coupon of `D`. -/
  coupon : Fin D.graph.coupons ≃ Fin P.graph.coupons
  ribbon_injective : Function.Injective ribbon
  annular : ∀ r, P.graph.annular (ribbon r) = D.graph.annular r
  dir : ∀ r, P.graph.dir (ribbon r) = D.graph.dir r
  legs : ∀ c top, P.graph.legs (coupon c) top =
    (D.graph.legs c top).map fun b => (ribbon b.1, b.2)
  colour_ribbon : ∀ r, P.colouring.ribbon (ribbon r) = D.colouring.ribbon r
  colour_coupon : ∀ c, Arrow.mk (P.colouring.coupon (coupon c)) = Arrow.mk (D.colouring.coupon c)
  strand : ∀ r, P.strand (ribbon r) = D.strand r
  framing : ∀ r, P.framing (ribbon r) = D.framing r
  plaque : ∀ c, P.plaque (coupon c) = D.plaque c

namespace Extension

variable {D : Diagram A B} {P : Diagram X Y} (E : D.Extension P)

/-! ### Bases and legs -/

/-- The base in `P` of a base of a ribbon of `D`. -/
def baseMap (b : Fin D.graph.ribbons × Bool) : Fin P.graph.ribbons × Bool :=
  (E.ribbon b.1, b.2)

/-- The map of the bases of the ribbons given by an extension is injective. -/
theorem baseMap_injective : Function.Injective E.baseMap := by
  rintro ⟨r, e⟩ ⟨r', e'⟩ h
  simp only [baseMap, Prod.mk.injEq] at h
  rw [E.ribbon_injective h.1, h.2]

/-- The bases attached to a base of a coupon, in the extension. -/
theorem mem_legs_baseMap {b : Fin D.graph.ribbons × Bool} {c : Fin D.graph.coupons}
    {top : Bool} : E.baseMap b ∈ P.graph.legs (E.coupon c) top ↔ b ∈ D.graph.legs c top := by
  rw [E.legs c top]
  exact List.mem_map_of_injective E.baseMap_injective

/-- The bases attached to a base of a coupon of the extension. -/
theorem legs_symm (c : Fin P.graph.coupons) (top : Bool) :
    P.graph.legs c top = (D.graph.legs (E.coupon.symm c) top).map E.baseMap := by
  have h := E.legs (E.coupon.symm c) top
  rwa [Equiv.apply_symm_apply] at h

/-- The square of a coupon of the extension is the square of the coupon of the diagram. -/
theorem plaque_symm (c : Fin P.graph.coupons) : P.plaque c = D.plaque (E.coupon.symm c) := by
  rw [← E.plaque, Equiv.apply_symm_apply]

/-- No base of a further ribbon is attached to a coupon. -/
theorem legOf_of_forall_ne {b : Fin P.graph.ribbons × Bool} (hb : ∀ r, E.ribbon r ≠ b.1) :
    P.graph.legOf b = none := by
  rw [legOf_eq_none_iff]
  intro c top h
  rw [E.legs_symm] at h
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
  exact hb a.1 rfl

/-- A coupon of the diagram and its image in the extension have the same number of legs at each
base. -/
theorem length_legs (c : Fin D.graph.coupons) (top : Bool) :
    (P.graph.legs (E.coupon c) top).length = (D.graph.legs c top).length := by
  rw [E.legs, List.length_map]

/-- A coupon of the extension and the corresponding coupon of the diagram have the same number of
legs at each base. -/
theorem length_legs_symm (c : Fin P.graph.coupons) (top : Bool) :
    (P.graph.legs c top).length = (D.graph.legs (E.coupon.symm c) top).length := by
  rw [E.legs_symm, List.length_map]

/-- The leg of the extension that is a leg of the diagram. -/
def legMap (ℓ : D.graph.Leg) : P.graph.Leg :=
  ⟨E.coupon ℓ.coupon, ℓ.top, Fin.cast (E.length_legs _ _).symm ℓ.idx⟩

/-- The leg of the diagram that is a leg of the extension. -/
def legInv (ℓ : P.graph.Leg) : D.graph.Leg :=
  ⟨E.coupon.symm ℓ.coupon, ℓ.top, Fin.cast (E.length_legs_symm _ _) ℓ.idx⟩

/-- The legs of the diagram and the legs of the extension correspond. -/
def legEquiv : D.graph.Leg ≃ P.graph.Leg where
  toFun := E.legMap
  invFun := E.legInv
  left_inv _ := Leg.ext' (E.coupon.symm_apply_apply _) rfl rfl
  right_inv _ := Leg.ext' (E.coupon.apply_symm_apply _) rfl rfl

/-- The leg `E.legInv ℓ` is attached to the coupon of the diagram that corresponds to the coupon of
`ℓ`. -/
@[simp]
theorem legInv_coupon (ℓ : P.graph.Leg) : (E.legInv ℓ).coupon = E.coupon.symm ℓ.coupon :=
  rfl

/-- The leg `E.legInv ℓ` is attached to the same base, top or bottom, as `ℓ`. -/
@[simp]
theorem legInv_top (ℓ : P.graph.Leg) : (E.legInv ℓ).top = ℓ.top :=
  rfl

/-- The leg `E.legInv ℓ` has the same index as `ℓ`. -/
@[simp]
theorem legInv_idx (ℓ : P.graph.Leg) : ((E.legInv ℓ).idx : ℕ) = ℓ.idx :=
  rfl

/-- Applying `E.legInv` and then `E.legMap` gives back the leg. -/
@[simp]
theorem legMap_legInv (ℓ : P.graph.Leg) : E.legMap (E.legInv ℓ) = ℓ :=
  E.legEquiv.apply_symm_apply ℓ

/-- Applying `E.legMap` and then `E.legInv` gives back the leg. -/
@[simp]
theorem legInv_legMap (ℓ : D.graph.Leg) : E.legInv (E.legMap ℓ) = ℓ :=
  E.legEquiv.symm_apply_apply ℓ

/-- The base attached at a leg of the extension. -/
theorem legEnd_legInv (ℓ : P.graph.Leg) :
    E.baseMap (D.graph.legEnd (E.legInv ℓ)) = P.graph.legEnd ℓ := by
  unfold legEnd
  rw [List.get_of_eq (E.legs_symm ℓ.coupon ℓ.top)]
  simp [legInv]

/-- The base attached at a leg of the diagram, in the extension. -/
theorem legEnd_legMap (ℓ : D.graph.Leg) :
    P.graph.legEnd (E.legMap ℓ) = E.baseMap (D.graph.legEnd ℓ) := by
  rw [← E.legEnd_legInv, E.legInv_legMap]

/-- The leg at which a base of a ribbon of the diagram is attached, in the extension. -/
theorem legOf_baseMap (b : Fin D.graph.ribbons × Bool) :
    P.graph.legOf (E.baseMap b) = (D.graph.legOf b).map E.legMap := by
  cases h : D.graph.legOf b with
  | none =>
    rw [Option.map_none, legOf_eq_none_iff]
    intro c top hb
    rw [legOf_eq_none_iff] at h
    refine h (E.coupon.symm c) top ?_
    have hb' : E.baseMap b ∈ P.graph.legs (E.coupon (E.coupon.symm c)) top := by
      rwa [Equiv.apply_symm_apply]
    exact E.mem_legs_baseMap.1 hb'
  | some ℓ =>
    rw [Option.map_some, legOf_eq_some_iff, E.legEnd_legMap, (legOf_eq_some_iff D.graph).1 h]

/-- A ribbon of the diagram is directed upwards at a base exactly if it is so in the
extension. -/
theorem upward_baseMap (b : Fin D.graph.ribbons × Bool) (below : Bool) :
    P.graph.upward (E.baseMap b) below = D.graph.upward b below := by
  unfold upward
  rw [show (E.baseMap b).1 = E.ribbon b.1 from rfl, E.dir]
  rfl

/-! ### The positions of the legs -/

/-- **The legs of the extension sit at the same positions.** -/
theorem legPos_extend (c : Fin P.graph.coupons) (top : Bool) :
    P.legPos c top = D.legPos (E.coupon.symm c) top := by
  have h1 := P.forall₂_isBaseAt c top (fun x hx => P.legPos_mem_Ioo c top hx)
    (P.forall₂_legPos c top)
  have h2 := D.forall₂_isBaseAt (E.coupon.symm c) top
    (fun x hx => D.legPos_mem_Ioo _ top hx) (D.forall₂_legPos _ top)
  have h3 : List.Forall₂ (P.IsBaseAt c top) (P.graph.legs c top)
      (D.legPos (E.coupon.symm c) top) := by
    rw [E.legs_symm, List.forall₂_map_left_iff]
    refine h2.imp fun b x hb => ?_
    obtain ⟨ha, hx, hs⟩ := hb
    refine ⟨?_, hx, ?_⟩
    · show P.graph.annular (E.ribbon b.1) = false
      rw [E.annular]
      exact ha
    · show P.strand (E.ribbon b.1) (level b.2) = P.plaque c (x, level top)
      rw [E.strand, E.plaque_symm]
      exact hs
  exact List.right_unique_forall₂' (P.rightUnique_isBaseAt c top) h1 h3

/-- The position of a leg of the extension. -/
theorem legX_extend (ℓ : P.graph.Leg) : P.legX ℓ = D.legX (E.legInv ℓ) := by
  unfold legX
  rw [E.legPos_extend]
  rfl

/-- The point of the unit square at which a leg of the extension is attached. -/
theorem legBase_extend (ℓ : P.graph.Leg) : P.legBase ℓ = D.legBase (E.legInv ℓ) := by
  unfold legBase
  rw [E.legX_extend]
  rfl

/-- The column from which the band of a coupon hangs is the same for the extension. -/
theorem tailColumn_extend (c : Fin P.graph.coupons) :
    P.tailColumn c = D.tailColumn (E.coupon.symm c) := by
  unfold tailColumn
  rw [E.legPos_extend]

/-- The size of the turns in the chart of a coupon is the same for the extension. -/
theorem turnSizeOf_extend (c : Fin P.graph.coupons) :
    P.turnSizeOf c = D.turnSizeOf (E.coupon.symm c) := by
  unfold turnSizeOf
  rw [E.length_legs_symm]

/-- The height of the turn of a leg is the same for the extension. -/
theorem turnHeightOf_extend (ℓ : P.graph.Leg) :
    P.turnHeightOf ℓ = D.turnHeightOf (E.legInv ℓ) := by
  show 2 * P.turnSizeOf ℓ.coupon * (((P.graph.legs ℓ.coupon false).length : ℝ) - (ℓ.idx : ℕ)) = _
  rw [E.length_legs_symm, E.turnSizeOf_extend]
  rfl

/-- The continuation of a leg towards a column is the same for the extension. -/
theorem legCurveAt_extend (ℓ : P.graph.Leg) (p : ℝ) :
    P.legCurveAt ℓ p = D.legCurveAt (E.legInv ℓ) p := by
  funext s
  simp only [legCurveAt, E.legX_extend, E.turnSizeOf_extend, E.turnHeightOf_extend, legInv_top,
    legInv_coupon]
  rfl

/-! ### Tails -/

/-- A tail of a coupon of the diagram is a tail of the coupon of the extension. -/
def tail {c : Fin P.graph.coupons} (T : D.Tail (E.coupon.symm c)) : P.Tail c where
  chart := T.chart
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := T.chart_contDiff
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := by
    rw [E.legPos_extend]
    exact T.lt_column
  column_lt := T.column_lt
  chart_eq q hq := by
    rw [E.plaque_symm]
    exact T.chart_eq q hq
  chart_foot := T.chart_foot
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := T.chart_immersion
  chart_mem_openCube := T.chart_mem_openCube

/-- The tails of the diagram, as tails of the extension. -/
def tails (τ : D.TailSystem) : P.TailSystem :=
  fun c => E.tail (τ (E.coupon.symm c))

variable (τ : D.TailSystem)

/-- The tail of `E.tails τ` at a coupon of the extension has the same `chart` as the tail of `τ` at
the corresponding coupon of the diagram. -/
@[simp]
theorem tails_chart (c : Fin P.graph.coupons) : (E.tails τ c).chart = (τ (E.coupon.symm c)).chart :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `column` as the tail of `τ` at
the corresponding coupon of the diagram. -/
@[simp]
theorem tails_column (c : Fin P.graph.coupons) :
    (E.tails τ c).column = (τ (E.coupon.symm c)).column :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `halfWidth` as the tail of `τ`
at the corresponding coupon of the diagram. -/
@[simp]
theorem tails_halfWidth (c : Fin P.graph.coupons) :
    (E.tails τ c).halfWidth = (τ (E.coupon.symm c)).halfWidth :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `depth` as the tail of `τ` at
the corresponding coupon of the diagram. -/
@[simp]
theorem tails_depth (c : Fin P.graph.coupons) : (E.tails τ c).depth = (τ (E.coupon.symm c)).depth :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `shift` as the tail of `τ` at
the corresponding coupon of the diagram. -/
@[simp]
theorem tails_shift (c : Fin P.graph.coupons) : (E.tails τ c).shift = (τ (E.coupon.symm c)).shift :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `margin` as the tail of `τ` at
the corresponding coupon of the diagram. -/
@[simp]
theorem tails_margin (c : Fin P.graph.coupons) :
    (E.tails τ c).margin = (τ (E.coupon.symm c)).margin :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `band` as the tail of `τ` at
the corresponding coupon of the diagram. -/
@[simp]
theorem tails_band (c : Fin P.graph.coupons) : (E.tails τ c).band = (τ (E.coupon.symm c)).band :=
  rfl

/-- The tail of `E.tails τ` at a coupon of the extension has the same `numBottom` as the tail of `τ`
at the corresponding coupon of the diagram. -/
@[simp]
theorem tails_numBottom (c : Fin P.graph.coupons) :
    (E.tails τ c).numBottom = (τ (E.coupon.symm c)).numBottom :=
  E.length_legs_symm c false

/-- The tail of `E.tails τ` at a coupon of the extension has the same `numLegs` as the tail of `τ`
at the corresponding coupon of the diagram. -/
@[simp]
theorem tails_numLegs (c : Fin P.graph.coupons) :
    (E.tails τ c).numLegs = (τ (E.coupon.symm c)).numLegs :=
  congrArg₂ (· + ·) (E.length_legs_symm c false) (E.length_legs_symm c true)

/-- The tail of `E.tails τ` at a coupon of the extension has the same `cableColumn` as the tail of
`τ` at the corresponding coupon of the diagram. -/
@[simp]
theorem tails_cableColumn (c : Fin P.graph.coupons) (k : ℕ) :
    (E.tails τ c).cableColumn k = (τ (E.coupon.symm c)).cableColumn k := by
  simp only [Tail.cableColumn, tails_numLegs, tails_column, tails_halfWidth]

/-- The tail of `E.tails τ` at a coupon of the extension has the same `turnSize` as the tail of `τ`
at the corresponding coupon of the diagram. -/
@[simp]
theorem tails_turnSize (c : Fin P.graph.coupons) :
    (E.tails τ c).turnSize = (τ (E.coupon.symm c)).turnSize := by
  simp only [Tail.turnSize, tails_numBottom]

/-- The tails of the extension descend when the tails of the diagram do. -/
theorem isMonotone_tails (h : ∀ c, (τ c).IsMonotone) (c : Fin P.graph.coupons) :
    (E.tails τ c).IsMonotone :=
  h (E.coupon.symm c)

/-! ### The continuations of the legs -/

/-- The `legIndex` of a leg of the extension for the tails `E.tails τ` is the `legIndex` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem legIndex_tails (ℓ : P.graph.Leg) : (E.tails τ).legIndex ℓ = τ.legIndex (E.legInv ℓ) := by
  show (if ℓ.top then (P.graph.legs ℓ.coupon false).length + (ℓ.idx : ℕ)
    else (P.graph.legs ℓ.coupon false).length - 1 - (ℓ.idx : ℕ)) = _
  rw [E.length_legs_symm]
  rfl

/-- The `legColumn` of a leg of the extension for the tails `E.tails τ` is the `legColumn` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem legColumn_tails (ℓ : P.graph.Leg) : (E.tails τ).legColumn ℓ = τ.legColumn (E.legInv ℓ) := by
  simp only [TailSystem.legColumn, tails_cableColumn, legIndex_tails, legInv_coupon]

/-- The `turnHeight` of a leg of the extension for the tails `E.tails τ` is the `turnHeight` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem turnHeight_tails (ℓ : P.graph.Leg) :
    (E.tails τ).turnHeight ℓ = τ.turnHeight (E.legInv ℓ) := by
  show 2 * (E.tails τ ℓ.coupon).turnSize *
    (((P.graph.legs ℓ.coupon false).length : ℝ) - (ℓ.idx : ℕ)) = _
  rw [E.length_legs_symm, tails_turnSize]
  rfl

/-- The `legCurve` of a leg of the extension for the tails `E.tails τ` is the `legCurve` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem legCurve_tails (ℓ : P.graph.Leg) : (E.tails τ).legCurve ℓ = τ.legCurve (E.legInv ℓ) := by
  funext s
  simp only [TailSystem.legCurve, legColumn_tails, turnHeight_tails, tails_turnSize,
    E.legX_extend, legInv_top, legInv_coupon]
  rfl

/-- The `legTime` of a leg of the extension for the tails `E.tails τ` is the `legTime` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem legTime_tails (ℓ : P.graph.Leg) : (E.tails τ).legTime ℓ = τ.legTime (E.legInv ℓ) := by
  simp only [TailSystem.legTime, turnHeight_tails, tails_depth, legInv_top, legInv_coupon]
  rfl

/-- The `legNormal` of a leg of the extension for the tails `E.tails τ` is the `legNormal` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem legNormal_tails (ℓ : P.graph.Leg) : (E.tails τ).legNormal ℓ = τ.legNormal (E.legInv ℓ) := by
  simp only [TailSystem.legNormal, tails_chart, E.legBase_extend, legInv_coupon]

/-- The `legSpeed` of a leg of the extension for the tails `E.tails τ` is the `legSpeed` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem legSpeed_tails (ℓ : P.graph.Leg) : (E.tails τ).legSpeed ℓ = τ.legSpeed (E.legInv ℓ) := by
  have h : P.strand (P.graph.legEnd ℓ).1 = D.strand (D.graph.legEnd (E.legInv ℓ)).1 := by
    rw [← E.legEnd_legInv]
    exact E.strand _
  have h' : (P.graph.legEnd ℓ).2 = (D.graph.legEnd (E.legInv ℓ)).2 := by
    rw [← E.legEnd_legInv]
    rfl
  simp only [TailSystem.legSpeed, legNormal_tails, tails_chart, E.legBase_extend, legInv_top,
    legInv_coupon, h, h']

/-- The `cont` of a leg of the extension for the tails `E.tails τ` is the `cont` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem cont_tails (ℓ : P.graph.Leg) : (E.tails τ).cont ℓ = τ.cont (E.legInv ℓ) := by
  funext t
  simp only [TailSystem.cont, tails_chart, legCurve_tails, legSpeed_tails, legInv_coupon]

/-- The `contFrame` of a leg of the extension for the tails `E.tails τ` is the `contFrame` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem contFrame_tails (ℓ : P.graph.Leg) :
    (E.tails τ).contFrame ℓ = τ.contFrame (E.legInv ℓ) := by
  funext t
  simp only [TailSystem.contFrame, tails_chart, legCurve_tails, legSpeed_tails, legInv_coupon]

/-- The `lead` of a leg of the extension for the tails `E.tails τ` is the `lead` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem lead_tails (ℓ : P.graph.Leg) : (E.tails τ).lead ℓ = τ.lead (E.legInv ℓ) := by
  simp only [TailSystem.lead, legTime_tails, legSpeed_tails]

/-- The plane curves of the continuations of the legs of a coupon of the extension. -/
theorem core_tails (c : Fin P.graph.coupons) : (E.tails τ).core c = τ.core (E.coupon.symm c) := by
  ext q
  simp only [TailSystem.core, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ℓ, rfl, hq⟩
    rw [legCurve_tails, legTime_tails] at hq
    exact ⟨E.legInv ℓ, rfl, hq⟩
  · rintro ⟨ℓ, hc, hq⟩
    refine ⟨E.legMap ℓ, ?_, ?_⟩
    · show E.coupon ℓ.coupon = c
      rw [hc, Equiv.apply_symm_apply]
    · rw [legCurve_tails, legTime_tails, legInv_legMap]
      exact hq

/-- The `fanColumn` of a leg of the extension for the tails `E.tails τ` is the `fanColumn` of the
corresponding leg of the diagram for `τ`. -/
@[simp]
theorem fanColumn_tails (ℓ : P.graph.Leg) (θ : ℝ) :
    (E.tails τ).fanColumn ℓ θ = τ.fanColumn (E.legInv ℓ) θ := by
  simp only [TailSystem.fanColumn, tails_column, legColumn_tails, legInv_coupon]

/-- The fan of a coupon of the extension. -/
theorem fan_tails (c : Fin P.graph.coupons) : (E.tails τ).fan c = τ.fan (E.coupon.symm c) := by
  ext q
  simp only [TailSystem.fan, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ℓ, rfl, hq⟩
    rw [legTime_tails] at hq
    simp only [fanColumn_tails, E.legCurveAt_extend] at hq
    exact ⟨E.legInv ℓ, rfl, hq⟩
  · rintro ⟨ℓ, hc, hq⟩
    refine ⟨E.legMap ℓ, ?_, ?_⟩
    · show E.coupon ℓ.coupon = c
      rw [hc, Equiv.apply_symm_apply]
    · rw [legTime_tails]
      simp only [fanColumn_tails, E.legCurveAt_extend, legInv_legMap]
      exact hq

/-- A clear system of tails is clear as a system of tails of the extension, if the further
ribbons do not meet the bands. -/
theorem isClear_tails (h : τ.IsClear)
    (hfree : ∀ c r, (∀ r₀, E.ribbon r₀ ≠ r) → ∀ s ∈ Icc (0 : ℝ) 1,
      P.strand r s ∉ (τ c).chart '' (τ c).band) : (E.tails τ).IsClear where
  strand_notMem c r s hs := by
    by_cases hr : ∃ r₀, E.ribbon r₀ = r
    · obtain ⟨r₀, rfl⟩ := hr
      rw [E.strand]
      exact h.strand_notMem _ _ _ hs
    · exact hfree _ r (fun r₀ h' => hr ⟨r₀, h'⟩) s hs
  disjoint c c' hc := by
    rw [core_tails]
    exact h.disjoint _ _ fun h' => hc (E.coupon.symm.injective h')
  injOn c := by
    rw [core_tails]
    exact h.injOn _

/-- A system of tails that is clear for all narrower bands is so as a system of tails of the
extension, if the further ribbons do not meet the bands. -/
theorem isFanClear_tails (h : τ.IsFanClear)
    (hfree : ∀ c r, (∀ r₀, E.ribbon r₀ ≠ r) → ∀ s ∈ Icc (0 : ℝ) 1,
      P.strand r s ∉ (τ c).chart '' (τ c).band) : (E.tails τ).IsFanClear where
  strand_notMem c r s hs := by
    by_cases hr : ∃ r₀, E.ribbon r₀ = r
    · obtain ⟨r₀, rfl⟩ := hr
      rw [E.strand]
      exact h.strand_notMem _ _ _ hs
    · exact hfree _ r (fun r₀ h' => hr ⟨r₀, h'⟩) s hs
  disjoint c c' hc := by
    rw [fan_tails]
    exact h.disjoint _ _ fun h' => hc (E.coupon.symm.injective h')
  injOn c := by
    rw [fan_tails]
    exact h.injOn _

/-! ### The cut ribbons -/

/-- At the image of a base of a ribbon of the diagram, `endLead` for the tails `E.tails τ` is
`endLead` for `τ` at that base. -/
theorem endLead_tails (b : Fin D.graph.ribbons × Bool) :
    (E.tails τ).endLead (E.baseMap b) = τ.endLead b := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : P.graph.legOf (E.baseMap b) = none := by rw [E.legOf_baseMap, h, Option.map_none]
    rw [TailSystem.endLead_of_none τ h]
    exact TailSystem.endLead_of_none (E.tails τ) h'
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff D.graph).1 h
    rw [← E.legEnd_legMap, TailSystem.endLead_legEnd τ, TailSystem.endLead_legEnd (E.tails τ),
      lead_tails, legInv_legMap]

/-- At the image of a base of a ribbon of the diagram, `endOn` for the tails `E.tails τ` is `endOn`
for `τ` at that base. -/
theorem endOn_tails (b : Fin D.graph.ribbons × Bool) :
    (E.tails τ).endOn (E.baseMap b) = τ.endOn b := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : P.graph.legOf (E.baseMap b) = none := by rw [E.legOf_baseMap, h, Option.map_none]
    rw [TailSystem.endOn_of_none τ h]
    exact TailSystem.endOn_of_none (E.tails τ) h'
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff D.graph).1 h
    rw [← E.legEnd_legMap, TailSystem.endOn_legEnd τ, TailSystem.endOn_legEnd (E.tails τ)]

/-- At the image of a base of a ribbon of the diagram, `endCont` for the tails `E.tails τ` is
`endCont` for `τ` at that base. -/
theorem endCont_tails (b : Fin D.graph.ribbons × Bool) :
    (E.tails τ).endCont (E.baseMap b) = τ.endCont b := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : P.graph.legOf (E.baseMap b) = none := by rw [E.legOf_baseMap, h, Option.map_none]
    rw [TailSystem.endCont_of_none τ h]
    exact TailSystem.endCont_of_none (E.tails τ) h'
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff D.graph).1 h
    rw [← E.legEnd_legMap, TailSystem.endCont_legEnd τ, TailSystem.endCont_legEnd (E.tails τ),
      cont_tails, legInv_legMap]

/-- At the image of a base of a ribbon of the diagram, `endFrame` for the tails `E.tails τ` is
`endFrame` for `τ` at that base. -/
theorem endFrame_tails (b : Fin D.graph.ribbons × Bool) :
    (E.tails τ).endFrame (E.baseMap b) = τ.endFrame b := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : P.graph.legOf (E.baseMap b) = none := by rw [E.legOf_baseMap, h, Option.map_none]
    rw [TailSystem.endFrame_of_none τ h]
    exact TailSystem.endFrame_of_none (E.tails τ) h'
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff D.graph).1 h
    rw [← E.legEnd_legMap, TailSystem.endFrame_legEnd τ, TailSystem.endFrame_legEnd (E.tails τ),
      contFrame_tails, legInv_legMap]

/-- The cut ribbons of the extension that come from ribbons of the diagram, in the parameter of
the ribbons. -/
theorem cutPath_tails (δ : ℝ) (r : Fin D.graph.ribbons) :
    (E.tails τ).cutPath δ (E.ribbon r) = τ.cutPath δ r := by
  funext u
  have h1 := E.endOn_tails τ (r, true)
  have h2 := E.endOn_tails τ (r, false)
  have h3 := E.endCont_tails τ (r, true)
  have h4 := E.endCont_tails τ (r, false)
  simp only [baseMap] at h1 h2 h3 h4
  simp only [TailSystem.cutPath, h1, h2, h3, h4, E.strand]

/-- The framings of the cut ribbons of the extension that come from ribbons of the diagram, in
the parameter of the ribbons. -/
theorem cutFramePath_tails (δ : ℝ) (r : Fin D.graph.ribbons) :
    (E.tails τ).cutFramePath δ (E.ribbon r) = τ.cutFramePath δ r := by
  funext u
  have h1 := E.endOn_tails τ (r, true)
  have h2 := E.endOn_tails τ (r, false)
  have h3 := E.endFrame_tails τ (r, true)
  have h4 := E.endFrame_tails τ (r, false)
  simp only [baseMap] at h1 h2 h3 h4
  simp only [TailSystem.cutFramePath, h1, h2, h3, h4, E.framing]

/-- At the image of a ribbon of the diagram, `cutParam` for the tails `E.tails τ` is `cutParam` for
`τ` at that ribbon. -/
theorem cutParam_tails (r : Fin D.graph.ribbons) :
    (E.tails τ).cutParam (E.ribbon r) = τ.cutParam r := by
  funext s
  have h1 := E.endLead_tails τ (r, true)
  have h2 := E.endLead_tails τ (r, false)
  simp only [baseMap] at h1 h2
  simp only [TailSystem.cutParam, h1, h2]

/-- **The cut ribbons of the extension that come from ribbons of the diagram** are the cut
ribbons of the diagram. -/
theorem cutStrand_tails (δ : ℝ) (r : Fin D.graph.ribbons) :
    (E.tails τ).cutStrand δ (E.ribbon r) = τ.cutStrand δ r := by
  funext s
  simp only [TailSystem.cutStrand, cutPath_tails, cutParam_tails]

/-- The framings of the cut ribbons of the extension that come from ribbons of the diagram. -/
theorem cutFraming_tails (δ : ℝ) (r : Fin D.graph.ribbons) :
    (E.tails τ).cutFraming δ (E.ribbon r) = τ.cutFraming δ r := by
  funext s
  simp only [TailSystem.cutFraming, cutFramePath_tails, cutParam_tails]

/-- **The further ribbons are their own cut ribbons.** -/
theorem cutStrand_tails_of_forall_ne (δ : ℝ) {r : Fin P.graph.ribbons}
    (hr : ∀ r₀, E.ribbon r₀ ≠ r) : (E.tails τ).cutStrand δ r = P.strand r := by
  funext s
  have h : ∀ e, P.graph.legOf (r, e) = none := fun e => E.legOf_of_forall_ne hr
  simp [TailSystem.cutStrand, TailSystem.cutPath, TailSystem.cutParam,
    TailSystem.endOn_of_none _ (h _), TailSystem.endLead_of_none _ (h _)]

/-- The further ribbons keep their framings in the cut. -/
theorem cutFraming_tails_of_forall_ne (δ : ℝ) {r : Fin P.graph.ribbons}
    (hr : ∀ r₀, E.ribbon r₀ ≠ r) : (E.tails τ).cutFraming δ r = P.framing r := by
  funext s
  have h : ∀ e, P.graph.legOf (r, e) = none := fun e => E.legOf_of_forall_ne hr
  simp [TailSystem.cutFraming, TailSystem.cutFramePath, TailSystem.cutParam,
    TailSystem.endOn_of_none _ (h _), TailSystem.endLead_of_none _ (h _)]

/-! ### The feet -/

/-- The foot of a leg of the extension. -/
theorem foot_tails (ℓ : P.graph.Leg) : (E.tails τ).foot ℓ = τ.foot (E.legInv ℓ) := by
  unfold TailSystem.foot
  rw [legColumn_tails, ← E.legEnd_legInv, E.upward_baseMap]
  show (_, _, P.colouring.ribbon (E.ribbon (D.graph.legEnd (E.legInv ℓ)).1), _) = _
  rw [E.colour_ribbon]
  rfl

/-- **The feet of the tails are the same** for the extension. -/
theorem feet_tails : (E.tails τ).feet = τ.feet := by
  unfold TailSystem.feet
  ext x
  constructor
  · rintro ⟨ℓ, rfl⟩
    exact ⟨E.legInv ℓ, (E.foot_tails τ ℓ).symm⟩
  · rintro ⟨ℓ, rfl⟩
    exact ⟨E.legMap ℓ, by rw [foot_tails, legInv_legMap]⟩

end Extension

/-! ### The union with a diagram without coupons -/

variable {A' B' : Boundary C}

/-- **The union of a diagram with a diagram without coupons** that is disjoint from it is an
extension of the diagram. -/
def extensionUnion (D : Diagram A B) (S : Diagram A' B') (hdisj : Disjoint D.support S.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) (h0 : S.graph.coupons = 0) :
    D.Extension (D.union S hdisj hX hY) where
  ribbon := Fin.castAdd S.graph.ribbons
  coupon :=
    { toFun := Fin.castAdd S.graph.coupons
      invFun := fun c => ⟨c.1, by
        have h : (c : ℕ) < D.graph.coupons + S.graph.coupons := c.2
        omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ribbon_injective := Fin.castAdd_injective _ _
  annular r := by simp [union]
  dir r := by simp [union]
  legs c top := sum_legs_castAdd _ _ c top
  colour_ribbon r := by simp [union, Colouring.sum]
  colour_coupon c := Colouring.sum_coupon_castAdd _ _ c
  strand r := by simp [union]
  framing r := by simp [union]
  plaque c := by
    show (D.union S hdisj hX hY).plaque (Fin.castAdd S.graph.coupons c) = D.plaque c
    simp [union]

/-- The extension of a diagram to its union with a disjoint diagram without coupons sends the ribbon
`r` to `Fin.castAdd S.graph.ribbons r`. -/
@[simp]
theorem extensionUnion_ribbon (D : Diagram A B) (S : Diagram A' B')
    (hdisj : Disjoint D.support S.support) (hX : X.pts = A.pts ∪ A'.pts)
    (hY : Y.pts = B.pts ∪ B'.pts) (h0 : S.graph.coupons = 0) (r : Fin D.graph.ribbons) :
    (D.extensionUnion S hdisj hX hY h0).ribbon r = Fin.castAdd S.graph.ribbons r :=
  rfl

/-- The ribbons of the second diagram are further ribbons of the union. -/
theorem extensionUnion_ribbon_ne (D : Diagram A B) (S : Diagram A' B')
    (hdisj : Disjoint D.support S.support) (hX : X.pts = A.pts ∪ A'.pts)
    (hY : Y.pts = B.pts ∪ B'.pts) (h0 : S.graph.coupons = 0) (r : Fin S.graph.ribbons)
    (r₀ : Fin D.graph.ribbons) :
    (D.extensionUnion S hdisj hX hY h0).ribbon r₀ ≠ Fin.natAdd D.graph.ribbons r := by
  intro h
  have := congrArg Fin.val h
  simp only [extensionUnion_ribbon, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

end Diagram

end RibbonGraphB

end
