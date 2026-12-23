/-
The legs and the tails of a relabelled ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.Lemmas.RibbonGraph.Tail.CutPath
import Canon.Lemmas.RibbonGraph.Tail.Narrow

/-!
# Legs and tails of a relabelled diagram

A relabelling of a ribbon diagram carries the legs of the diagram to the legs of the relabelled
diagram, with the same positions, and a system of tails of the diagram to a system of tails of
the relabelled diagram with the same charts. Everything that is built from the tails is the
same in the new names: the continuations of the legs, the feet, and the ribbons of the cut
diagram, which are run the other way where the relabelling says so.

## Main definitions and results

* `RibbonGraphB.Diagram.Relabelling.legEquiv`: the legs in the new names.
* `RibbonGraphB.Diagram.Relabelling.legPos_relabel`: the positions of the legs are the same.
* `RibbonGraphB.Diagram.Relabelling.tails`: the tails in the new names.
* `RibbonGraphB.Diagram.Relabelling.cutStrand_tails`, `cutFraming_tails`: the ribbons of the
  cut of the relabelled diagram.
* `RibbonGraphB.Diagram.Relabelling.feet_tails`, `isClear_tails`, `isFanClear_tails`: the same
  feet; clear systems stay clear.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- Two legs with the same coupon, the same base and the same place are equal. -/
theorem Leg.ext' {Γ : RibbonGraphB} {ℓ ℓ' : Γ.Leg} (hc : ℓ.coupon = ℓ'.coupon)
    (ht : ℓ.top = ℓ'.top) (hi : (ℓ.idx : ℕ) = ℓ'.idx) : ℓ = ℓ' := by
  obtain ⟨c, top, i⟩ := ℓ
  obtain ⟨c', top', i'⟩ := ℓ'
  obtain rfl : c = c' := hc
  obtain rfl : top = top' := ht
  obtain rfl : i = i' := Fin.ext hi
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Beyond a base that is attached to no coupon a ribbon has no continuation. -/
theorem TailSystem.endCont_of_none {D : Diagram A B} (τ : D.TailSystem)
    {b : Fin D.graph.ribbons × Bool} (h : D.graph.legOf b = none) : τ.endCont b = fun _ => 0 := by
  unfold TailSystem.endCont
  rw [h]

/-- Beyond a base that is attached to no coupon the continuation of a ribbon has no framing. -/
theorem TailSystem.endFrame_of_none {D : Diagram A B} (τ : D.TailSystem)
    {b : Fin D.graph.ribbons × Bool} (h : D.graph.legOf b = none) : τ.endFrame b = fun _ => 0 := by
  unfold TailSystem.endFrame
  rw [h]

namespace Relabelling

variable {D : Diagram A B} {Γ : RibbonGraphB} {col : Γ.Colouring C} (R : D.Relabelling Γ col)

/-! ### Legs -/

/-- The bases attached to a base of a coupon of the new graph. -/
theorem legs_symm (c : Fin Γ.coupons) (top : Bool) :
    Γ.legs c top = (D.graph.legs (R.coupon.symm c) top).map R.baseMap := by
  have h := R.legs (R.coupon.symm c) top
  rwa [Equiv.apply_symm_apply] at h

/-- A base of a coupon of the diagram and the same base of the coupon with the new number carry the
same number of legs. -/
theorem length_legs (c : Fin D.graph.coupons) (top : Bool) :
    (Γ.legs (R.coupon c) top).length = (D.graph.legs c top).length := by
  rw [R.legs, List.length_map]

/-- A base of a coupon of the new graph and the same base of the coupon with the old number carry
the same number of legs. -/
theorem length_legs_symm (c : Fin Γ.coupons) (top : Bool) :
    (Γ.legs c top).length = (D.graph.legs (R.coupon.symm c) top).length := by
  rw [R.legs_symm, List.length_map]

/-- The new name of a leg. -/
def legMap (ℓ : D.graph.Leg) : Γ.Leg :=
  ⟨R.coupon ℓ.coupon, ℓ.top, Fin.cast (R.length_legs _ _).symm ℓ.idx⟩

/-- The old name of a leg. -/
def legInv (ℓ : Γ.Leg) : D.graph.Leg :=
  ⟨R.coupon.symm ℓ.coupon, ℓ.top, Fin.cast (R.length_legs_symm _ _) ℓ.idx⟩

/-- The legs of the diagram and the legs of the new graph correspond. -/
def legEquiv : D.graph.Leg ≃ Γ.Leg where
  toFun := R.legMap
  invFun := R.legInv
  left_inv _ := Leg.ext' (R.coupon.symm_apply_apply _) rfl rfl
  right_inv _ := Leg.ext' (R.coupon.apply_symm_apply _) rfl rfl

/-- The coupon of the old name of a leg is the old number of the coupon of the leg. -/
@[simp]
theorem legInv_coupon (ℓ : Γ.Leg) : (R.legInv ℓ).coupon = R.coupon.symm ℓ.coupon :=
  rfl

/-- The old name of a leg lies on the same base, bottom or top, as the leg. -/
@[simp]
theorem legInv_top (ℓ : Γ.Leg) : (R.legInv ℓ).top = ℓ.top :=
  rfl

/-- The old name of a leg has the same place among the legs of its base as the leg. -/
@[simp]
theorem legInv_idx (ℓ : Γ.Leg) : ((R.legInv ℓ).idx : ℕ) = ℓ.idx :=
  rfl

/-- The new name of the old name of a leg is the leg itself. -/
@[simp]
theorem legMap_legInv (ℓ : Γ.Leg) : R.legMap (R.legInv ℓ) = ℓ :=
  R.legEquiv.apply_symm_apply ℓ

/-- The old name of the new name of a leg is the leg itself. -/
@[simp]
theorem legInv_legMap (ℓ : D.graph.Leg) : R.legInv (R.legMap ℓ) = ℓ :=
  R.legEquiv.symm_apply_apply ℓ

/-- The base attached at a leg, in the new names. -/
theorem legEnd_legInv (ℓ : Γ.Leg) : R.baseMap (D.graph.legEnd (R.legInv ℓ)) = Γ.legEnd ℓ := by
  unfold legEnd
  rw [List.get_of_eq (R.legs_symm ℓ.coupon ℓ.top)]
  simp [legInv]

/-- The base attached at a leg, in the old names. -/
theorem baseInv_legEnd (ℓ : Γ.Leg) : R.baseInv (Γ.legEnd ℓ) = D.graph.legEnd (R.legInv ℓ) := by
  rw [← R.legEnd_legInv, R.baseInv_baseMap]

/-- The leg at which a base is attached. -/
theorem legOf_baseInv (b : Fin Γ.ribbons × Bool) :
    D.graph.legOf (R.baseInv b) = (Γ.legOf b).map R.legInv := by
  cases h : Γ.legOf b with
  | none =>
    rw [Option.map_none, legOf_eq_none_iff]
    intro c top hb
    rw [legOf_eq_none_iff] at h
    refine h (R.coupon c) top ?_
    have := R.mem_legs_baseMap.2 hb
    rwa [R.baseMap_baseInv] at this
  | some ℓ =>
    rw [Option.map_some, legOf_eq_some_iff, ← R.baseInv_legEnd, (legOf_eq_some_iff Γ).1 h]


/-! ### The ends of the ribbons -/

/-- The end of a ribbon of the relabelled diagram at a base is the end of the ribbon of the
diagram at the old name of the base. -/
theorem relabel_strand_level (b : Fin Γ.ribbons × Bool) :
    (D.relabel R).strand b.1 (level b.2) = D.strand (R.baseInv b).1 (level (R.baseInv b).2) := by
  show D.strand (R.ribbon.symm b.1) (flipParam (R.flip (R.ribbon.symm b.1)) (level b.2)) =
    D.strand (R.ribbon.symm b.1) (level (xor b.2 (R.flip (R.ribbon.symm b.1))))
  congr 1
  cases b.2 <;> cases R.flip (R.ribbon.symm b.1) <;> simp [level]

/-- The velocity with which a ribbon of the relabelled diagram leaves its base, pointing out of
the ribbon, is that of the ribbon of the diagram at the old name of the base. -/
theorem relabel_deriv_level (b : Fin Γ.ribbons × Bool) :
    outward b.2 • deriv ((D.relabel R).strand b.1) (level b.2) =
      outward (R.baseInv b).2 • deriv (D.strand (R.baseInv b).1) (level (R.baseInv b).2) := by
  have h : (D.relabel R).strand b.1 =
      fun s => D.strand (R.ribbon.symm b.1) (flipParam (R.flip (R.ribbon.symm b.1)) s) := rfl
  rw [h, deriv_comp_flipParam, smul_smul]
  show _ = outward (xor b.2 (R.flip (R.ribbon.symm b.1))) •
    deriv (D.strand (R.ribbon.symm b.1)) (level (xor b.2 (R.flip (R.ribbon.symm b.1))))
  cases b.2 <;> cases R.flip (R.ribbon.symm b.1) <;> simp [level, outward]

/-! ### The positions of the legs -/

/-- **The legs of the relabelled diagram sit at the same positions.** -/
theorem legPos_relabel (c : Fin Γ.coupons) (top : Bool) :
    (D.relabel R).legPos c top = D.legPos (R.coupon.symm c) top := by
  have h1 := (D.relabel R).forall₂_isBaseAt c top
    (fun x hx => (D.relabel R).legPos_mem_Ioo c top hx) ((D.relabel R).forall₂_legPos c top)
  have h2 := D.forall₂_isBaseAt (R.coupon.symm c) top
    (fun x hx => D.legPos_mem_Ioo _ top hx) (D.forall₂_legPos _ top)
  have h3 : List.Forall₂ ((D.relabel R).IsBaseAt c top) (Γ.legs c top)
      (D.legPos (R.coupon.symm c) top) := by
    rw [R.legs_symm, List.forall₂_map_left_iff]
    refine h2.imp fun b x hb => ?_
    obtain ⟨ha, hx, hs⟩ := hb
    refine ⟨?_, hx, ?_⟩
    · show Γ.annular (R.ribbon b.1) = false
      rw [R.annular]
      exact ha
    · rw [R.relabel_strand_level, R.baseInv_baseMap]
      exact hs
  exact List.right_unique_forall₂' ((D.relabel R).rightUnique_isBaseAt c top) h1 h3

/-- The position of a leg of the relabelled diagram. -/
theorem legX_relabel (ℓ : Γ.Leg) : (D.relabel R).legX ℓ = D.legX (R.legInv ℓ) := by
  unfold legX
  rw [R.legPos_relabel]
  rfl

/-- The point of the unit square at which a leg of the relabelled diagram is attached. -/
theorem legBase_relabel (ℓ : Γ.Leg) : (D.relabel R).legBase ℓ = D.legBase (R.legInv ℓ) := by
  unfold legBase
  rw [R.legX_relabel]
  rfl

/-! ### Tails -/

/-- A tail of a coupon of the diagram is a tail of the coupon with the new number. -/
def tail {c : Fin Γ.coupons} (T : D.Tail (R.coupon.symm c)) : (D.relabel R).Tail c where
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
    rw [R.legPos_relabel]
    exact T.lt_column
  column_lt := T.column_lt
  chart_eq := T.chart_eq
  chart_foot := T.chart_foot
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := T.chart_immersion
  chart_mem_openCube := T.chart_mem_openCube

/-- The tails of the diagram, as tails of the relabelled diagram. -/
def tails (τ : D.TailSystem) : (D.relabel R).TailSystem :=
  fun c => R.tail (τ (R.coupon.symm c))

variable (τ : D.TailSystem)

/-- The tail of a coupon of the relabelled diagram has the chart of the tail of the coupon with the
old number. -/
@[simp]
theorem tails_chart (c : Fin Γ.coupons) : (R.tails τ c).chart = (τ (R.coupon.symm c)).chart :=
  rfl

/-- The tail of a coupon of the relabelled diagram has the column of the tail of the coupon with the
old number. -/
@[simp]
theorem tails_column (c : Fin Γ.coupons) : (R.tails τ c).column = (τ (R.coupon.symm c)).column :=
  rfl

/-- The tail of a coupon of the relabelled diagram has the half width of the tail of the coupon with
the old number. -/
@[simp]
theorem tails_halfWidth (c : Fin Γ.coupons) :
    (R.tails τ c).halfWidth = (τ (R.coupon.symm c)).halfWidth :=
  rfl

/-- The tail of a coupon of the relabelled diagram has the depth of the tail of the coupon with the
old number. -/
@[simp]
theorem tails_depth (c : Fin Γ.coupons) : (R.tails τ c).depth = (τ (R.coupon.symm c)).depth :=
  rfl

/-- The tail of a coupon of the relabelled diagram has the shift of the tail of the coupon with the
old number. -/
@[simp]
theorem tails_shift (c : Fin Γ.coupons) : (R.tails τ c).shift = (τ (R.coupon.symm c)).shift :=
  rfl

/-- The tail of a coupon of the relabelled diagram has the margin of the tail of the coupon with the
old number. -/
@[simp]
theorem tails_margin (c : Fin Γ.coupons) : (R.tails τ c).margin = (τ (R.coupon.symm c)).margin :=
  rfl

/-- The tail of a coupon of the relabelled diagram has the band of the tail of the coupon with the
old number. -/
@[simp]
theorem tails_band (c : Fin Γ.coupons) : (R.tails τ c).band = (τ (R.coupon.symm c)).band :=
  rfl

/-- The tail of a coupon of the relabelled diagram has as many bottom legs as the tail of the coupon
with the old number. -/
@[simp]
theorem tails_numBottom (c : Fin Γ.coupons) :
    (R.tails τ c).numBottom = (τ (R.coupon.symm c)).numBottom :=
  R.length_legs_symm c false

/-- The tail of a coupon of the relabelled diagram has as many legs as the tail of the coupon with
the old number. -/
@[simp]
theorem tails_numLegs (c : Fin Γ.coupons) :
    (R.tails τ c).numLegs = (τ (R.coupon.symm c)).numLegs :=
  congrArg₂ (· + ·) (R.length_legs_symm c false) (R.length_legs_symm c true)

/-- The tail of a coupon of the relabelled diagram has the same `k`-th cable column as the tail of
the coupon with the old number. -/
@[simp]
theorem tails_cableColumn (c : Fin Γ.coupons) (k : ℕ) :
    (R.tails τ c).cableColumn k = (τ (R.coupon.symm c)).cableColumn k := by
  simp only [Tail.cableColumn, tails_numLegs, tails_column, tails_halfWidth]

/-- The tail of a coupon of the relabelled diagram has the turn size of the tail of the coupon with
the old number. -/
@[simp]
theorem tails_turnSize (c : Fin Γ.coupons) :
    (R.tails τ c).turnSize = (τ (R.coupon.symm c)).turnSize := by
  simp only [Tail.turnSize, tails_numBottom]

/-! ### The continuations of the legs -/

/-- In the tails of the relabelled diagram, the `legIndex` of a leg is the `legIndex` of its old
name in the given tails. -/
@[simp]
theorem legIndex_tails (ℓ : Γ.Leg) : (R.tails τ).legIndex ℓ = τ.legIndex (R.legInv ℓ) := by
  show (if ℓ.top then (Γ.legs ℓ.coupon false).length + (ℓ.idx : ℕ)
    else (Γ.legs ℓ.coupon false).length - 1 - (ℓ.idx : ℕ)) = _
  rw [R.length_legs_symm]
  rfl

/-- In the tails of the relabelled diagram, the `legColumn` of a leg is the `legColumn` of its old
name in the given tails. -/
@[simp]
theorem legColumn_tails (ℓ : Γ.Leg) : (R.tails τ).legColumn ℓ = τ.legColumn (R.legInv ℓ) := by
  simp only [TailSystem.legColumn, tails_cableColumn, legIndex_tails, legInv_coupon]

/-- In the tails of the relabelled diagram, the `turnHeight` of a leg is the `turnHeight` of its old
name in the given tails. -/
@[simp]
theorem turnHeight_tails (ℓ : Γ.Leg) : (R.tails τ).turnHeight ℓ = τ.turnHeight (R.legInv ℓ) := by
  show 2 * (R.tails τ ℓ.coupon).turnSize * (((Γ.legs ℓ.coupon false).length : ℝ) - (ℓ.idx : ℕ)) = _
  rw [R.length_legs_symm, tails_turnSize]
  rfl

/-- In the tails of the relabelled diagram, the curve `legCurve` of a leg is the curve of its old
name in the given tails. -/
@[simp]
theorem legCurve_tails (ℓ : Γ.Leg) : (R.tails τ).legCurve ℓ = τ.legCurve (R.legInv ℓ) := by
  funext s
  simp only [TailSystem.legCurve, legColumn_tails, turnHeight_tails, tails_turnSize,
    R.legX_relabel, legInv_top, legInv_coupon]
  rfl

/-- In the tails of the relabelled diagram, the `legTime` of a leg is the `legTime` of its old name
in the given tails. -/
@[simp]
theorem legTime_tails (ℓ : Γ.Leg) : (R.tails τ).legTime ℓ = τ.legTime (R.legInv ℓ) := by
  simp only [TailSystem.legTime, turnHeight_tails, tails_depth, legInv_top, legInv_coupon]
  rfl

/-- In the tails of the relabelled diagram, the `legNormal` of a leg is the `legNormal` of its old
name in the given tails. -/
@[simp]
theorem legNormal_tails (ℓ : Γ.Leg) : (R.tails τ).legNormal ℓ = τ.legNormal (R.legInv ℓ) := by
  simp only [TailSystem.legNormal, tails_chart, R.legBase_relabel, legInv_coupon]

/-- In the tails of the relabelled diagram, the `legSpeed` of a leg is the `legSpeed` of its old
name in the given tails. -/
@[simp]
theorem legSpeed_tails (ℓ : Γ.Leg) : (R.tails τ).legSpeed ℓ = τ.legSpeed (R.legInv ℓ) := by
  have h := R.relabel_deriv_level (Γ.legEnd ℓ)
  rw [R.baseInv_legEnd] at h
  simp only [TailSystem.legSpeed, legNormal_tails, tails_chart, R.legBase_relabel, legInv_top,
    legInv_coupon]
  rw [← h]

/-- In the tails of the relabelled diagram, the continuation `cont` of a leg is the continuation of
its old name in the given tails. -/
@[simp]
theorem cont_tails (ℓ : Γ.Leg) : (R.tails τ).cont ℓ = τ.cont (R.legInv ℓ) := by
  funext t
  simp only [TailSystem.cont, tails_chart, legCurve_tails, legSpeed_tails, legInv_coupon]

/-- In the tails of the relabelled diagram, the framing `contFrame` of the continuation of a leg is
that of its old name in the given tails. -/
@[simp]
theorem contFrame_tails (ℓ : Γ.Leg) : (R.tails τ).contFrame ℓ = τ.contFrame (R.legInv ℓ) := by
  funext t
  simp only [TailSystem.contFrame, tails_chart, legCurve_tails, legSpeed_tails, legInv_coupon]

/-- In the tails of the relabelled diagram, the `lead` of a leg is the `lead` of its old name in the
given tails. -/
@[simp]
theorem lead_tails (ℓ : Γ.Leg) : (R.tails τ).lead ℓ = τ.lead (R.legInv ℓ) := by
  simp only [TailSystem.lead, legTime_tails, legSpeed_tails]

/-- The plane curves of the continuations of the legs of a coupon, in the new names. -/
theorem core_tails (c : Fin Γ.coupons) : (R.tails τ).core c = τ.core (R.coupon.symm c) := by
  ext q
  simp only [TailSystem.core, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ℓ, rfl, hq⟩
    rw [legCurve_tails, legTime_tails] at hq
    exact ⟨R.legInv ℓ, rfl, hq⟩
  · rintro ⟨ℓ, hc, hq⟩
    refine ⟨R.legMap ℓ, ?_, ?_⟩
    · show R.coupon ℓ.coupon = c
      rw [hc, Equiv.apply_symm_apply]
    · rw [legCurve_tails, legTime_tails, legInv_legMap]
      exact hq

/-- A clear system of tails is clear as a system of tails of the relabelled diagram. -/
theorem isClear_tails (h : τ.IsClear) : (R.tails τ).IsClear where
  strand_notMem c r s hs := h.strand_notMem _ _ _ (flipParam_mem_Icc hs)
  disjoint c c' hc := by
    rw [core_tails]
    exact h.disjoint _ _ fun h' => hc (R.coupon.symm.injective h')
  injOn c := by
    rw [core_tails]
    exact h.injOn _

/-! ### The fans -/

/-- The turn size of a coupon of the relabelled diagram is the turn size of the coupon with the old
number. -/
theorem turnSizeOf_relabel (c : Fin Γ.coupons) :
    (D.relabel R).turnSizeOf c = D.turnSizeOf (R.coupon.symm c) := by
  show 1 / (6 * (((Γ.legs c false).length : ℝ) + 1)) = _
  rw [R.length_legs_symm]
  rfl

/-- The turn height of a leg of the relabelled diagram is the turn height of its old name. -/
theorem turnHeightOf_relabel (ℓ : Γ.Leg) :
    (D.relabel R).turnHeightOf ℓ = D.turnHeightOf (R.legInv ℓ) := by
  show 2 * (D.relabel R).turnSizeOf ℓ.coupon *
    (((Γ.legs ℓ.coupon false).length : ℝ) - (ℓ.idx : ℕ)) = _
  rw [R.length_legs_symm, turnSizeOf_relabel]
  rfl

/-- The continuation of a leg of the relabelled diagram for a given column. -/
theorem legCurveAt_relabel (ℓ : Γ.Leg) (p s : ℝ) :
    (D.relabel R).legCurveAt ℓ p s = D.legCurveAt (R.legInv ℓ) p s := by
  simp only [legCurveAt, turnSizeOf_relabel, turnHeightOf_relabel, R.legX_relabel, legInv_top,
    legInv_coupon]
  rfl

/-- In the tails of the relabelled diagram, the `fanColumn` of a leg at the angle `θ` is the
`fanColumn` of its old name in the given tails. -/
@[simp]
theorem fanColumn_tails (ℓ : Γ.Leg) (θ : ℝ) :
    (R.tails τ).fanColumn ℓ θ = τ.fanColumn (R.legInv ℓ) θ := by
  simp only [TailSystem.fanColumn, legColumn_tails, tails_column, legInv_coupon]

/-- The fan of a coupon, in the new names. -/
theorem fan_tails (c : Fin Γ.coupons) : (R.tails τ).fan c = τ.fan (R.coupon.symm c) := by
  ext q
  simp only [TailSystem.fan, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ℓ, rfl, z, hz, rfl⟩
    rw [legTime_tails] at hz
    exact ⟨R.legInv ℓ, rfl, z, hz, by simp only [legCurveAt_relabel, fanColumn_tails]⟩
  · rintro ⟨ℓ, hc, z, hz, rfl⟩
    refine ⟨R.legMap ℓ, ?_, z, ?_, ?_⟩
    · show R.coupon ℓ.coupon = c
      rw [hc, Equiv.apply_symm_apply]
    · rw [legTime_tails, legInv_legMap]
      exact hz
    · simp only [legCurveAt_relabel, fanColumn_tails, legInv_legMap]

/-- A system of tails that is clear for all narrower bands is so as a system of tails of the
relabelled diagram. -/
theorem isFanClear_tails (h : τ.IsFanClear) : (R.tails τ).IsFanClear where
  strand_notMem c r s hs := h.strand_notMem _ _ _ (flipParam_mem_Icc hs)
  disjoint c c' hc := by
    rw [fan_tails]
    exact h.disjoint _ _ fun h' => hc (R.coupon.symm.injective h')
  injOn c := by
    rw [fan_tails]
    exact h.injOn _


/-! ### The cut ribbons -/

/-- In the tails of the relabelled diagram, the `endLead` of a base of a ribbon is the `endLead` of
the base with the old name in the given tails. -/
theorem endLead_tails (b : Fin Γ.ribbons × Bool) :
    (R.tails τ).endLead b = τ.endLead (R.baseInv b) := by
  cases h : Γ.legOf b with
  | none =>
    have h' : D.graph.legOf (R.baseInv b) = none := by rw [R.legOf_baseInv, h, Option.map_none]
    rw [TailSystem.endLead_of_none τ h']
    exact TailSystem.endLead_of_none (R.tails τ) h
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff Γ).1 h
    rw [R.baseInv_legEnd, TailSystem.endLead_legEnd τ, ← lead_tails]
    exact TailSystem.endLead_legEnd (R.tails τ) ℓ

/-- In the tails of the relabelled diagram, the `endOn` of a base of a ribbon is the `endOn` of the
base with the old name in the given tails. -/
theorem endOn_tails (b : Fin Γ.ribbons × Bool) :
    (R.tails τ).endOn b = τ.endOn (R.baseInv b) := by
  cases h : Γ.legOf b with
  | none =>
    have h' : D.graph.legOf (R.baseInv b) = none := by rw [R.legOf_baseInv, h, Option.map_none]
    rw [TailSystem.endOn_of_none τ h']
    exact TailSystem.endOn_of_none (R.tails τ) h
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff Γ).1 h
    rw [R.baseInv_legEnd, TailSystem.endOn_legEnd τ]
    exact TailSystem.endOn_legEnd (R.tails τ) ℓ

/-- In the tails of the relabelled diagram, the continuation `endCont` of a ribbon beyond a base is
its continuation beyond the base with the old name in the given tails. -/
theorem endCont_tails (b : Fin Γ.ribbons × Bool) :
    (R.tails τ).endCont b = τ.endCont (R.baseInv b) := by
  cases h : Γ.legOf b with
  | none =>
    have h' : D.graph.legOf (R.baseInv b) = none := by rw [R.legOf_baseInv, h, Option.map_none]
    rw [TailSystem.endCont_of_none τ h']
    exact TailSystem.endCont_of_none (R.tails τ) h
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff Γ).1 h
    rw [R.baseInv_legEnd, TailSystem.endCont_legEnd τ, ← cont_tails]
    exact TailSystem.endCont_legEnd (R.tails τ) ℓ

/-- In the tails of the relabelled diagram, the framing `endFrame` of the continuation of a ribbon
beyond a base is that beyond the base with the old name in the given tails. -/
theorem endFrame_tails (b : Fin Γ.ribbons × Bool) :
    (R.tails τ).endFrame b = τ.endFrame (R.baseInv b) := by
  cases h : Γ.legOf b with
  | none =>
    have h' : D.graph.legOf (R.baseInv b) = none := by rw [R.legOf_baseInv, h, Option.map_none]
    rw [TailSystem.endFrame_of_none τ h']
    exact TailSystem.endFrame_of_none (R.tails τ) h
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff Γ).1 h
    rw [R.baseInv_legEnd, TailSystem.endFrame_legEnd τ, ← contFrame_tails]
    exact TailSystem.endFrame_legEnd (R.tails τ) ℓ

/-- The old name of a base of a ribbon that is not run the other way. -/
theorem baseInv_of_flip_eq_false {r : Fin Γ.ribbons} (h : R.flip (R.ribbon.symm r) = false)
    (e : Bool) : R.baseInv (r, e) = (R.ribbon.symm r, e) := by
  simp [baseInv, h]

/-- The old name of a base of a ribbon that is run the other way. -/
theorem baseInv_of_flip_eq_true {r : Fin Γ.ribbons} (h : R.flip (R.ribbon.symm r) = true)
    (e : Bool) : R.baseInv (r, e) = (R.ribbon.symm r, !e) := by
  simp [baseInv, h]

/-- **The ribbons of the cut of the relabelled diagram**, in the parameter of the ribbons: the
cut ribbons of the diagram, run the other way where the relabelling says so. -/
theorem cutPath_tails (δ : ℝ) (r : Fin Γ.ribbons) (u : ℝ) :
    (R.tails τ).cutPath δ r u =
      τ.cutPath δ (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) u) := by
  have hs : (D.relabel R).strand r u =
      D.strand (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) u) := rfl
  unfold TailSystem.cutPath
  rw [endOn_tails, endOn_tails, endCont_tails, endCont_tails, hs]
  cases hf : R.flip (R.ribbon.symm r)
  · rw [R.baseInv_of_flip_eq_false hf, R.baseInv_of_flip_eq_false hf]
    rfl
  · rw [R.baseInv_of_flip_eq_true hf, R.baseInv_of_flip_eq_true hf]
    simp only [flipParam_true, Bool.not_true, Bool.not_false]
    rw [show 1 - u - 1 = -u by ring, show -(1 - u) = u - 1 by ring, add_right_comm]

/-- The framings of the ribbons of the cut of the relabelled diagram, in the parameter of the
ribbons. -/
theorem cutFramePath_tails (δ : ℝ) (r : Fin Γ.ribbons) (u : ℝ) :
    (R.tails τ).cutFramePath δ r u =
      τ.cutFramePath δ (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) u) := by
  have hs : (D.relabel R).framing r u =
      D.framing (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) u) := rfl
  unfold TailSystem.cutFramePath
  rw [endOn_tails, endOn_tails, endFrame_tails, endFrame_tails, hs]
  cases hf : R.flip (R.ribbon.symm r)
  · rw [R.baseInv_of_flip_eq_false hf, R.baseInv_of_flip_eq_false hf]
    rfl
  · rw [R.baseInv_of_flip_eq_true hf, R.baseInv_of_flip_eq_true hf]
    simp only [flipParam_true, Bool.not_true, Bool.not_false]
    rw [show 1 - u - 1 = -u by ring, show -(1 - u) = u - 1 by ring, add_right_comm]

/-- The parameter of a ribbon of the relabelled diagram that corresponds to a parameter of the
cut ribbon. -/
theorem cutParam_tails (r : Fin Γ.ribbons) (s : ℝ) :
    (R.tails τ).cutParam r s = flipParam (R.flip (R.ribbon.symm r))
      (τ.cutParam (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) s)) := by
  unfold TailSystem.cutParam
  rw [endLead_tails, endLead_tails]
  cases hf : R.flip (R.ribbon.symm r)
  · rw [R.baseInv_of_flip_eq_false hf, R.baseInv_of_flip_eq_false hf]
    rfl
  · rw [R.baseInv_of_flip_eq_true hf, R.baseInv_of_flip_eq_true hf]
    simp only [flipParam_true, Bool.not_true, Bool.not_false]
    ring

/-- **The ribbons of the cut of the relabelled diagram** are the ribbons of the cut of the
diagram, run the other way where the relabelling says so. -/
theorem cutStrand_tails (δ : ℝ) (r : Fin Γ.ribbons) (s : ℝ) :
    (R.tails τ).cutStrand δ r s =
      τ.cutStrand δ (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) s) := by
  unfold TailSystem.cutStrand
  rw [cutPath_tails, cutParam_tails, flipParam_flipParam]

/-- The framings of the ribbons of the cut of the relabelled diagram. -/
theorem cutFraming_tails (δ : ℝ) (r : Fin Γ.ribbons) (s : ℝ) :
    (R.tails τ).cutFraming δ r s =
      τ.cutFraming δ (R.ribbon.symm r) (flipParam (R.flip (R.ribbon.symm r)) s) := by
  unfold TailSystem.cutFraming
  rw [cutFramePath_tails, cutParam_tails, flipParam_flipParam]

/-! ### The feet -/

/-- The foot of a leg of the relabelled diagram. -/
theorem foot_tails (ℓ : Γ.Leg) : (R.tails τ).foot ℓ = τ.foot (R.legInv ℓ) := by
  unfold TailSystem.foot
  rw [legColumn_tails]
  show ((1 / 2, (τ (R.coupon.symm ℓ.coupon)).shift + τ.legColumn (R.legInv ℓ)), (1, 0),
    col.ribbon (Γ.legEnd ℓ).1, Γ.upward (Γ.legEnd ℓ) false) = _
  rw [← R.legEnd_legInv, R.upward_baseMap]
  show (_, _, col.ribbon (R.ribbon (D.graph.legEnd (R.legInv ℓ)).1), _) = _
  rw [R.colour_ribbon]
  rfl

/-- **The feet of the tails are the same** for the relabelled diagram. -/
theorem feet_tails : (R.tails τ).feet = τ.feet := by
  unfold TailSystem.feet
  ext x
  constructor
  · rintro ⟨ℓ, rfl⟩
    exact ⟨R.legInv ℓ, (R.foot_tails τ ℓ).symm⟩
  · rintro ⟨ℓ, rfl⟩
    exact ⟨R.legMap ℓ, by rw [foot_tails, legInv_legMap]⟩

end Relabelling

end Diagram

end RibbonGraphB
