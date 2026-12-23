/-
The tail of the standard coupon: a vertical band in the centre plane, and the ribbons of the
standard coupon cut along it.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCouponChart
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram
import Canon.Lemmas.RibbonGraph.Tail.Narrow

/-!
# The tail of the standard coupon

The standard coupon over a centred object has one coupon, in the centre plane `x = 1 / 2`, and a
vertical ribbon from its top base to every point of the object. This file gives it a tail that
lies in the centre plane as well: the band below the middle half of the bottom base, with the
chart `RibbonGraphB.crownChart`. The continuations of the ribbons run down the square of the
coupon and the band, in the centre plane, with strictly decreasing height, and near the top base
they are the prolongations of the ribbons themselves, so that cutting does not change the
ribbons there. The system of tails is clear, and every splicing width below `1 / 8` is fine for
it.

* `RibbonGraphB.Diagram.standardTails`: the system of tails of the standard coupon.
* `RibbonGraphB.Diagram.standardTails_isFanClear`: it is clear for all narrower bands.
* `RibbonGraphB.Diagram.standardTails_splice`: the spliced curves are the continuations.
* `RibbonGraphB.Diagram.standardTails_isFine`: the splicing widths below `1 / 8` are fine.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- Above the height `-1 / 12` the height in the cube grows at the rate `1 / 3`. -/
theorem crownRise_of_gt {y : ℝ} (h : -1 / 12 < y) : crownRise y = 1 / 3 := by
  rw [crownRise, deriv_crownBlend_of_gt h, crownBlend_of_ge h.le]
  ring

/-- Above the height `-1 / 12` the rows of the chart have the slope of the coupon. -/
theorem crownSlope_of_ge (ε : ℝ) {y : ℝ} (h : -1 / 12 ≤ y) : crownSlope ε y = 1 - 2 * ε := by
  rw [crownSlope, crownBlend_of_ge h]
  ring

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

open Boundary

variable {B : Boundary V} (hB : B.IsCentred)
  (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj)

/-! ### The legs of the standard coupon -/

/-- The standard coupon has only one coupon. -/
theorem standardCoupon_coupon_eq (c c' : Fin (standardCoupon hB f).graph.coupons) : c = c' :=
  Subsingleton.elim (α := Fin 1) c c'

/-- Every leg of the standard coupon is attached to the top base. -/
theorem standardCoupon_leg_top (ℓ : (standardCoupon hB f).graph.Leg) : ℓ.top = true := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · exact i.elim0
  · rfl

/-- Every leg of the standard coupon is the bottom base of a ribbon. -/
theorem standardCoupon_legEnd_snd (ℓ : (standardCoupon hB f).graph.Leg) :
    ((standardCoupon hB f).graph.legEnd ℓ).2 = false := by
  have h := (standardCoupon hB f).graph.legEnd_mem ℓ
  rw [standardCoupon_leg_top hB f ℓ, standardCoupon_legs_true] at h
  obtain ⟨j, -, hj⟩ := List.mem_map.1 h
  rw [← hj]

/-- No position is recorded on the bottom base of the standard coupon. -/
theorem standardCoupon_legPos_false (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardCoupon hB f).legPos c false = [] :=
  List.eq_nil_of_length_eq_zero ((standardCoupon hB f).length_legPos c false)

/-- The point where a leg of the standard coupon is attached lies on the top base. -/
theorem standardCoupon_legBase (ℓ : (standardCoupon hB f).graph.Leg) :
    (standardCoupon hB f).legBase ℓ = ((standardCoupon hB f).legX ℓ, 1) := by
  rw [legBase, standardCoupon_leg_top hB f ℓ]
  simp [level]

/-- The position of a leg of the standard coupon along the top base is that of the point of the
top under which its ribbon runs. -/
theorem standardCoupon_legX (ℓ : (standardCoupon hB f).graph.Leg) :
    B.margin + (1 - 2 * B.margin) * (standardCoupon hB f).legX ℓ =
      (B.pointList.get ((standardCoupon hB f).graph.legEnd ℓ).1).1.2 := by
  have h := (standardCoupon hB f).strand_legEnd ℓ
  exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h).symm

/-- The ribbon of a leg of the standard coupon, in the time after it has reached the coupon:
the vertical line under its point of the top, run downwards from the height `2 / 3`. -/
theorem standardCoupon_legPath (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    (standardCoupon hB f).legPath ℓ t =
      (1 / 2, (B.pointList.get ((standardCoupon hB f).graph.legEnd ℓ).1).1.2,
        2 / 3 - 1 / 3 * t) := by
  rw [legPath, standardCoupon_legEnd_snd hB f ℓ, standardCoupon_strand]
  simp only [vsegment, level, outward, Bool.false_eq_true, if_false]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 2 / 3 + (1 - 2 / 3) * (0 + -1 * t) = 2 / 3 - 1 / 3 * t
  ring

/-! ### The tail -/

/-- **The tail of the standard coupon**: the band in the centre plane below the middle half of
the bottom base of the coupon, with the chart `crownChart`. -/
def standardTail (c : Fin (standardCoupon hB f).graph.coupons) : (standardCoupon hB f).Tail c where
  chart := crownChart B.margin
  column := 1 / 2
  halfWidth := 1 / 4
  depth := 1 / 3
  shift := 0
  margin := 1 / 12
  chart_contDiff := contDiff_crownChart _
  margin_pos := by norm_num
  margin_lt := by norm_num
  halfWidth_pos := by norm_num
  column_pos := by norm_num
  lt_column := by
    intro x hx
    rw [standardCoupon_legPos_false] at hx
    exact absurd hx List.not_mem_nil
  column_lt := by norm_num
  chart_eq := fun q hq => crownChart_of_ge _ (by linarith)
  chart_foot := fun q hq => by
    rw [crownChart_of_le _ (by linarith), zero_add]
  foot_pos := by norm_num
  foot_lt := by norm_num
  chart_immersion := fun q _ => fderiv_crownChart_injective B.margin_pos B.margin_lt_half q
  chart_mem_openCube := by
    intro q hq hq2
    have h1 := crownChart_snd_fst_mem B.margin_pos B.margin_lt_half (q := q)
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have h2 : 0 < crownHeight q.2 := crownHeight_pos hq2
    have h3 : crownHeight q.2 ≤ 1 / 3 := crownHeight_le_third hq.2.2
    exact ⟨⟨⟨by norm_num [crownChart], by norm_num [crownChart]⟩, h1⟩, h2, by
      show crownHeight q.2 < 1
      linarith⟩

/-- **The system of tails of the standard coupon.** -/
def standardTails : (standardCoupon hB f).TailSystem :=
  standardTail hB f

/-- The chart of the tail of the standard coupon. -/
theorem standardTails_chart (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardTails hB f c).chart = crownChart B.margin :=
  rfl

/-- The band of the standard coupon has the depth `1 / 3`. -/
theorem standardTails_depth (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardTails hB f c).depth = 1 / 3 :=
  rfl

/-- The tail of the standard coupon descends. -/
theorem standardTails_isMonotone (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardTails hB f c).IsMonotone := by
  intro q _
  rw [standardTails_chart, fderiv_crownChart]
  simpa using crownRise_pos q.2

/-- The system of tails of the standard coupon is clear for all narrower bands. -/
theorem standardTails_isFanClear : (standardTails hB f).IsFanClear where
  strand_notMem := by
    rintro c r s hs ⟨q, hq, h⟩
    have e : crownHeight q.2 = 2 / 3 + (1 - 2 / 3) * s :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    have h3 : crownHeight q.2 ≤ 1 / 3 := crownHeight_le_third hq.2.2
    linarith [hs.1]
  disjoint := fun c c' h => absurd (Subsingleton.elim (α := Fin 1) c c') h
  injOn := fun c => (crownChart_injective B.margin_pos B.margin_lt_half).injOn

/-- The system of tails of the standard coupon is clear. -/
theorem standardTails_isClear : (standardTails hB f).IsClear :=
  (standardTails_isFanClear hB f).isClear

/-- The system of tails of the standard coupon is separated. -/
theorem standardTails_isSeparated : (standardTails hB f).IsSeparated :=
  (standardTails_isClear hB f).isSeparated

/-! ### The continuations of the legs -/

/-- The continuation of a leg of the standard coupon takes the time `4 / 3` in the chart. -/
theorem standardTails_legTime (ℓ : (standardCoupon hB f).graph.Leg) :
    (standardTails hB f).legTime ℓ = 4 / 3 := by
  rw [TailSystem.legTime, standardCoupon_leg_top hB f ℓ, if_pos rfl, standardTails_depth]
  norm_num

/-- The continuation of a leg of the standard coupon in the chart is a shift. -/
theorem standardTails_legCurve (ℓ : (standardCoupon hB f).graph.Leg) :
    (standardTails hB f).legCurve ℓ =
      shiftCurve ((standardCoupon hB f).legX ℓ) ((standardTails hB f).legColumn ℓ) := by
  funext s
  rw [TailSystem.legCurve, standardCoupon_leg_top hB f ℓ, if_pos rfl]

/-- The ribbons of the standard coupon reach the coupon at unit speed. -/
theorem standardTails_legSpeed (ℓ : (standardCoupon hB f).graph.Leg) :
    (standardTails hB f).legSpeed ℓ = 1 := by
  obtain ⟨-, a, ha⟩ := (standardTails hB f).legSpeed_spec ℓ
  rw [standardTails_chart, fderiv_crownChart, fderiv_crownChart, standardCoupon_legBase,
    standardCoupon_legEnd_snd, standardCoupon_leg_top, standardCoupon_strand, deriv_vsegment] at ha
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ha
  simp only [outward, Bool.false_eq_true, if_false, if_true, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, mul_zero, mul_one, crownRise_of_gt (show (-1 / 12 : ℝ) < 1 by norm_num)] at h3
  linarith

/-- The continuation of a leg of the standard coupon reaches the bottom face at the time
`4 / 3`. -/
theorem standardTails_lead (ℓ : (standardCoupon hB f).graph.Leg) :
    (standardTails hB f).lead ℓ = 4 / 3 := by
  rw [TailSystem.lead, standardTails_legTime, standardTails_legSpeed, div_one]

/-- The continuation of a leg of the standard coupon is the image of a shift under the chart. -/
theorem standardTails_cont (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    (standardTails hB f).cont ℓ t = crownChart B.margin
      (shiftCurve ((standardCoupon hB f).legX ℓ) ((standardTails hB f).legColumn ℓ) t) := by
  rw [TailSystem.cont, standardTails_legSpeed, one_mul, standardTails_legCurve, standardTails_chart]

/-- The continuations of the legs of the standard coupon lie in the centre plane. -/
theorem standardTails_cont_fst (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    ((standardTails hB f).cont ℓ t).1 = 1 / 2 := by
  rw [standardTails_cont]
  rfl

/-- The height of the continuation of a leg of the standard coupon. -/
theorem standardTails_cont_snd_snd (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    ((standardTails hB f).cont ℓ t).2.2 = crownHeight (1 - t) := by
  rw [standardTails_cont]
  rfl

/-- Up to the time `1 / 3` the continuation of a leg of the standard coupon is the prolongation
of its ribbon: the vertical line under the point of the top. -/
theorem standardTails_cont_of_le (ℓ : (standardCoupon hB f).graph.Leg) {t : ℝ}
    (ht : t ≤ 1 / 3) :
    (standardTails hB f).cont ℓ t = (standardCoupon hB f).legPath ℓ t := by
  rw [standardTails_cont, shiftCurve_of_le ht, crownChart_of_ge _ (by simp only; linarith),
    standardCoupon_legPath, ← standardCoupon_legX]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show 1 / 3 + 1 / 3 * (1 - t) = 2 / 3 - 1 / 3 * t
  ring

/-- **Cutting does not bend the ribbons of the standard coupon**: for a splicing width up to
`1 / 6` the spliced curve of a leg is the continuation of the leg. -/
theorem standardTails_splice {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 6)
    (ℓ : (standardCoupon hB f).graph.Leg) :
    (standardTails hB f).splice δ ℓ = (standardTails hB f).cont ℓ := by
  funext t
  rcases le_or_gt t (1 / 3) with ht | ht
  · rw [TailSystem.splice, standardTails_cont_of_le hB f ℓ ht, sub_self, smul_zero, add_zero]
  · exact (standardTails hB f).splice_of_ge h0 ℓ (by linarith)

/-- The velocity of the continuation of a leg of the standard coupon before the time `1 / 3`. -/
theorem standardTails_deriv_cont_of_lt (ℓ : (standardCoupon hB f).graph.Leg) {t : ℝ}
    (ht : t < 1 / 3) : deriv ((standardTails hB f).cont ℓ) t = (0, 0, -(1 / 3)) := by
  have hev : (standardTails hB f).cont ℓ =ᶠ[𝓝 t] fun t =>
      ((1 / 2 : ℝ), (B.pointList.get ((standardCoupon hB f).graph.legEnd ℓ).1).1.2,
        2 / 3 - 1 / 3 * t) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [standardTails_cont_of_le hB f ℓ (le_of_lt hs), standardCoupon_legPath]
  rw [hev.deriv_eq]
  have h3 : HasDerivAt (fun t : ℝ => 2 / 3 - 1 / 3 * t) (-(1 / 3)) t := by
    simpa using ((hasDerivAt_id t).const_mul (1 / 3 : ℝ)).const_sub (2 / 3)
  exact ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t _).prodMk h3)).deriv

/-- The height decreases along the continuation of a leg of the standard coupon. -/
theorem standardTails_deriv_cont_snd_snd (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    (deriv ((standardTails hB f).cont ℓ) t).2.2 < 0 := by
  have hd : DifferentiableAt ℝ ((standardTails hB f).cont ℓ) t :=
    ((standardTails hB f).contDiff_cont ℓ).differentiable (by simp) t
  rw [TangleB.Curve.deriv_snd_snd hd]
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ => crownHeight (1 - s)) (crownRise (1 - t) * -1) t :=
    (hasDerivAt_crownHeight (1 - t)).comp t h1
  have e : (fun s => ((standardTails hB f).cont ℓ s).2.2) = fun s : ℝ => crownHeight (1 - s) :=
    funext fun s => standardTails_cont_snd_snd hB f ℓ s
  rw [e, h2.deriv]
  linarith [crownRise_pos (1 - t)]

/-- The framing of the continuation of a leg of the standard coupon points in the first
coordinate direction. -/
theorem standardTails_contFrame (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    (standardTails hB f).contFrame ℓ t =
      (crownSlope B.margin (1 - t) * crownRise (1 - t), 0, 0) := by
  rw [TailSystem.contFrame, standardTails_legSpeed, one_mul, standardTails_legCurve,
    standardTails_chart, chartNormal_crownChart]
  rfl

/-- The framing of the spliced curve of a leg of the standard coupon points in the first
coordinate direction. -/
theorem standardTails_spliceFrame (δ : ℝ) (ℓ : (standardCoupon hB f).graph.Leg) (t : ℝ) :
    (standardTails hB f).spliceFrame δ ℓ t =
      (1 + smoothStep δ (2 * δ) t * (crownSlope B.margin (1 - t) * crownRise (1 - t) - 1),
        0, 0) := by
  rw [TailSystem.spliceFrame, standardTails_contFrame, legFramePath, standardCoupon_framing]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The first coordinate of the framing of a spliced curve is positive. -/
theorem standardTails_spliceFrame_pos (δ : ℝ) (t : ℝ) :
    0 < 1 + smoothStep δ (2 * δ) t * (crownSlope B.margin (1 - t) * crownRise (1 - t) - 1) := by
  have h0 := smoothStep_nonneg δ (2 * δ) t
  have h1 := smoothStep_le_one δ (2 * δ) t
  have hp : 0 < crownSlope B.margin (1 - t) * crownRise (1 - t) :=
    mul_pos (crownSlope_pos B.margin_pos B.margin_lt_half _) (crownRise_pos _)
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    norm_num
  · nlinarith

/-! ### Fine splicing widths -/

/-- **Every splicing width below `1 / 8` is fine for the tail of the standard coupon**, with the
window `1 / 4`. -/
theorem standardTails_isFine {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 8) :
    (standardTails hB f).IsFine δ (1 / 4) where
  pos := h0
  lt := by linarith
  le_one := by norm_num
  le_lead := fun ℓ => by
    rw [standardTails_lead]
    norm_num
  mono := by
    intro ℓ t ht
    rw [standardTails_splice hB f h0 (by linarith), standardTails_deriv_cont_of_lt hB f ℓ
      (by linarith [ht.2]), TailSystem.legForm_apply, TailSystem.legNormal, standardTails_chart,
      chartNormal_crownChart, fderiv_crownChart, standardCoupon_legBase, standardCoupon_leg_top,
      crownRise_of_gt (by norm_num), crownSlope_of_ge _ (by norm_num)]
    have hw : 0 < 1 - 2 * B.margin := by linarith [B.margin_lt_half]
    simp only [det3, outward, if_true]
    nlinarith [mul_pos hw hw]
  strand := by
    intro ℓ t ht r u hu h
    rw [standardTails_splice hB f h0 (by linarith),
      standardTails_cont_of_le hB f ℓ (by linarith [ht.2]), standardCoupon_legPath,
      standardCoupon_strand] at h
    have e1 : (B.pointList.get r).1.2 =
        (B.pointList.get ((standardCoupon hB f).graph.legEnd ℓ).1).1.2 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    have e2 : 2 / 3 + (1 - 2 / 3) * u = 2 / 3 - 1 / 3 * t :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    have hu0 : u = 0 := by linarith [hu.1, ht.1]
    refine ⟨hB.get_pointList_injective e1, ?_⟩
    rw [hu0, standardCoupon_legEnd_snd]
    simp [level]
  other := by
    intro ℓ ℓ' hne t ht t' ht' h
    rw [standardTails_splice hB f h0 (by linarith), standardTails_splice hB f h0 (by linarith)] at h
    have ht2 : t ∈ Icc 0 ((standardTails hB f).lead ℓ) := by
      rw [standardTails_lead]
      exact ⟨ht.1, by linarith [ht.2]⟩
    exact hne ((standardTails hB f).cont_inj (standardTails_isSeparated hB f)
      (Subsingleton.elim (α := Fin 1) _ _) ht' ht2 h).1.symm
  self := by
    intro ℓ t ht t' ht' h
    rw [standardTails_splice hB f h0 (by linarith)] at h
    have ht2 : t ∈ Icc 0 ((standardTails hB f).lead ℓ) := by
      rw [standardTails_lead]
      exact ⟨ht.1, by linarith [ht.2]⟩
    have := ((standardTails hB f).cont_inj (standardTails_isSeparated hB f) rfl
      ⟨by linarith [ht'.1], ht'.2⟩ ht2 h).2
    linarith [ht.2, ht'.1]
  frame := by
    intro ℓ t ht
    rw [standardTails_splice hB f h0 (by linarith), standardTails_deriv_cont_of_lt hB f ℓ
      (by linarith [ht.2]), standardTails_spliceFrame]
    exact linearIndependent_vertical
      (v := (1 + smoothStep δ (2 * δ) t *
        (crownSlope B.margin (1 - t) * crownRise (1 - t) - 1), 0))
      (fun h => (standardTails_spliceFrame_pos δ t).ne' (congrArg Prod.fst h)) (by norm_num)
  mem := by
    intro ℓ t ht
    rw [standardTails_splice hB f h0 (by linarith)]
    refine (standardTails hB f).cont_mem_openCube ℓ ⟨ht.1, ?_⟩
    rw [standardTails_lead]
    linarith [ht.2]

/-! ### The cut ribbons -/

/-- **The ribbons of the standard coupon cut along its tail are monotone in the centre plane**,
for a splicing width up to `1 / 6`: they lie in the plane `x = 1 / 2`, their framing vectors
have a positive first coordinate, and the height has no critical point on them. -/
theorem standardTails_cutStrand_monotone {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 6)
    (r : Fin (standardCoupon hB f).graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((standardTails hB f).cutStrand δ r s).1 = 1 / 2 ∧
      0 < ((standardTails hB f).cutFraming δ r s).1 ∧
        (deriv ((standardTails hB f).cutStrand δ r) s).2.2 ≠ 0 := by
  have hu := (standardTails hB f).cutParam_mem r hs
  have hk := (standardTails hB f).cutScale_pos r
  rw [TailSystem.deriv_cutStrand, TailSystem.cutStrand, TailSystem.cutFraming]
  rcases (standardTails hB f).cutPath_cases r hu with h2 | ⟨ℓ, rfl, t, ht, hpar⟩
  · rw [(standardTails hB f).cutPath_eq_strand h0 r (by linarith [h2.1]) (by linarith [h2.2]),
      (standardTails hB f).cutFramePath_eq_framing h0 r (by linarith [h2.1])
        (by linarith [h2.2]),
      (standardTails hB f).deriv_cutPath_of_mem h0 r h2, standardCoupon_strand, deriv_vsegment]
    refine ⟨rfl, ?_, ?_⟩
    · show (0 : ℝ) < 1
      exact one_pos
    · show (standardTails hB f).cutScale r * (1 - 2 / 3) ≠ 0
      exact mul_ne_zero hk.ne' (by norm_num)
  · rw [hpar, (standardTails hB f).cutPath_eq_splice h0 ℓ (by linarith [ht.1]),
      (standardTails hB f).cutFramePath_eq_spliceFrame h0 ℓ (by linarith [ht.1]),
      (standardTails hB f).deriv_cutPath_leg h0 ℓ (by linarith [ht.1]),
      standardTails_splice hB f h0 h1, standardTails_spliceFrame]
    refine ⟨standardTails_cont_fst hB f ℓ t, standardTails_spliceFrame_pos _ _, ?_⟩
    show (standardTails hB f).cutScale _ * (outward _ *
      (deriv ((standardTails hB f).cont ℓ) t).2.2) ≠ 0
    exact mul_ne_zero hk.ne' (mul_ne_zero (outward_ne_zero _)
      (standardTails_deriv_cont_snd_snd hB f ℓ t).ne)

end Diagram

end RibbonGraphB

end
