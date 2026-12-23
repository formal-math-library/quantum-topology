/-
The tail of the drawing of a coupon, and its cutting.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponChart
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponDrawing
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCouponTail
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.TailExists.Legs

/-!
# The cutting of the drawing of a coupon

The drawing of a coupon is cut along the band below the middle between its last leg on the bottom
base and the right side of the square, in the chart `RibbonDiagramB.couponChart`. Until the time
`turnSize` after it has reached the coupon, the continuation of a leg is the prolongation of the
leg, so splicing does not bend the legs.

* `RibbonDiagramB.couponTails`: the system of tails.
* `RibbonDiagramB.couponTails_splice`: the spliced curves are the continuations.
* `RibbonDiagramB.couponCutting`: the cutting.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)

/-! ### The legs -/

/-- The drawing has only one coupon. -/
theorem couponDrawing_coupon_eq (c c' : Fin (couponDrawing f).graph.coupons) : c = c' :=
  Subsingleton.elim (α := Fin 1) c c'

/-- A leg of the drawing is the curve over its position, attached by the end at the coupon. -/
theorem couponDrawing_leg (ℓ : (couponDrawing f).graph.Leg) :
    ((couponDrawing f).graph.legEnd ℓ).2 = !ℓ.top ∧
      (couponDrawing f).strand ((couponDrawing f).graph.legEnd ℓ).1 =
        leg ℓ.top ((couponDrawing f).legX ℓ) := by
  have hmem : (couponDrawing f).graph.legEnd ℓ ∈
      (legList X Y ℓ.top).map fun z => (legEquivFin X Y z.1, z.2) :=
    (couponDrawing f).graph.legEnd_mem ℓ
  obtain ⟨z, hz, he⟩ := List.mem_map.1 hmem
  obtain ⟨y, hy, h2⟩ : ∃ y, legCurve z.1 = leg ℓ.top y ∧ z.2 = !ℓ.top := by
    rcases mem_legList_iff.1 hz with ⟨h, j, rfl⟩ | ⟨h, j, rfl⟩
    · rw [h]
      exact ⟨rowY X j, rfl, rfl⟩
    · rw [h]
      exact ⟨rowY Y j, rfl, rfl⟩
  have hs : (couponDrawing f).strand ((couponDrawing f).graph.legEnd ℓ).1 = leg ℓ.top y := by
    show legCurve ((legEquivFin X Y).symm ((couponDrawing f).graph.legEnd ℓ).1) = _
    rw [← he, Equiv.symm_apply_apply, hy]
  refine ⟨by rw [← he]; exact h2, ?_⟩
  have h := (couponDrawing f).strand_legEnd ℓ
  rw [hs, ← he] at h
  simp only [h2] at h
  have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : y + legStep ℓ.top (level (!ℓ.top)) * (1 / 4 - y / 2) =
      1 / 4 + (couponDrawing f).legX ℓ / 2 := h1
  rw [legStep_of_attached ℓ.top (by cases ℓ.top <;> simp [level]; norm_num)] at h3
  rw [hs, show y = (couponDrawing f).legX ℓ by linarith]

/-- Every ribbon of the drawing is the ribbon of a leg. -/
theorem couponDrawing_exists_leg (r : Fin (couponDrawing f).graph.ribbons) :
    ∃ ℓ : (couponDrawing f).graph.Leg, ((couponDrawing f).graph.legEnd ℓ).1 = r := by
  have key : ∀ (p : Leg X Y) (top : Bool) (e : Bool), (p, e) ∈ legList X Y top →
      ∃ ℓ : (couponDrawing f).graph.Leg,
        ((couponDrawing f).graph.legEnd ℓ).1 = legEquivFin X Y p := by
    intro p top e h
    obtain ⟨i, hi⟩ := (couponDrawing f).graph.exists_legEnd_eq
      ((mem_couponGraph_legs X Y (c := (0 : Fin 1))).2 h)
    exact ⟨⟨(0 : Fin 1), top, i⟩, congrArg Prod.fst hi⟩
  rw [← (legEquivFin X Y).apply_symm_apply r]
  rcases (legEquivFin X Y).symm r with j | j
  · exact key _ false true (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩))
  · exact key _ true false (mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩))

/-- The prolongation of a leg runs along the line of the square over its position. -/
theorem couponDrawing_legPath (ℓ : (couponDrawing f).graph.Leg) {t : ℝ} (ht : -1 / 3 ≤ t) :
    (couponDrawing f).legPath ℓ t =
      square ((couponDrawing f).legX ℓ, level ℓ.top - outward ℓ.top * t) := by
  rw [Diagram.legPath, (couponDrawing_leg f ℓ).2, (couponDrawing_leg f ℓ).1, square_eq_flatPlaque,
    leg_apply, legStep_of_attached ℓ.top (by cases ℓ.top <;> simp [level, outward] <;> linarith)]
  cases ℓ.top <;>
    · simp only [flatPlaque, level, outward, Bool.not_false, Bool.not_true, if_true,
        Bool.false_eq_true, if_false]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        (dsimp only; ring)

/-- The velocity of the prolongation of a leg. -/
theorem couponDrawing_deriv_legPath (ℓ : (couponDrawing f).graph.Leg) {t : ℝ} (ht : -1 / 3 < t) :
    deriv ((couponDrawing f).legPath ℓ) t = (0, 0, -(outward ℓ.top / 3)) := by
  have hev : (couponDrawing f).legPath ℓ =ᶠ[𝓝 t] fun t => ((1 / 2 : ℝ),
      1 / 4 + (couponDrawing f).legX ℓ / 2, 1 / 3 + (level ℓ.top - outward ℓ.top * t) / 3) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [couponDrawing_legPath f ℓ (le_of_lt hs)]
    rfl
  rw [hev.deriv_eq]
  have h3 : HasDerivAt (fun t : ℝ => 1 / 3 + (level ℓ.top - outward ℓ.top * t) / 3)
      (-(outward ℓ.top / 3)) t := by
    refine (((((hasDerivAt_id t).const_mul (outward ℓ.top)).const_sub (level ℓ.top)).div_const
      3).const_add (1 / 3)).congr_deriv ?_
    ring
  exact ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t _).prodMk h3)).deriv

/-! ### The tail -/

/-- **The tail of the drawing of a coupon**: the band below the gap at the right end of the
bottom base, with the chart `RibbonDiagramB.couponChart`. -/
def couponTail (c : Fin (couponDrawing f).graph.coupons) : (couponDrawing f).Tail c where
  chart := couponChart
  column := (couponDrawing f).tailColumn c
  halfWidth := (couponDrawing f).tailGap c
  depth := 1 / 3
  shift := 0
  margin := 1 / 12
  chart_contDiff := contDiff_couponChart
  margin_pos := by norm_num
  margin_lt := by norm_num
  halfWidth_pos := ((couponDrawing f).tailColumn_spec c).1
  column_pos := by linarith [((couponDrawing f).tailColumn_spec c).2.1]
  lt_column := fun x hx => by linarith [((couponDrawing f).tailColumn_spec c).2.2.2 x hx]
  column_lt := ((couponDrawing f).tailColumn_spec c).2.2.1
  chart_eq := fun q hq => couponChart_of_ge (by linarith)
  chart_foot := fun q hq => by rw [couponChart_of_le (by linarith), zero_add]
  foot_pos := by linarith [((couponDrawing f).tailColumn_spec c).2.1]
  foot_lt := by linarith [((couponDrawing f).tailColumn_spec c).2.2.1]
  chart_immersion := fun q _ => fderiv_couponChart_injective q
  chart_mem_openCube := fun q hq hq2 => by
    obtain ⟨h1, h2, h3, -⟩ := (couponDrawing f).tailColumn_spec c
    exact couponChart_mem_openCube ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ ⟨hq2, hq.2.2⟩

/-- **The system of tails of the drawing of a coupon.** -/
def couponTails : (couponDrawing f).TailSystem :=
  couponTail f

/-- The chart of the tail. -/
theorem couponTails_chart (c : Fin (couponDrawing f).graph.coupons) :
    (couponTails f c).chart = couponChart :=
  rfl

/-- The tail descends. -/
theorem couponTails_isMonotone (c : Fin (couponDrawing f).graph.coupons) :
    (couponTails f c).IsMonotone := by
  intro q _
  rw [couponTails_chart, fderiv_couponChart]
  simpa using crownRise_pos q.2

/-- The system of tails is clear for all narrower bands. -/
theorem couponTails_isFanClear : (couponTails f).IsFanClear where
  strand_notMem := by
    rintro c r s hs ⟨q, hq, h⟩
    obtain ⟨ℓ, rfl⟩ := couponDrawing_exists_leg f r
    rw [(couponDrawing_leg f ℓ).2, couponTails_chart] at h
    obtain ⟨c', top, i⟩ := ℓ
    obtain rfl : c' = c := couponDrawing_coupon_eq f c' c
    cases top
    · have h1 : q.1 = (couponDrawing f).legX ⟨c', false, i⟩ := (leg_injective h).1
      have h2 := (couponDrawing f).le_getLastD_legPos c'
        ((couponDrawing f).legX_mem_legPos ⟨c', false, i⟩)
      have h3 : (couponDrawing f).tailColumn c' - (couponDrawing f).tailGap c' ≤ q.1 := hq.1.1
      have h4 := ((couponDrawing f).tailColumn_spec c').1
      have h5 : ((couponDrawing f).legPos c' false).getLastD 0 <
          (couponDrawing f).tailColumn c' - (couponDrawing f).tailGap c' := by
        unfold Diagram.tailColumn Diagram.tailGap
        linarith [((couponDrawing f).getLastD_legPos_mem c').2]
      linarith
    · rw [couponChart_apply, leg_apply] at h
      have h3 : crownHeight q.2 = 2 / 3 + s / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      linarith [crownHeight_le_third hq.2.2, hs.1]
  disjoint := fun c c' h => absurd (couponDrawing_coupon_eq f c c') h
  injOn := fun _ => couponChart_injective.injOn

/-- The system of tails is clear. -/
theorem couponTails_isClear : (couponTails f).IsClear :=
  (couponTails_isFanClear f).isClear

/-- The system of tails is separated. -/
theorem couponTails_isSeparated : (couponTails f).IsSeparated :=
  (couponTails_isClear f).isSeparated

/-! ### The continuations of the legs -/

/-- The legs reach the coupon at unit speed. -/
theorem couponTails_legSpeed (ℓ : (couponDrawing f).graph.Leg) :
    (couponTails f).legSpeed ℓ = 1 := by
  obtain ⟨-, a, ha⟩ := (couponTails f).legSpeed_spec ℓ
  rw [couponTails_chart, fderiv_couponChart, fderiv_couponChart, (couponDrawing_leg f ℓ).2,
    (couponDrawing_leg f ℓ).1, deriv_leg] at ha
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ha
  have hr : crownRise ((couponDrawing f).legBase ℓ).2 = 1 / 3 := by
    refine crownRise_of_gt ?_
    show (-1 / 12 : ℝ) < level ℓ.top
    cases ℓ.top <;> simp [level] <;> norm_num
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, mul_one, hr] at h3
  cases htop : ℓ.top <;> simp [htop, outward] at h3 <;> linarith

/-- The continuation of a leg is the image of its curve in the chart. -/
theorem couponTails_cont (ℓ : (couponDrawing f).graph.Leg) (t : ℝ) :
    (couponTails f).cont ℓ t = couponChart ((couponTails f).legCurve ℓ t) := by
  rw [Diagram.TailSystem.cont, couponTails_legSpeed, one_mul, couponTails_chart]

/-- The window of the legs: the size of the turns. -/
def couponWindow : ℝ :=
  1 / (6 * ((ends X).length + 1))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The window is positive and at most `1 / 6`. -/
theorem couponWindow_mem :
    couponWindow (X := X) ∈ Ioc (0 : ℝ) (1 / 6) := by
  have h : (0 : ℝ) ≤ (ends X).length := Nat.cast_nonneg _
  refine ⟨by unfold couponWindow; positivity, ?_⟩
  unfold couponWindow
  gcongr
  linarith

/-- The size of the turns of the tail is the window. -/
theorem couponTails_turnSize (c : Fin (couponDrawing f).graph.coupons) :
    (couponTails f c).turnSize = couponWindow (X := X) := by
  unfold Diagram.Tail.turnSize Diagram.Tail.numBottom couponWindow
  congr 4
  show ((legList X Y false).map _).length = _
  refine (List.length_map _).trans ?_
  simp [legList]

/-- Until the size of the turns has passed, the continuation of a leg runs along the line of the
square over its position. -/
theorem couponTails_legCurve_of_le (ℓ : (couponDrawing f).graph.Leg) {t : ℝ}
    (h1 : t ≤ couponWindow (X := X)) :
    (couponTails f).legCurve ℓ t =
      ((couponDrawing f).legX ℓ, level ℓ.top - outward ℓ.top * t) := by
  have hw := (couponWindow_mem (X := X))
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have h2 := (couponTails f).le_turnHeight i
    rw [Diagram.TailSystem.legCurve, if_neg Bool.false_ne_true,
      turnCurve_of_le (by rw [couponTails_turnSize]; exact hw.1)
        (by rw [couponTails_turnSize] at h2 ⊢; linarith)]
    simp [level, outward]
  · rw [Diagram.TailSystem.legCurve, if_pos rfl, shiftCurve_of_le (by linarith [hw.2])]
    simp [level, outward]

/-- Between `-1 / 12` and the window the continuation of a leg is its prolongation. -/
theorem couponTails_cont_of_mem (ℓ : (couponDrawing f).graph.Leg) {t : ℝ}
    (h0 : -1 / 12 ≤ t) (h1 : t ≤ couponWindow (X := X)) :
    (couponTails f).cont ℓ t = (couponDrawing f).legPath ℓ t := by
  have hw := (couponWindow_mem (X := X))
  rw [couponTails_cont, couponTails_legCurve_of_le f ℓ h1, couponDrawing_legPath f ℓ (by linarith),
    couponChart_of_ge]
  cases ℓ.top <;> simp [level, outward] <;> linarith [hw.2]

variable {f}

/-- Up to the window the spliced curve of a leg is the prolongation of the leg. -/
theorem couponTails_splice_of_le {δ : ℝ} (hδ : 0 < δ) (ℓ : (couponDrawing f).graph.Leg) {t : ℝ}
    (h1 : t ≤ couponWindow (X := X)) :
    (couponTails f).splice δ ℓ t = (couponDrawing f).legPath ℓ t := by
  rcases le_or_gt t 0 with h | h
  · exact (couponTails f).splice_of_le hδ ℓ (h.trans hδ.le)
  · rw [Diagram.TailSystem.splice, couponTails_cont_of_mem f ℓ (by linarith) h1, sub_self,
      smul_zero, add_zero]

/-- **Splicing does not bend the legs**: after the time `0` the spliced curve of a leg is its
continuation. -/
theorem couponTails_splice {δ : ℝ} (hδ : 0 < δ) (hδ' : 2 * δ ≤ couponWindow (X := X))
    (ℓ : (couponDrawing f).graph.Leg) {t : ℝ} (ht : 0 ≤ t) :
    (couponTails f).splice δ ℓ t = (couponTails f).cont ℓ t := by
  rcases le_or_gt t (couponWindow (X := X)) with h | h
  · rw [couponTails_splice_of_le hδ ℓ h, couponTails_cont_of_mem f ℓ (by linarith) h]
  · exact (couponTails f).splice_of_ge hδ ℓ (by linarith)

/-- The framing of a spliced curve points in the first coordinate direction. -/
theorem couponTails_spliceFrame_pos (δ : ℝ) (ℓ : (couponDrawing f).graph.Leg) (t : ℝ) :
    ∃ a > (0 : ℝ), (couponTails f).spliceFrame δ ℓ t = (a, 0, 0) := by
  have h0 := smoothStep_nonneg δ (2 * δ) t
  have h1 := smoothStep_le_one δ (2 * δ) t
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (couponTails f).contFrame ℓ t =
      (couponSlope q * crownRise q, 0, 0) := by
    refine ⟨((couponTails f).legCurve ℓ t).2, ?_⟩
    rw [Diagram.TailSystem.contFrame, couponTails_legSpeed, one_mul, couponTails_chart,
      chartNormal_couponChart]
  have hp : 0 < couponSlope q * crownRise q := mul_pos (couponSlope_pos q) (crownRise_pos q)
  refine ⟨1 + smoothStep δ (2 * δ) t * (couponSlope q * crownRise q - 1), ?_, ?_⟩
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      norm_num
    · nlinarith
  · rw [Diagram.TailSystem.spliceFrame, hq]
    show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + _ • ((_, (0 : ℝ), (0 : ℝ)) - ((1 : ℝ), (0 : ℝ), (0 : ℝ))) = _
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The continuations of the legs last longer than the window. -/
theorem couponTails_window_le_lead (ℓ : (couponDrawing f).graph.Leg) :
    couponWindow (X := X) ≤ (couponTails f).lead ℓ := by
  have hw := (couponWindow_mem (X := X))
  rw [Diagram.TailSystem.lead, couponTails_legSpeed, div_one]
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have h2 := (couponTails f).le_turnHeight i
    rw [couponTails_turnSize] at h2
    show _ ≤ (if false then 1 + (1 / 3 : ℝ) else 2 * _ + 1 / 3)
    simp only [Bool.false_eq_true, if_false]
    linarith [hw.1, hw.2]
  · show _ ≤ (if true then 1 + (1 / 3 : ℝ) else _)
    rw [if_pos rfl]
    linarith [hw.2]

/-- **Small splicing widths are fine for the tail of the drawing of a coupon.** -/
theorem couponTails_isFine {δ : ℝ} (h0 : 0 < δ) (h1 : 2 * δ < couponWindow (X := X) / 2) :
    (couponTails f).IsFine δ (couponWindow (X := X) / 2) where
  pos := h0
  lt := h1
  le_one := by linarith [(couponWindow_mem (X := X)).2]
  le_lead := fun ℓ => by
    linarith [couponTails_window_le_lead (f := f) ℓ, (couponWindow_mem (X := X)).1]
  mono := by
    intro ℓ t ht
    have hw := (couponWindow_mem (X := X))
    have hev : (couponTails f).splice δ ℓ =ᶠ[𝓝 t] (couponDrawing f).legPath ℓ := by
      filter_upwards [Iio_mem_nhds
        (show t < couponWindow (X := X) by linarith [ht.2, hw.1])] with s hs
      exact couponTails_splice_of_le h0 ℓ (le_of_lt hs)
    have hb : -1 / 12 < ((couponDrawing f).legBase ℓ).2 := by
      show (-1 / 12 : ℝ) < level ℓ.top
      cases ℓ.top <;> simp [level] <;> norm_num
    rw [hev.deriv_eq, couponDrawing_deriv_legPath f ℓ (by linarith [ht.1, hw.2]),
      Diagram.TailSystem.legForm_apply, Diagram.TailSystem.legNormal, couponTails_chart,
      chartNormal_couponChart, fderiv_couponChart, crownRise_of_gt hb]
    have hs := couponSlope_pos ((couponDrawing f).legBase ℓ).2
    simp only [det3, mul_one, mul_zero, add_zero]
    cases ℓ.top <;> simp [outward] <;> nlinarith [mul_pos hs hs]
  strand := by
    intro ℓ t ht r u hu h
    have hw := (couponWindow_mem (X := X))
    rw [couponTails_splice_of_le h0 ℓ (by linarith [ht.2]),
      couponDrawing_legPath f ℓ (by linarith [ht.1])] at h
    have hq : ((couponDrawing f).legX ℓ, level ℓ.top - outward ℓ.top * t) ∈ unitSquare := by
      have hx := (couponDrawing f).legX_mem_Ioo ℓ
      refine ⟨⟨hx.1.le, hx.2.le⟩, ?_⟩
      cases ℓ.top <;> simp [level, outward] <;> constructor <;> linarith [ht.1, ht.2, hw.2]
    obtain ⟨ℓ', -, he, hu', hq'⟩ :=
      (couponDrawing f).exists_leg_of_strand_eq_plaque (c := ℓ.coupon) hu hq h
    obtain ⟨hx, hy⟩ := Prod.mk.inj hq'
    have htop : ℓ'.top = ℓ.top := by
      revert hy
      cases ℓ'.top <;> cases ℓ.top <;> simp [level, outward] <;> intro hy <;>
        linarith [ht.1, ht.2, hw.2]
    obtain ⟨c', top', i'⟩ := ℓ'
    obtain ⟨c, top, i⟩ := ℓ
    obtain rfl : c' = c := couponDrawing_coupon_eq f c' c
    obtain rfl : top' = top := htop
    obtain rfl : i' = i := by
      rcases lt_trichotomy i' i with h' | h' | h'
      · exact absurd hx ((couponDrawing f).legX_lt_legX h').ne'
      · exact h'
      · exact absurd hx ((couponDrawing f).legX_lt_legX h').ne
    exact ⟨(congrArg Prod.fst he).symm, by rw [hu', sub_self, abs_zero]; linarith [hw.1]⟩
  other := by
    intro ℓ ℓ' hne t ht t' ht' h
    have h2δ : 2 * δ ≤ couponWindow (X := X) := by linarith [(couponWindow_mem (X := X)).1]
    rw [couponTails_splice h0 h2δ ℓ' ht'.1, couponTails_splice h0 h2δ ℓ ht.1] at h
    have hle : t ≤ (couponTails f).lead ℓ := by
      linarith [ht.2, couponTails_window_le_lead (f := f) ℓ, (couponWindow_mem (X := X)).1]
    exact hne ((couponTails f).cont_inj (couponTails_isSeparated f)
      (couponDrawing_coupon_eq f _ _) ht' ⟨ht.1, hle⟩ h).1.symm
  self := by
    intro ℓ t ht t' ht' h
    have h2δ : 2 * δ ≤ couponWindow (X := X) := by linarith [(couponWindow_mem (X := X)).1]
    rw [couponTails_splice h0 h2δ ℓ (by linarith [ht'.1, (couponWindow_mem (X := X)).1]),
      couponTails_splice h0 h2δ ℓ ht.1] at h
    have hle : t ≤ (couponTails f).lead ℓ := by linarith [ht.2, ht'.1, ht'.2]
    have := ((couponTails f).cont_inj (couponTails_isSeparated f) rfl
      ⟨by linarith [ht'.1, (couponWindow_mem (X := X)).1], ht'.2⟩ ⟨ht.1, hle⟩ h).2
    linarith [ht.2, ht'.1]
  frame := by
    intro ℓ t ht
    have hev : (couponTails f).splice δ ℓ =ᶠ[𝓝 t] (couponDrawing f).legPath ℓ := by
      filter_upwards [Iio_mem_nhds (show t < couponWindow (X := X) by linarith [ht.2])] with s hs
      exact couponTails_splice_of_le h0 ℓ (le_of_lt hs)
    obtain ⟨a, ha, he⟩ := couponTails_spliceFrame_pos (f := f) δ ℓ t
    rw [hev.deriv_eq, couponDrawing_deriv_legPath f ℓ (by linarith [ht.1]), he]
    exact linearIndependent_vertical (v := (a, 0)) (fun h => ha.ne' (congrArg Prod.fst h))
      (by cases ℓ.top <;> simp [outward])
  mem := by
    intro ℓ t ht
    have hw := (couponWindow_mem (X := X))
    have hx := (couponDrawing f).legX_mem_Ioo ℓ
    rw [couponTails_splice_of_le h0 ℓ (by linarith [ht.2]),
      couponDrawing_legPath f ℓ (by linarith [ht.1])]
    refine (couponDrawing f).plaque_mem_openCube ℓ.coupon _ ⟨⟨hx.1.le, hx.2.le⟩, ?_⟩
    cases ℓ.top <;> simp [level, outward] <;> constructor <;> linarith [ht.1, ht.2, hw.2]

/-! ### The cutting -/

variable (f)

/-- The feet lie to the right of the points of the bottom. -/
theorem couponTails_isRightFooted : (couponTails f).IsRightFooted := by
  intro a ha c
  obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
  obtain ⟨i, hi⟩ := (couponDrawing f).graph.exists_legEnd_eq
    ((mem_couponGraph_legs X Y (c := c) (p := Sum.inl j) (e := true) (top := false)).2
      (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩)))
  have h := (couponDrawing_leg f ⟨c, false, i⟩).2
  rw [hi] at h
  have h' : legCurve (Sum.inl j : Leg X Y) 0 =
      leg false ((couponDrawing f).legX ⟨c, false, i⟩) 0 := by
    rw [← h]
    show _ = legCurve ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j))) 0
    rw [Equiv.symm_apply_apply]
  have hx : rowY X j = (couponDrawing f).legX ⟨c, false, i⟩ := (leg_injective h').1
  have h1 := (couponDrawing f).le_getLastD_legPos c
    ((couponDrawing f).legX_mem_legPos ⟨c, false, i⟩)
  have h2 := ((couponDrawing f).getLastD_legPos_mem c).2
  show rowY X j < 0 + (couponDrawing f).tailColumn c - (couponDrawing f).tailGap c
  unfold Diagram.tailColumn Diagram.tailGap
  linarith

/-- The list of the one coupon is in the order of the feet. -/
theorem couponTails_isFootOrder (c : Fin (couponDrawing f).graph.coupons) :
    (couponTails f).IsFootOrder [c] :=
  ⟨fun c' => by
    rw [couponDrawing_coupon_eq f c' c]
    exact List.mem_singleton_self _, List.pairwise_singleton _ _⟩

/-- **The cutting of the drawing of a coupon**, with the splicing width an eighth of the
window. -/
def couponCutting : (couponDrawing f).Cutting where
  tails := couponTails f
  order := [(0 : Fin 1)]
  bottom := (couponTails f).bottom (couponTails_isSeparated f)
  diagram := (couponTails f).cutDiagram (couponTails_isSeparated f)
    (couponTails_isFine (δ := couponWindow (X := X) / 8)
      (by linarith [(couponWindow_mem (X := X)).1])
      (by linarith [(couponWindow_mem (X := X)).1])) _
    (Diagram.TailSystem.bottom_pts (couponTails_isSeparated f))
  isFanClear := couponTails_isFanClear f
  isMonotone := couponTails_isMonotone f
  column_eq := fun _ => rfl
  isRightFooted := couponTails_isRightFooted f
  isFootOrder := couponTails_isFootOrder f _
  isCut :=
    ⟨Diagram.TailSystem.bottom_pts (couponTails_isSeparated f), couponWindow (X := X) / 4,
      fun δ hδ => ⟨_, Diagram.TailSystem.hasStrands_cutDiagram (couponTails_isSeparated f)
        (couponTails_isFine hδ.1 (by linarith [hδ.2])) _
        (Diagram.TailSystem.bottom_pts (couponTails_isSeparated f))⟩,
      couponWindow (X := X) / 8,
      ⟨by linarith [(couponWindow_mem (X := X)).1],
        by linarith [(couponWindow_mem (X := X)).1]⟩,
      Diagram.TailSystem.hasStrands_cutDiagram (couponTails_isSeparated f) _ _ _⟩
  colWord_bottom := (couponTails f).colWord_eq (couponTails_isFootOrder f _)
    (couponTails_isRightFooted f) (Diagram.TailSystem.bottom_pts (couponTails_isSeparated f))

end RibbonDiagramB

end
