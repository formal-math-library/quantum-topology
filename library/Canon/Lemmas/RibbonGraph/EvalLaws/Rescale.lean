/-
Ribbons of a diagram run at prescribed speeds near their ends.
-/
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram
import Canon.Lemmas.RibbonGraph.Tail.Transfer

/-!
# Ribbons run at prescribed speeds near their ends

The ribbons of a ribbon diagram can be parametrised anew so that near each of its two ends a
ribbon is the old ribbon run at a prescribed constant rate, between `0` and `1`. The new
parametrisation is the old one after a change of parameter that is linear near `0` and near `1`
and is defined on the whole line, so that the prolongations of the ribbons beyond their ends
are run at the same rates.

* `RibbonGraphB.rescaleParam`: the change of parameter with the rates `a` and `b` at the two
  ends.
* `RibbonGraphB.Diagram.rescale`: the ribbons of a diagram run at given rates near their ends,
  as new parametrisations of the diagram.
* `RibbonGraphB.Diagram.legPath_rescale`, `legFramePath_rescale`: the ribbon of a leg of the
  new diagram, in the time after it has reached the coupon, is the ribbon of the leg in the
  time stretched by the rate of its end.
* `RibbonGraphB.Diagram.rescaleTails`: a system of tails of the diagram as a system of tails of
  the new diagram, with `legSpeed_rescaleTails`, `cont_rescaleTails`, `lead_rescaleTails`,
  `splice_rescaleTails` for its continuations and spliced curves, the same feet
  (`feet_rescaleTails`), and `isClear_rescaleTails`, `isFanClear_rescaleTails`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### The change of parameter -/

/-- The change of parameter of `[0, 1]` that runs at the rate `a` near `0` and at the rate `b`
near `1`. -/
def rescaleParam (a b s : ℝ) : ℝ :=
  a * s + smoothStep (1 / 3) (2 / 3) s * (1 - b * (1 - s) - a * s)

/-- The change of parameter is smooth. -/
theorem contDiff_rescaleParam (a b : ℝ) : ContDiff ℝ ∞ (rescaleParam a b) :=
  (contDiff_const.mul contDiff_id).add ((contDiff_smoothStep _ _).mul
    ((contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))).sub
      (contDiff_const.mul contDiff_id)))

/-- Up to the parameter `1 / 3` the change of parameter runs at the rate `a` from `0`. -/
theorem rescaleParam_of_le {a b s : ℝ} (hs : s ≤ 1 / 3) : rescaleParam a b s = a * s := by
  rw [rescaleParam, smoothStep_of_le (by norm_num) hs, zero_mul, add_zero]

/-- From the parameter `2 / 3` on the change of parameter runs at the rate `b` to `1`. -/
theorem rescaleParam_of_ge {a b s : ℝ} (hs : 2 / 3 ≤ s) :
    rescaleParam a b s = 1 - b * (1 - s) := by
  rw [rescaleParam, smoothStep_of_ge (by norm_num) hs, one_mul]
  ring

/-- The change of parameter fixes `0`. -/
@[simp]
theorem rescaleParam_zero (a b : ℝ) : rescaleParam a b 0 = 0 := by
  rw [rescaleParam_of_le (by norm_num), mul_zero]

/-- The change of parameter fixes `1`. -/
@[simp]
theorem rescaleParam_one (a b : ℝ) : rescaleParam a b 1 = 1 := by
  rw [rescaleParam_of_ge (by norm_num)]
  ring

/-- The change of parameter fixes the two ends. -/
theorem rescaleParam_level (a b : ℝ) (e : Bool) : rescaleParam a b (level e) = level e := by
  cases e
  · exact rescaleParam_zero a b
  · exact rescaleParam_one a b

/-- With the rate `1` at both ends the parameter is not changed. -/
@[simp]
theorem rescaleParam_one_one (s : ℝ) : rescaleParam 1 1 s = s := by
  unfold rescaleParam
  ring

/-- **The change of parameter near an end**: at the time `t` after an end, up to `1 / 3` before
or after it, the new parameter is at the time stretched by the rate of that end. -/
theorem rescaleParam_level_add (a b : ℝ) (e : Bool) {t : ℝ} (ht : |t| ≤ 1 / 3) :
    rescaleParam a b (level e + outward e * t) =
      level e + outward e * ((if e then b else a) * t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  cases e
  · simp only [level, outward, Bool.false_eq_true, if_false]
    rw [rescaleParam_of_le (by linarith)]
    ring
  · simp only [level, outward, if_true]
    rw [rescaleParam_of_ge (by linarith)]
    ring

/-- The derivative of the change of parameter. -/
theorem hasDerivAt_rescaleParam (a b s : ℝ) :
    HasDerivAt (rescaleParam a b)
      (a + (deriv (smoothStep (1 / 3) (2 / 3)) s * (1 - b * (1 - s) - a * s) +
        smoothStep (1 / 3) (2 / 3) s * (b - a))) s := by
  have hσ : HasDerivAt (smoothStep (1 / 3) (2 / 3)) (deriv (smoothStep (1 / 3) (2 / 3)) s) s :=
    ((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt
  have ha : HasDerivAt (fun s : ℝ => a * s) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hg : HasDerivAt (fun s : ℝ => 1 - b * (1 - s) - a * s) (b - a) s := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - b * (1 - s)) b s := by
      simpa using (((hasDerivAt_id s).const_sub 1).const_mul b).const_sub 1
    exact h1.sub ha
  exact ha.add (hσ.mul hg)

/-- For rates between `0` and `1` the change of parameter has positive derivative. -/
theorem deriv_rescaleParam_pos {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (s : ℝ) : 0 < deriv (rescaleParam a b) s := by
  rw [(hasDerivAt_rescaleParam a b s).deriv]
  have hσ0 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have hσ1 := smoothStep_le_one (1 / 3) (2 / 3) s
  have h1 : 0 ≤ deriv (smoothStep (1 / 3) (2 / 3)) s * (1 - b * (1 - s) - a * s) := by
    rcases lt_or_ge s (1 / 3) with h | h
    · rw [deriv_smoothStep_of_lt (by norm_num) h, zero_mul]
    · rcases lt_or_ge (2 / 3) s with h' | h'
      · rw [deriv_smoothStep_of_gt (by norm_num) h', zero_mul]
      · refine mul_nonneg (deriv_smoothStep_nonneg (by norm_num) s) ?_
        nlinarith [mul_nonneg (sub_nonneg.2 hb1) (show (0 : ℝ) ≤ 1 - s by linarith),
          mul_nonneg (sub_nonneg.2 ha1) (show (0 : ℝ) ≤ s by linarith)]
  have h2 : 0 < a + smoothStep (1 / 3) (2 / 3) s * (b - a) := by
    rcases le_total a b with hab | hab
    · nlinarith [mul_nonneg hσ0 (sub_nonneg.2 hab)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hσ1) (sub_nonneg.2 hab)]
  linarith

/-- For rates between `0` and `1` the change of parameter is increasing. -/
theorem strictMono_rescaleParam {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    (hb1 : b ≤ 1) : StrictMono (rescaleParam a b) :=
  strictMono_of_deriv_pos (deriv_rescaleParam_pos ha ha1 hb hb1)

/-- For rates between `0` and `1` the change of parameter is a bijection of `[0, 1]`. -/
theorem bijOn_rescaleParam {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    BijOn (rescaleParam a b) (Icc 0 1) (Icc 0 1) := by
  have hm := strictMono_rescaleParam ha ha1 hb hb1
  refine ⟨fun s hs => ?_, hm.injective.injOn, ?_⟩
  · exact ⟨by simpa using hm.monotone hs.1, by simpa using hm.monotone hs.2⟩
  · have h := intermediate_value_Icc (zero_le_one' ℝ)
      (contDiff_rescaleParam a b).continuous.continuousOn
    rwa [rescaleParam_zero, rescaleParam_one] at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B)

/-! ### The diagram with its ribbons run at given rates near their ends -/

/-- **The ribbons of a diagram run at given rates near their ends.** For rates `k b` between
`0` and `1` at the bases `b` of the ribbons, equal to `1` on the annuli, every ribbon is
parametrised anew, on the whole line, by the change of parameter with the rates of its two
bases. -/
def rescale (k : Fin D.graph.ribbons × Bool → ℝ) (hk0 : ∀ b, 0 < k b) (hk1 : ∀ b, k b ≤ 1)
    (hka : ∀ r, D.graph.annular r = true → ∀ e, k (r, e) = 1) : D.Reparam where
  strand r s := D.strand r (rescaleParam (k (r, false)) (k (r, true)) s)
  framing r s := D.framing r (rescaleParam (k (r, false)) (k (r, true)) s)
  φ r := rescaleParam (k (r, false)) (k (r, true))
  strand_contDiff r := (D.strand_contDiff r).comp (contDiff_rescaleParam _ _)
  framing_contDiff r := (D.framing_contDiff r).comp (contDiff_rescaleParam _ _)
  bijOn r := bijOn_rescaleParam (hk0 _) (hk1 _) (hk0 _) (hk1 _)
  φ_zero r := rescaleParam_zero _ _
  φ_one r := rescaleParam_one _ _
  strand_eq r s _ := rfl
  framing_eq r s _ := rfl
  deriv_eq r s _ := by
    refine ⟨deriv (rescaleParam (k (r, false)) (k (r, true))) s,
      deriv_rescaleParam_pos (hk0 _) (hk1 _) (hk0 _) (hk1 _) s, ?_⟩
    have h1 : HasDerivAt (D.strand r)
        (deriv (D.strand r) (rescaleParam (k (r, false)) (k (r, true)) s))
        (rescaleParam (k (r, false)) (k (r, true)) s) :=
      ((D.strand_contDiff r).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (rescaleParam (k (r, false)) (k (r, true)))
        (deriv (rescaleParam (k (r, false)) (k (r, true))) s) s :=
      ((contDiff_rescaleParam _ _).differentiable (by simp) s).hasDerivAt
    exact (h1.scomp s h2).deriv
  periodic r hr := by
    have h1 : (fun s => D.strand r (rescaleParam (k (r, false)) (k (r, true)) s)) =
        D.strand r := by
      funext s
      rw [hka r hr, hka r hr, rescaleParam_one_one]
    have h2 : (fun s => D.framing r (rescaleParam (k (r, false)) (k (r, true)) s)) =
        D.framing r := by
      funext s
      rw [hka r hr, hka r hr, rescaleParam_one_one]
    rw [h1, h2]
    exact D.annular_periodic r hr
  vertical b _ top p v h := by
    obtain ⟨h1, h2, h3⟩ := h
    have hm := bijOn_rescaleParam (hk0 (b.1, false)) (hk1 (b.1, false)) (hk0 (b.1, true))
      (hk1 (b.1, true))
    have ht : Tendsto (rescaleParam (k (b.1, false)) (k (b.1, true)))
        (𝓝[Icc (0 : ℝ) 1] (level b.2)) (𝓝[Icc (0 : ℝ) 1] (level b.2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := ((contDiff_rescaleParam (k (b.1, false)) (k (b.1, true))).continuous.continuousAt
          (x := level b.2)).tendsto
        rw [rescaleParam_level] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu using hm.mapsTo hu
    refine ⟨by simp only [rescaleParam_level]; exact h1,
      by simp only [rescaleParam_level]; exact h2, ?_⟩
    filter_upwards [ht.eventually h3] with u hu
    simp only [rescaleParam_level]
    exact hu

variable (k : Fin D.graph.ribbons × Bool → ℝ) (hk0 : ∀ b, 0 < k b) (hk1 : ∀ b, k b ≤ 1)
  (hka : ∀ r, D.graph.annular r = true → ∀ e, k (r, e) = 1)

/-- The ribbons of the new diagram through the ribbons of the diagram. -/
theorem strand_rescale (r : Fin D.graph.ribbons) (s : ℝ) :
    (D.rescale k hk0 hk1 hka).diagram.strand r s =
      D.strand r (rescaleParam (k (r, false)) (k (r, true)) s) :=
  rfl

/-- The framings of the new diagram through the framings of the diagram. -/
theorem framing_rescale (r : Fin D.graph.ribbons) (s : ℝ) :
    (D.rescale k hk0 hk1 hka).diagram.framing r s =
      D.framing r (rescaleParam (k (r, false)) (k (r, true)) s) :=
  rfl

/-- A ribbon with the rate `1` at both ends is not changed. -/
theorem strand_rescale_of_eq_one {r : Fin D.graph.ribbons} (h : ∀ e, k (r, e) = 1) :
    (D.rescale k hk0 hk1 hka).diagram.strand r = D.strand r := by
  funext s
  rw [strand_rescale, h, h, rescaleParam_one_one]

/-- **The ribbon of a leg of the new diagram**, in the time after it has reached the coupon, up
to `1 / 3` before or after: the ribbon of the leg in the time stretched by the rate of its
base. -/
theorem legPath_rescale (ℓ : D.graph.Leg) {t : ℝ} (ht : |t| ≤ 1 / 3) :
    (D.rescale k hk0 hk1 hka).diagram.legPath ℓ t =
      D.legPath ℓ (k (D.graph.legEnd ℓ) * t) := by
  show D.strand (D.graph.legEnd ℓ).1 (rescaleParam (k ((D.graph.legEnd ℓ).1, false))
    (k ((D.graph.legEnd ℓ).1, true))
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)) = _
  rw [rescaleParam_level_add _ _ _ ht]
  unfold legPath
  congr 4
  cases h : (D.graph.legEnd ℓ).2
  · rw [if_neg (by simp), ← h]
  · rw [if_pos rfl, ← h]

/-- The framing of the ribbon of a leg of the new diagram, in the time after it has reached
the coupon. -/
theorem legFramePath_rescale (ℓ : D.graph.Leg) {t : ℝ} (ht : |t| ≤ 1 / 3) :
    (D.rescale k hk0 hk1 hka).diagram.legFramePath ℓ t =
      D.legFramePath ℓ (k (D.graph.legEnd ℓ) * t) := by
  show D.framing (D.graph.legEnd ℓ).1 (rescaleParam (k ((D.graph.legEnd ℓ).1, false))
    (k ((D.graph.legEnd ℓ).1, true))
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)) = _
  rw [rescaleParam_level_add _ _ _ ht]
  unfold legFramePath
  congr 4
  cases h : (D.graph.legEnd ℓ).2
  · rw [if_neg (by simp), ← h]
  · rw [if_pos rfl, ← h]

/-- The ribbons are attached to the coupons of the new diagram at the same positions. -/
theorem legPos_rescale (c : Fin D.graph.coupons) (top : Bool) :
    (D.rescale k hk0 hk1 hka).diagram.legPos c top = D.legPos c top := by
  refine legPos_congr (D' := (D.rescale k hk0 hk1 hka).diagram) (D := D) (c' := c) (c := c) rfl
    rfl fun i => ?_
  have h := D.legPath_rescale k hk0 hk1 hka ⟨c, top, i⟩ (t := 0) (by norm_num)
  rw [mul_zero] at h
  exact h

/-- The column from which the band of a coupon hangs is the same for the new diagram. -/
theorem tailColumn_rescale (c : Fin D.graph.coupons) :
    (D.rescale k hk0 hk1 hka).diagram.tailColumn c = D.tailColumn c := by
  unfold tailColumn
  rw [D.legPos_rescale]

/-! ### The tails of the new diagram -/

/-- A system of tails of a diagram, as a system of tails of the diagram with its ribbons run
at given rates near their ends. -/
def rescaleTails (τ : D.TailSystem) : (D.rescale k hk0 hk1 hka).diagram.TailSystem :=
  fun c => (τ c).transfer (D' := (D.rescale k hk0 hk1 hka).diagram) c rfl
    (D.legPos_rescale k hk0 hk1 hka c false)

variable (τ : D.TailSystem)

/-- Every leg of the new diagram is a copy of itself as a leg of the diagram. -/
theorem isCopyAt_rescaleTails (ℓ : D.graph.Leg) :
    (D.rescaleTails k hk0 hk1 hka τ).IsCopyAt τ ℓ ℓ :=
  ⟨rfl, rfl, fun b => D.legPos_rescale k hk0 hk1 hka ℓ.coupon b, rfl, rfl, rfl, rfl⟩

/-- The velocity with which the ribbon of a leg of the new diagram reaches the coupon. -/
theorem deriv_legPath_rescale (ℓ : D.graph.Leg) :
    deriv ((D.rescale k hk0 hk1 hka).diagram.legPath ℓ) 0 =
      k (D.graph.legEnd ℓ) • deriv (D.legPath ℓ) 0 :=
  TailSystem.IsCopyAt.deriv_legPath (D' := (D.rescale k hk0 hk1 hka).diagram) (D := D)
    (ε := 1 / 3) (by norm_num) fun _ ht => D.legPath_rescale k hk0 hk1 hka ℓ ht.le

/-- The speed of a leg of the new diagram: its speed in the diagram times the rate of its
base. -/
theorem legSpeed_rescaleTails (ℓ : D.graph.Leg) :
    (D.rescaleTails k hk0 hk1 hka τ).legSpeed ℓ = k (D.graph.legEnd ℓ) * τ.legSpeed ℓ :=
  (D.isCopyAt_rescaleTails k hk0 hk1 hka τ ℓ).legSpeed (D.deriv_legPath_rescale k hk0 hk1 hka ℓ)

/-- The continuation of a leg of the new diagram: its continuation in the diagram, in the time
stretched by the rate of its base. -/
theorem cont_rescaleTails (ℓ : D.graph.Leg) (t : ℝ) :
    (D.rescaleTails k hk0 hk1 hka τ).cont ℓ t = τ.cont ℓ (k (D.graph.legEnd ℓ) * t) :=
  (D.isCopyAt_rescaleTails k hk0 hk1 hka τ ℓ).cont (D.deriv_legPath_rescale k hk0 hk1 hka ℓ) t

/-- The time that the continuation of a leg of the new diagram takes to reach the bottom
face. -/
theorem lead_rescaleTails (ℓ : D.graph.Leg) :
    (D.rescaleTails k hk0 hk1 hka τ).lead ℓ = τ.lead ℓ / k (D.graph.legEnd ℓ) :=
  (D.isCopyAt_rescaleTails k hk0 hk1 hka τ ℓ).lead (D.deriv_legPath_rescale k hk0 hk1 hka ℓ)

/-- **The spliced curve of a leg of the new diagram**, for a splicing width below `1 / 6` and
from the time `-1 / 3` on: its spliced curve in the diagram with the width and the time
stretched by the rate of its base. -/
theorem splice_rescaleTails (ℓ : D.graph.Leg) {δ t : ℝ} (hδ : 0 < δ) (h2 : 2 * δ < 1 / 3)
    (ht : -(1 / 3) < t) :
    (D.rescaleTails k hk0 hk1 hka τ).splice δ ℓ t =
      τ.splice (k (D.graph.legEnd ℓ) * δ) ℓ (k (D.graph.legEnd ℓ) * t) :=
  (D.isCopyAt_rescaleTails k hk0 hk1 hka τ ℓ).splice (hk0 _) (by norm_num)
    (fun _ ht => D.legPath_rescale k hk0 hk1 hka ℓ ht.le) hδ h2 ht

/-- The framing of the spliced curve of a leg of the new diagram. -/
theorem spliceFrame_rescaleTails (ℓ : D.graph.Leg) {δ t : ℝ} (hδ : 0 < δ)
    (h2 : 2 * δ < 1 / 3) (ht : -(1 / 3) < t) :
    (D.rescaleTails k hk0 hk1 hka τ).spliceFrame δ ℓ t =
      τ.spliceFrame (k (D.graph.legEnd ℓ) * δ) ℓ (k (D.graph.legEnd ℓ) * t) :=
  (D.isCopyAt_rescaleTails k hk0 hk1 hka τ ℓ).spliceFrame (hk0 _) (by norm_num)
    (fun _ ht => D.legPath_rescale k hk0 hk1 hka ℓ ht.le)
    (fun _ ht => D.legFramePath_rescale k hk0 hk1 hka ℓ ht.le) hδ h2 ht

/-- The plane curves of the continuations of the legs of a coupon are the same. -/
theorem core_rescaleTails (c : Fin D.graph.coupons) :
    (D.rescaleTails k hk0 hk1 hka τ).core c = τ.core c :=
  TailSystem.core_eq_of_isCopyAt (fun b => D.legPos_rescale k hk0 hk1 hka c b) rfl rfl rfl rfl

/-- The fan of a coupon is the same. -/
theorem fan_rescaleTails (c : Fin D.graph.coupons) :
    (D.rescaleTails k hk0 hk1 hka τ).fan c = τ.fan c :=
  TailSystem.fan_eq_of_isCopyAt (fun b => D.legPos_rescale k hk0 hk1 hka c b) rfl rfl rfl rfl

/-- The foot of a leg is the same. -/
theorem foot_rescaleTails (ℓ : D.graph.Leg) :
    (D.rescaleTails k hk0 hk1 hka τ).foot ℓ = τ.foot ℓ :=
  (D.isCopyAt_rescaleTails k hk0 hk1 hka τ ℓ).foot rfl rfl rfl

/-- The feet of the tails are the same. -/
theorem feet_rescaleTails : (D.rescaleTails k hk0 hk1 hka τ).feet = τ.feet := by
  unfold TailSystem.feet
  exact congrArg range (funext (D.foot_rescaleTails k hk0 hk1 hka τ))

/-! ### The cut ribbons of the new diagram -/

/-- A base is attached to a coupon of the new diagram exactly if it is attached to a coupon of
the diagram. -/
theorem endOn_rescaleTails (b : Fin D.graph.ribbons × Bool) :
    (D.rescaleTails k hk0 hk1 hka τ).endOn b = τ.endOn b := by
  cases h : D.graph.legOf b with
  | none =>
    rw [τ.endOn_of_none h]
    exact TailSystem.endOn_of_none (D.rescaleTails k hk0 hk1 hka τ) h
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [τ.endOn_legEnd]
    exact TailSystem.endOn_legEnd (D.rescaleTails k hk0 hk1 hka τ) ℓ

/-- The time by which a ribbon of the new diagram is prolonged beyond a base. -/
theorem endLead_rescaleTails (b : Fin D.graph.ribbons × Bool) :
    (D.rescaleTails k hk0 hk1 hka τ).endLead b = τ.endLead b / k b := by
  cases h : D.graph.legOf b with
  | none =>
    rw [τ.endLead_of_none h, zero_div]
    exact TailSystem.endLead_of_none (D.rescaleTails k hk0 hk1 hka τ) h
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [τ.endLead_legEnd, ← D.lead_rescaleTails k hk0 hk1 hka τ ℓ]
    exact TailSystem.endLead_legEnd (D.rescaleTails k hk0 hk1 hka τ) ℓ

/-- The continuation of a ribbon of the new diagram beyond a base. -/
theorem endCont_rescaleTails (b : Fin D.graph.ribbons × Bool) (t : ℝ) :
    (D.rescaleTails k hk0 hk1 hka τ).endCont b t = τ.endCont b (k b * t) := by
  cases h : D.graph.legOf b with
  | none =>
    have h1 : τ.endCont b = fun _ => 0 := by simp [TailSystem.endCont, h]
    have h2 : (D.rescaleTails k hk0 hk1 hka τ).endCont b = fun _ => 0 := by
      unfold TailSystem.endCont
      rw [show (D.rescale k hk0 hk1 hka).diagram.graph.legOf b = none from h]
    rw [h1, h2]
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [τ.endCont_legEnd, ← D.cont_rescaleTails k hk0 hk1 hka τ ℓ]
    exact congrFun (TailSystem.endCont_legEnd (D.rescaleTails k hk0 hk1 hka τ) ℓ) t

/-- **A cut ribbon with the rate `1` at both ends is not changed.** -/
theorem cutStrand_rescaleTails_of_eq_one {r : Fin D.graph.ribbons} (h : ∀ e, k (r, e) = 1)
    (δ : ℝ) : (D.rescaleTails k hk0 hk1 hka τ).cutStrand δ r = τ.cutStrand δ r := by
  have e1 : ∀ e, (D.rescaleTails k hk0 hk1 hka τ).endOn (r, e) = τ.endOn (r, e) := fun e =>
    D.endOn_rescaleTails k hk0 hk1 hka τ (r, e)
  have e2 : ∀ e t, (D.rescaleTails k hk0 hk1 hka τ).endCont (r, e) t = τ.endCont (r, e) t :=
    fun e t => by
      have h1 := D.endCont_rescaleTails k hk0 hk1 hka τ (r, e) t
      rw [h, one_mul] at h1
      exact h1
  have e3 : ∀ e, (D.rescaleTails k hk0 hk1 hka τ).endLead (r, e) = τ.endLead (r, e) :=
    fun e => by
      have h1 := D.endLead_rescaleTails k hk0 hk1 hka τ (r, e)
      rw [h, div_one] at h1
      exact h1
  have e4 : ∀ u, (D.rescale k hk0 hk1 hka).diagram.strand r u = D.strand r u := fun u =>
    congrFun (D.strand_rescale_of_eq_one k hk0 hk1 hka h) u
  funext s
  unfold TailSystem.cutStrand TailSystem.cutParam TailSystem.cutPath
  simp only [e1, e2, e3, e4]

variable {τ}

/-- A clear system of tails is clear as a system of tails of the new diagram. -/
theorem isClear_rescaleTails (h : τ.IsClear) : (D.rescaleTails k hk0 hk1 hka τ).IsClear where
  strand_notMem c r _ hs :=
    h.strand_notMem c r _ (((D.rescale k hk0 hk1 hka).bijOn r).mapsTo hs)
  disjoint c c' hc := (h.disjoint c c' hc).mono_right
    (image_mono (D.core_rescaleTails k hk0 hk1 hka τ c').le)
  injOn c := (h.injOn c).mono
    (union_subset_union_left _ (D.core_rescaleTails k hk0 hk1 hka τ c).le)

/-- A system of tails that is clear for all narrower bands is so as a system of tails of the
new diagram. -/
theorem isFanClear_rescaleTails (h : τ.IsFanClear) :
    (D.rescaleTails k hk0 hk1 hka τ).IsFanClear where
  strand_notMem c r _ hs :=
    h.strand_notMem c r _ (((D.rescale k hk0 hk1 hka).bijOn r).mapsTo hs)
  disjoint c c' hc := (h.disjoint c c' hc).mono_right
    (image_mono (D.fan_rescaleTails k hk0 hk1 hka τ c').le)
  injOn c := (h.injOn c).mono
    (union_subset_union_left _ (D.fan_rescaleTails k hk0 hk1 hka τ c).le)

end Diagram

end RibbonGraphB

end
