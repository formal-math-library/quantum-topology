/-
Near the bases of the coupons the cut ribbons do not depend on the tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.Fine

/-!
# Independence of the tails near the bases

The continuation of a leg starts straight across the base of its coupon, inside the square of
the coupon. Therefore the speed of a leg, the form that measures the crossing of the base and,
for a short time, the continuation, its framing and the spliced curve are the same for all
systems of tails of a diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ τ' : D.TailSystem)

theorem fderiv_chart_legBase (ℓ : D.graph.Leg) :
    fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) = fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) :=
  (τ ℓ.coupon).fderiv_chart_of_mem (D.legBase_mem_unitSquare ℓ)

/-- The normal vector at a leg is the normal vector of the square of the coupon. -/
theorem legNormal_eq (ℓ : D.graph.Leg) :
    τ.legNormal ℓ = chartNormal (D.plaque ℓ.coupon) (D.legBase ℓ) := by
  rw [legNormal, chartNormal, chartNormal, τ.fderiv_chart_legBase]

theorem legNormal_congr (ℓ : D.graph.Leg) : τ.legNormal ℓ = τ'.legNormal ℓ := by
  rw [τ.legNormal_eq, τ'.legNormal_eq]

/-- The speed of a leg does not depend on the tails. -/
theorem legSpeed_congr (ℓ : D.graph.Leg) : τ.legSpeed ℓ = τ'.legSpeed ℓ := by
  unfold legSpeed
  rw [τ.fderiv_chart_legBase, τ'.fderiv_chart_legBase, τ.legNormal_congr τ']

/-- The form that measures the crossing of the base at a leg does not depend on the tails. -/
theorem legForm_congr (ℓ : D.graph.Leg) : τ.legForm ℓ = τ'.legForm ℓ := by
  unfold legForm
  rw [τ.fderiv_chart_legBase, τ'.fderiv_chart_legBase, τ.legNormal_congr τ']

/-- Before the turn size, the plane curve of a leg runs straight across the base. -/
theorem legCurve_of_lt (ℓ : D.graph.Leg) {s : ℝ} (hs : s < (τ ℓ.coupon).turnSize) :
    τ.legCurve ℓ s = (D.legX ℓ, level ℓ.top - outward ℓ.top * s) := by
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have hd := (τ c).turnSize_pos
    have hh := τ.le_turnHeight i
    rw [legCurve_bottom, turnCurve_of_le hd (by linarith)]
    simp [level, outward]
  · have hd := (τ c).turnSize_le
    rw [legCurve_top, shiftCurve_of_le (by linarith)]
    simp [level, outward]

/-- The straight start of the continuation of a leg lies above the lower margin of the square
of the coupon. -/
theorem neg_margin_lt_straight (ℓ : D.graph.Leg) {s : ℝ} (h0 : 0 ≤ s)
    (hs : s < (τ ℓ.coupon).turnSize) :
    -(τ ℓ.coupon).margin < level ℓ.top - outward ℓ.top * s := by
  have hm := (τ ℓ.coupon).margin_pos
  have hd := (τ ℓ.coupon).turnSize_le
  cases h : ℓ.top
  · simp only [level, outward, Bool.false_eq_true, if_false]
    linarith
  · simp only [level, outward, if_true]
    linarith

/-- For a short time the continuation of a leg runs straight across the base in the square of
the coupon. -/
theorem cont_of_lt (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) :
    τ.cont ℓ t =
      D.plaque ℓ.coupon (D.legX ℓ, level ℓ.top - outward ℓ.top * (τ.legSpeed ℓ * t)) := by
  rw [cont, τ.legCurve_of_lt ℓ ht]
  exact (τ ℓ.coupon).chart_eq _
    (τ.neg_margin_lt_straight ℓ (mul_nonneg (τ.legSpeed_pos ℓ).le h0) ht)

theorem contFrame_of_lt (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) :
    τ.contFrame ℓ t = chartNormal (D.plaque ℓ.coupon)
      (D.legX ℓ, level ℓ.top - outward ℓ.top * (τ.legSpeed ℓ * t)) := by
  rw [contFrame, τ.legCurve_of_lt ℓ ht, chartNormal, chartNormal, (τ ℓ.coupon).fderiv_chart
    (τ.neg_margin_lt_straight ℓ (mul_nonneg (τ.legSpeed_pos ℓ).le h0) ht)]

/-- For a short time the continuation of a leg does not depend on the tails. -/
theorem cont_congr (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) : τ.cont ℓ t = τ'.cont ℓ t := by
  have ht' : τ'.legSpeed ℓ * t < (τ' ℓ.coupon).turnSize := by
    rw [← τ.legSpeed_congr τ']
    exact ht
  rw [τ.cont_of_lt ℓ h0 ht, τ'.cont_of_lt ℓ h0 ht', τ.legSpeed_congr τ']

theorem contFrame_congr (ℓ : D.graph.Leg) {t : ℝ} (h0 : 0 ≤ t)
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) : τ.contFrame ℓ t = τ'.contFrame ℓ t := by
  have ht' : τ'.legSpeed ℓ * t < (τ' ℓ.coupon).turnSize := by
    rw [← τ.legSpeed_congr τ']
    exact ht
  rw [τ.contFrame_of_lt ℓ h0 ht, τ'.contFrame_of_lt ℓ h0 ht', τ.legSpeed_congr τ']

variable {δ : ℝ}

/-- For a short time the spliced curve of a leg does not depend on the tails. -/
theorem splice_congr (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) : τ.splice δ ℓ t = τ'.splice δ ℓ t := by
  rcases le_or_gt t δ with h | h
  · rw [τ.splice_of_le hδ ℓ h, τ'.splice_of_le hδ ℓ h]
  · rw [splice, splice, τ.cont_congr τ' ℓ (by linarith) ht]

theorem spliceFrame_congr (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) :
    τ.spliceFrame δ ℓ t = τ'.spliceFrame δ ℓ t := by
  rcases le_or_gt t δ with h | h
  · rw [τ.spliceFrame_of_le hδ ℓ h, τ'.spliceFrame_of_le hδ ℓ h]
  · rw [spliceFrame, spliceFrame, τ.contFrame_congr τ' ℓ (by linarith) ht]

theorem deriv_splice_congr (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ}
    (ht : τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize) :
    deriv (τ.splice δ ℓ) t = deriv (τ'.splice δ ℓ) t := by
  have hopen : IsOpen {t : ℝ | τ.legSpeed ℓ * t < (τ ℓ.coupon).turnSize} :=
    isOpen_lt (by fun_prop) continuous_const
  have : τ.splice δ ℓ =ᶠ[𝓝 t] τ'.splice δ ℓ := by
    filter_upwards [hopen.mem_nhds ht] with t' ht'
    exact τ.splice_congr τ' hδ ℓ ht'
  exact this.deriv_eq

/-- The time for which the continuation of a leg runs straight is less than the time that it
takes to reach the bottom face. -/
theorem turnSize_div_lt_lead (ℓ : D.graph.Leg) :
    (τ ℓ.coupon).turnSize / τ.legSpeed ℓ < τ.lead ℓ := by
  have hd := (τ ℓ.coupon).turnSize_pos
  have hd' := (τ ℓ.coupon).turnSize_le
  have hdep := (τ ℓ.coupon).depth_pos
  refine div_lt_div_of_pos_right ?_ (τ.legSpeed_pos ℓ)
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have hh := τ.le_turnHeight i
    simp only [legTime, Bool.false_eq_true, if_false]
    linarith
  · simp only [legTime, if_true]
    linarith

end TailSystem

end Diagram

end RibbonGraphB

end
