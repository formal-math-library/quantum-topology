/-
The ribbons of a cut diagram near the ends of the ribbons of the diagram.
-/
import Canon.Lemmas.RibbonGraph.Tail.Cont

/-!
# Splicing a ribbon with the continuation of a leg

The ribbon of a cut diagram is described, near a base of a ribbon that is attached at a leg, in
the time `t` after the ribbon has reached the coupon: up to the time `δ` it is the ribbon of the
diagram (prolonged beyond its end), from the time `2 * δ` on it is the continuation of the leg,
and between these times it passes from one to the other.

* `RibbonGraphB.Diagram.legPath`, `legFramePath`: the ribbon of a leg and its framing in that
  time.
* `RibbonGraphB.Diagram.TailSystem.splice`, `spliceFrame`: the spliced curve and its framing.
* `RibbonGraphB.Diagram.TailSystem.cutPath_eq_splice`, `cutPath_cases`: every point of a ribbon
  of the cut diagram is a point of a ribbon of the diagram or a point of a spliced curve after
  the time `0`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B)

/-- The ribbon of a leg in the time after it has reached the coupon: negative times are on the
ribbon, positive times on its prolongation beyond the end. -/
def legPath (ℓ : D.graph.Leg) (t : ℝ) : ℝ × ℝ × ℝ :=
  D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)

/-- The framing of the ribbon of a leg in the time after it has reached the coupon. -/
def legFramePath (ℓ : D.graph.Leg) (t : ℝ) : ℝ × ℝ × ℝ :=
  D.framing (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)

theorem contDiff_legPath (ℓ : D.graph.Leg) : ContDiff ℝ ∞ (D.legPath ℓ) :=
  (D.strand_contDiff _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem contDiff_legFramePath (ℓ : D.graph.Leg) : ContDiff ℝ ∞ (D.legFramePath ℓ) :=
  (D.framing_contDiff _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem legPath_zero (ℓ : D.graph.Leg) :
    D.legPath ℓ 0 = D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) := by
  rw [legPath, mul_zero, add_zero]

/-- The velocity of the ribbon of a leg in the time after it has reached the coupon. -/
theorem hasDerivAt_legPath (ℓ : D.graph.Leg) (t : ℝ) :
    HasDerivAt (D.legPath ℓ) (outward (D.graph.legEnd ℓ).2 •
      deriv (D.strand (D.graph.legEnd ℓ).1)
        (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)) t := by
  have h1 : HasDerivAt (D.strand (D.graph.legEnd ℓ).1) (deriv (D.strand (D.graph.legEnd ℓ).1)
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t))
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :=
    ((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t)
      (outward (D.graph.legEnd ℓ).2) t := by
    simpa using ((hasDerivAt_id t).const_mul (outward (D.graph.legEnd ℓ).2)).const_add
      (level (D.graph.legEnd ℓ).2)
  exact h1.scomp t h2

namespace TailSystem

variable {D} (τ : D.TailSystem)

/-- The ribbon of a leg spliced with the continuation of the leg, with the splicing width `δ`,
in the time after the ribbon has reached the coupon. -/
def splice (δ : ℝ) (ℓ : D.graph.Leg) (t : ℝ) : ℝ × ℝ × ℝ :=
  D.legPath ℓ t + smoothStep δ (2 * δ) t • (τ.cont ℓ t - D.legPath ℓ t)

/-- The framing of the ribbon of a leg spliced with the continuation of the leg. -/
def spliceFrame (δ : ℝ) (ℓ : D.graph.Leg) (t : ℝ) : ℝ × ℝ × ℝ :=
  D.legFramePath ℓ t + smoothStep δ (2 * δ) t • (τ.contFrame ℓ t - D.legFramePath ℓ t)

theorem contDiff_splice (δ : ℝ) (ℓ : D.graph.Leg) : ContDiff ℝ ∞ (τ.splice δ ℓ) :=
  (D.contDiff_legPath ℓ).add
    ((contDiff_smoothStep _ _).smul ((τ.contDiff_cont ℓ).sub (D.contDiff_legPath ℓ)))

variable {δ : ℝ}

theorem splice_of_le (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : t ≤ δ) :
    τ.splice δ ℓ t = D.legPath ℓ t := by
  rw [splice, smoothStep_of_le (by linarith) ht, zero_smul, add_zero]

theorem splice_of_ge (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : 2 * δ ≤ t) :
    τ.splice δ ℓ t = τ.cont ℓ t := by
  rw [splice, smoothStep_of_ge (by linarith) ht, one_smul, add_sub_cancel]

theorem spliceFrame_of_le (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : t ≤ δ) :
    τ.spliceFrame δ ℓ t = D.legFramePath ℓ t := by
  rw [spliceFrame, smoothStep_of_le (by linarith) ht, zero_smul, add_zero]

theorem spliceFrame_of_ge (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : 2 * δ ≤ t) :
    τ.spliceFrame δ ℓ t = τ.contFrame ℓ t := by
  rw [spliceFrame, smoothStep_of_ge (by linarith) ht, one_smul, add_sub_cancel]

/-- Before the time `δ` the velocity of the spliced curve is that of the ribbon. -/
theorem deriv_splice_of_lt (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : t < δ) :
    deriv (τ.splice δ ℓ) t = deriv (D.legPath ℓ) t := by
  have : τ.splice δ ℓ =ᶠ[nhds t] D.legPath ℓ := by
    filter_upwards [Iio_mem_nhds ht] with t' ht'
    exact τ.splice_of_le hδ ℓ (mem_Iio.1 ht').le
  exact this.deriv_eq

/-- After the time `2 * δ` the velocity of the spliced curve is that of the continuation. -/
theorem deriv_splice_of_gt (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : 2 * δ < t) :
    deriv (τ.splice δ ℓ) t = deriv (τ.cont ℓ) t := by
  have : τ.splice δ ℓ =ᶠ[nhds t] τ.cont ℓ := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    exact τ.splice_of_ge hδ ℓ (mem_Ioi.1 ht').le
  exact this.deriv_eq

/-! ### The cut ribbons through the spliced curves -/

theorem endOn_legEnd (ℓ : D.graph.Leg) : τ.endOn (D.graph.legEnd ℓ) = 1 := by
  simp [endOn, D.graph.legOf_legEnd]

theorem endCont_legEnd (ℓ : D.graph.Leg) : τ.endCont (D.graph.legEnd ℓ) = τ.cont ℓ := by
  simp [endCont, D.graph.legOf_legEnd]

theorem endFrame_legEnd (ℓ : D.graph.Leg) : τ.endFrame (D.graph.legEnd ℓ) = τ.contFrame ℓ := by
  simp [endFrame, D.graph.legOf_legEnd]

theorem endLead_legEnd (ℓ : D.graph.Leg) : τ.endLead (D.graph.legEnd ℓ) = τ.lead ℓ := by
  simp [endLead, D.graph.legOf_legEnd]

theorem endOn_of_none {b : Fin D.graph.ribbons × Bool} (h : D.graph.legOf b = none) :
    τ.endOn b = 0 := by
  simp [endOn, h]

theorem endLead_of_none {b : Fin D.graph.ribbons × Bool} (h : D.graph.legOf b = none) :
    τ.endLead b = 0 := by
  simp [endLead, h]

theorem endLead_nonneg (b : Fin D.graph.ribbons × Bool) : 0 ≤ τ.endLead b := by
  cases h : D.graph.legOf b with
  | none => rw [τ.endLead_of_none h]
  | some ℓ =>
    rw [← (D.graph.legOf_eq_some_iff.1 h), τ.endLead_legEnd]
    exact (τ.lead_pos ℓ).le

/-- Between the times `-δ` and `1 + δ` a ribbon of the cut diagram is the ribbon of the
diagram. -/
theorem cutPath_eq_strand (hδ : 0 < δ) (r : Fin D.graph.ribbons) {u : ℝ} (h0 : -δ ≤ u)
    (h1 : u ≤ 1 + δ) : τ.cutPath δ r u = D.strand r u := by
  rw [cutPath, smoothStep_of_le (by linarith) (by linarith),
    smoothStep_of_le (by linarith) (by linarith)]
  simp

theorem cutFramePath_eq_framing (hδ : 0 < δ) (r : Fin D.graph.ribbons) {u : ℝ} (h0 : -δ ≤ u)
    (h1 : u ≤ 1 + δ) : τ.cutFramePath δ r u = D.framing r u := by
  rw [cutFramePath, smoothStep_of_le (by linarith) (by linarith),
    smoothStep_of_le (by linarith) (by linarith)]
  simp

/-- Near a base attached at a leg, a ribbon of the cut diagram is the spliced curve of the
leg. -/
theorem cutPath_eq_splice (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : -1 ≤ t) :
    τ.cutPath δ (D.graph.legEnd ℓ).1
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) = τ.splice δ ℓ t := by
  have hb : ∀ e, (D.graph.legEnd ℓ).2 = e → D.graph.legEnd ℓ = ((D.graph.legEnd ℓ).1, e) := by
    rintro e rfl
    rfl
  rw [cutPath, splice, legPath]
  cases he : (D.graph.legEnd ℓ).2
  · have hb' := hb false he
    rw [← hb', τ.endOn_legEnd, τ.endCont_legEnd]
    simp only [level, outward, Bool.false_eq_true, if_false]
    rw [smoothStep_of_le (by linarith) (show 0 + -1 * t - 1 ≤ δ by linarith)]
    simp only [mul_zero, zero_smul, add_zero, zero_add, neg_mul, one_mul, neg_neg]
  · have hb' := hb true he
    rw [← hb', τ.endOn_legEnd, τ.endCont_legEnd]
    simp only [level, outward, if_true]
    rw [smoothStep_of_le (by linarith) (show -(1 + 1 * t) ≤ δ by linarith)]
    simp only [mul_zero, zero_smul, add_zero, one_mul, add_sub_cancel_left]

theorem cutFramePath_eq_spliceFrame (hδ : 0 < δ) (ℓ : D.graph.Leg) {t : ℝ} (ht : -1 ≤ t) :
    τ.cutFramePath δ (D.graph.legEnd ℓ).1
      (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) = τ.spliceFrame δ ℓ t := by
  have hb : ∀ e, (D.graph.legEnd ℓ).2 = e → D.graph.legEnd ℓ = ((D.graph.legEnd ℓ).1, e) := by
    rintro e rfl
    rfl
  rw [cutFramePath, spliceFrame, legFramePath]
  cases he : (D.graph.legEnd ℓ).2
  · have hb' := hb false he
    rw [← hb', τ.endOn_legEnd, τ.endFrame_legEnd]
    simp only [level, outward, Bool.false_eq_true, if_false]
    rw [smoothStep_of_le (by linarith) (show 0 + -1 * t - 1 ≤ δ by linarith)]
    simp only [mul_zero, zero_smul, add_zero, zero_add, neg_mul, one_mul, neg_neg]
  · have hb' := hb true he
    rw [← hb', τ.endOn_legEnd, τ.endFrame_legEnd]
    simp only [level, outward, if_true]
    rw [smoothStep_of_le (by linarith) (show -(1 + 1 * t) ≤ δ by linarith)]
    simp only [mul_zero, zero_smul, add_zero, one_mul, add_sub_cancel_left]

/-- Every point of a ribbon of the cut diagram is a point of the ribbon of the diagram, or a
point after the time `0` of the spliced curve of a leg at which the ribbon is attached. -/
theorem cutPath_cases (r : Fin D.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (-τ.endLead (r, false)) (1 + τ.endLead (r, true))) :
    u ∈ Icc (0 : ℝ) 1 ∨ ∃ ℓ : D.graph.Leg, (D.graph.legEnd ℓ).1 = r ∧ ∃ t ∈ Ioc 0 (τ.lead ℓ),
      u = level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t := by
  rcases lt_or_ge u 0 with h0 | h0
  · right
    cases h : D.graph.legOf (r, false) with
    | none =>
      rw [τ.endLead_of_none h] at hu
      linarith [hu.1]
    | some ℓ =>
      have hℓ := D.graph.legOf_eq_some_iff.1 h
      have hL := τ.endLead_legEnd ℓ
      rw [hℓ] at hL
      refine ⟨ℓ, by rw [hℓ], -u, ⟨by linarith, by linarith [hu.1]⟩, ?_⟩
      rw [hℓ]
      simp [level, outward]
  · rcases le_or_gt u 1 with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · right
      cases h : D.graph.legOf (r, true) with
      | none =>
        rw [τ.endLead_of_none h] at hu
        linarith [hu.2]
      | some ℓ =>
        have hℓ := D.graph.legOf_eq_some_iff.1 h
        have hL := τ.endLead_legEnd ℓ
        rw [hℓ] at hL
        refine ⟨ℓ, by rw [hℓ], u - 1, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
        rw [hℓ]
        simp [level, outward]

end TailSystem

end Diagram

end RibbonGraphB

end
