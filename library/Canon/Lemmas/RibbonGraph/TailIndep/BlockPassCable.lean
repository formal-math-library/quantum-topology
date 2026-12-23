/-
The cable of a passed tail in front of the vertical lines at the bottom of the cut diagram.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.BlockPassLines
import Canon.Lemmas.Tangle.Ribbon.CablePass

/-!
# The cable of a pass

When the lower end of the tail of a coupon `c'` is passed in front of the feet of the coupon `c`
that comes directly before it, the feet of `c'` move along the curve
`RibbonGraphB.passCurve` in front of the vertical lines over the points of the bottom of the
diagram and over the feet of the other coupons. These lines and this cable form a cable pass of
the box of tangles (`RibbonGraphB.Diagram.TailSystem.IsPass.isCablePass`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

variable {τ : D.TailSystem} {c c' : Fin D.graph.coupons} {m Δ : ℝ}

namespace IsPass

variable (h : τ.IsPass c c' m Δ) {l₁ l₂ : List (Fin D.graph.coupons)} {ζ : ℝ}

include h

/-- **The cable of a pass.** Let the coupons be listed in the order of their feet, `c'` directly
after `c`, and let the lower end of the tail of `c'` be passed in front of the feet of `c`, below
the height `m`. Up to a height `ζ` above the pass, the vertical lines over the points of the
bottom of the diagram and over the feet of the coupons other than `c'`, and the translates of
the curve of the pass by the feet of `c'`, form a cable pass in the box of tangles: the cable
is in front of the lines where it passes over them. -/
theorem isCablePass (hσ : τ.IsFootOrder (l₁ ++ c :: c' :: l₂)) (hr : τ.IsRightFooted)
    (hA : A.IsCentred) (hζ : 2 * m / 3 ≤ ζ) :
    TangleB.IsCablePass 1 ζ ((baseLine A ++ τ.footLine l₁) ++ τ.footLine [c] ++ τ.footLine l₂)
      (τ.footLine [c']) (passCurve m Δ) := by
  have hm := h.pos
  have hΔ := h.shift_pos
  obtain ⟨h1, h2, h3⟩ := h.order_cases hσ
  -- the lines are the points of the bottom and the feet of the coupons other than `c'`
  have hlines : (baseLine A ++ τ.footLine l₁) ++ τ.footLine [c] ++ τ.footLine l₂ =
      baseLine A ++ τ.footLine (l₁ ++ c :: l₂) := by
    simp [footLine, List.flatMap_append, List.append_assoc]
  have hsub : (l₁ ++ c :: l₂).Pairwise fun d d' => τ.footRight d < τ.footLeft d' :=
    hσ.2.sublist (((List.sublist_cons_self c' l₂).cons_cons c).append_left l₁)
  have hne : ∀ d ∈ l₁ ++ c :: l₂, d ≠ c' := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (h1 d hd).1
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact h2
      · exact (h3 d hd).1
  -- the feet of the other coupons stand away from the feet of `c'` and from their translates
  have hoff : ∀ ℓ ℓ' : D.graph.Leg, ℓ.coupon = c' → ℓ'.coupon ≠ c' →
      (τ.foot ℓ').1.2 ≠ (τ.foot ℓ).1.2 ∧ (τ.foot ℓ').1.2 ≠ (τ.foot ℓ).1.2 - Δ := by
    intro ℓ ℓ' hℓ hℓ'
    have f1 := τ.footLeft_lt_foot ℓ
    have f2 := τ.foot_lt_footRight ℓ
    have f3 := τ.footLeft_lt_foot ℓ'
    have f4 := τ.foot_lt_footRight ℓ'
    rw [hℓ] at f1 f2
    by_cases hc : ℓ'.coupon = c
    · rw [hc] at f3 f4
      have := h.room
      have := h.order
      constructor <;> intro he <;> linarith
    · rcases h.others ℓ'.coupon hc hℓ' with ho | ho
      · constructor <;> intro he <;> linarith
      · constructor <;> intro he <;> linarith
  rw [hlines]
  refine ⟨one_pos, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the lines from left to right
    rw [List.pairwise_append]
    refine ⟨?_, pairwise_footLine hsub, ?_⟩
    · rw [baseLine, List.pairwise_map]
      exact hA.pairwise_pointList
    · intro a ha b hb
      obtain ⟨a₀, ha₀, rfl⟩ := mem_baseLine.1 ha
      obtain ⟨ℓ, -, rfl⟩ := mem_footLine.1 hb
      exact (hr a₀ ha₀ ℓ.coupon).trans (τ.footLeft_lt_foot ℓ)
  · -- the lines stand inside the box
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨a₀, ha₀, rfl⟩ := mem_baseLine.1 ha
      exact (A.mem_openSquare a₀ ha₀).2
    · obtain ⟨ℓ, -, rfl⟩ := mem_footLine.1 ha
      have f1 := τ.footLeft_lt_foot ℓ
      have f2 := τ.foot_lt_footRight ℓ
      have f3 := (τ ℓ.coupon).foot_pos
      have f4 := (τ ℓ.coupon).foot_lt
      unfold footLeft at f1
      unfold footRight at f2
      change 0 < (τ.foot ℓ).1.2 ∧ (τ.foot ℓ).1.2 < 1
      exact ⟨by linarith, by linarith⟩
  · -- the strands of the cable from left to right
    exact pairwise_footLine (List.pairwise_singleton _ _)
  · exact ((contDiff_const.mul (contDiff_slideWeight m)).neg).prodMk (contDiff_passBump m).neg
  · -- the cable stays inside the box
    intro z _ o ho
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_footLine.1 ho
    have hℓ' : ℓ.coupon = c' := List.mem_singleton.1 hℓ
    have f1 := τ.footLeft_lt_foot ℓ
    have f2 := τ.foot_lt_footRight ℓ
    have f4 := (τ ℓ.coupon).foot_lt
    rw [hℓ'] at f1
    unfold footRight at f2
    have f5 := h.foot_pos
    have hw0 := slideWeight_nonneg m z
    have hw1 := slideWeight_le_one m z
    have hb0 := passBump_nonneg m z
    have hb1 := passBump_le m z
    have e1 : (passCurve m Δ z).1 + (Boundary.linePos (τ.foot ℓ)).1 =
        (τ.foot ℓ).1.2 - Δ * slideWeight m z := by
      change -(Δ * slideWeight m z) + (τ.foot ℓ).1.2 = _
      ring
    have e2 : (passCurve m Δ z).2 = -passBump m z := rfl
    rw [e1, e2]
    have hΔw : Δ * slideWeight m z ≤ Δ := by nlinarith
    have hΔw0 : 0 ≤ Δ * slideWeight m z := mul_nonneg hΔ.le hw0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- the cable starts in the plane of the lines
    change -passBump m 0 = 0
    rw [passBump_of_le hm (by linarith), neg_zero]
  · -- the cable ends in the plane of the lines
    change -passBump m ζ = 0
    rw [passBump_of_ge hm hζ, neg_zero]
  · -- the cable is in front of the lines that it passes
    intro z _ a ha o ho he
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_footLine.1 ho
    have hℓ' : ℓ.coupon = c' := List.mem_singleton.1 hℓ
    have he' : (τ.foot ℓ).1.2 - Δ * slideWeight m z = a.1 := by
      rw [← he]
      change _ = -(Δ * slideWeight m z) + (τ.foot ℓ).1.2
      ring
    change -passBump m z < 0
    have hb0 := passBump_nonneg m z
    by_contra hcon
    have hb : passBump m z = 0 := by linarith
    have f1 := τ.footLeft_lt_foot ℓ
    rw [hℓ'] at f1
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨a₀, ha₀, rfl⟩ := mem_baseLine.1 ha
      have f2 := h.right a₀ ha₀
      have f3 : (Boundary.linePos a₀).1 = a₀.1.2 := rfl
      rcases passBump_eq_zero_iff.1 hb with hw | hw
      · rw [hw] at he'
        linarith
      · rw [hw] at he'
        linarith
    · obtain ⟨ℓ', hℓ'', rfl⟩ := mem_footLine.1 ha
      obtain ⟨n1, n2⟩ := hoff ℓ ℓ' hℓ' (hne _ hℓ'')
      have f3 : (Boundary.linePos (τ.foot ℓ')).1 = (τ.foot ℓ').1.2 := rfl
      rcases passBump_eq_zero_iff.1 hb with hw | hw
      · rw [hw] at he'
        exact n1 (by linarith)
      · rw [hw] at he'
        exact n2 (by linarith)

end IsPass

end TailSystem

end Diagram

end RibbonGraphB

end
