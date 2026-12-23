/-
The disc around the foot of the core of a ruled tail.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSqueeze

/-!
# The disc around the foot of a core

Below the margin of a ruled tail the core is the vertical line over the foot of the middle
column and the rows are the unit vectors along the centre line. The rows of the band, and
these rows turned by any angle or shortened, therefore lie in the disc around the point of the
core whose radius is half the width of the band.

`RibbonGraphB.Diagram.TailSystem.foot_disc`: at a height below the margin this disc lies over
the open square, and it avoids the ribbons of the diagram, the continuations of the other
coupons and the upper parts of the continuations of the coupon, as soon as the points of
these at the low heights are farther than half the width of the band from the vertical plane
through the foot across the centre line.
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

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- **The disc around the foot of the core of a ruled tail.** At a height `z ≤ mb` below the
margin of the tail, every point of the disc around the point of the core whose radius is half
the width of the band lies over the open square. If the points at heights at most `mb` of the
set that the lower parts of the continuations of the coupon have to avoid are farther than
half the width of the band from the foot of the middle column, measured along the centre line,
the disc at the height `z` avoids this set. -/
theorem foot_disc (h : (τ c).IsRuled t₁ K w) {z mb z₁ : ℝ} (h0 : 0 < z) (hzb : z ≤ mb)
    (hmbm : mb < (τ c).margin) (hmb : mb ≤ t₁ + (τ c).depth)
    (hlow : ∀ P ∈ τ.staticSet c z₁, P.2.2 ≤ mb →
      (τ c).halfWidth < |P.2.1 - ((τ c).shift + (τ c).column)|)
    {v : ℝ × ℝ} (hv : √(v.1 ^ 2 + v.2 ^ 2) ≤ (τ c).halfWidth) :
    K z + v ∈ openSquare ∧ atHeight (K z + v) z ∉ τ.staticSet c z₁ := by
  have hz : z ≤ t₁ + (τ c).depth := hzb.trans hmb
  obtain ⟨hK, hw⟩ := h.foot (lt_of_le_of_lt hzb hmbm) hz
  have hpos := (τ c).halfWidth_pos
  -- the two ends of the row of the band
  have h1 := h.add_smul_mem_openSquare h0 hz (ξ := (τ c).halfWidth) ⟨by linarith, le_rfl⟩
  have h2 := h.add_smul_mem_openSquare h0 hz (ξ := -(τ c).halfWidth) ⟨le_rfl, by linarith⟩
  rw [hK, hw] at h1 h2
  have h1' : (τ c).shift + (τ c).column + (τ c).halfWidth < 1 := by
    have := h1.2.2
    simpa using this
  have h2' : 0 < (τ c).shift + (τ c).column - (τ c).halfWidth := by
    have := h2.2.1
    simpa [sub_eq_add_neg] using this
  -- the coordinates of the vector
  have hv1 : |v.1| ≤ (τ c).halfWidth :=
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg v.2])).trans hv
  have hv2 : |v.2| ≤ (τ c).halfWidth :=
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg v.1])).trans hv
  have e1 : (K z + v).1 = 1 / 2 + v.1 := by rw [hK]; rfl
  have e2 : (K z + v).2 = (τ c).shift + (τ c).column + v.2 := by rw [hK]; rfl
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun hP => ?_⟩
  · rw [e1]
    linarith [(abs_le.1 hv1).1]
  · rw [e1]
    linarith [(abs_le.1 hv1).2]
  · rw [e2]
    linarith [(abs_le.1 hv2).1]
  · rw [e2]
    linarith [(abs_le.1 hv2).2]
  · have key := hlow _ hP hzb
    have e3 : (atHeight (K z + v) z).2.1 = (K z + v).2 := rfl
    rw [e3, e2, add_sub_cancel_left] at key
    linarith
