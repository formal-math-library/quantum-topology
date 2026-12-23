/-
The stripped ribbons of an annulus.
-/
import Canon.SurgeredRibbon.Basic
import Canon.Lemmas.RibbonGraph.LoopFraming

/-!
# The stripped ribbons of an annulus

The annulus on the circle of radius `1 / 4`, stripped of its colour and direction, is the set
of the points of the circle with the non-zero multiples of the velocity and the framing
vectors.  It is the same for all colours and both directions.

## Main results

* `RibbonGraphB.Diagram.mem_bands_figure_loop`: the stripped ribbons of the annulus.
* `RibbonGraphB.Diagram.bands_figure_loop_eq`: they depend neither on the colour nor on the
  direction.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

namespace Diagram

/-- The stripped ribbons of the annulus of colour `X` and direction `ε`: its points, each with
the multiples of the velocity of the circle by the non-zero numbers of both signs and with the
framing vectors. -/
theorem mem_bands_figure_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    z ∈ (loop hA hB X ε : Diagram A B).figure.bands ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, a ≠ 0 ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (loopStrand s, a • deriv loopStrand s,
          b • ((1, 0, 0) : ℝ × ℝ × ℝ) + c • deriv loopStrand s) := by
  have ho : outward ε ≠ 0 := by cases ε <;> norm_num [outward]
  have ho' : outward ε * outward ε = 1 := by cases ε <;> norm_num [outward]
  constructor
  · rintro ⟨w, hw, a, ha, rfl⟩
    obtain ⟨s, hs, a', ha', b, hb, c, rfl⟩ := (mem_figure_loop hA hB X ε w).1 hw
    exact ⟨s, hs, a * (a' * outward ε), mul_ne_zero ha (mul_ne_zero ha'.ne' ho), b, hb, c,
      by rw [smul_smul]⟩
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, (mem_figure_loop hA hB X ε _).2 ⟨s, hs, 1, one_pos, b, hb, c, rfl⟩,
      a * outward ε, mul_ne_zero ha ho, ?_⟩
    rw [smul_smul, one_mul, mul_assoc, ho', mul_one]

/-- The annuli of two colours, run through in either direction and drawn between any boundaries
without points, have the same stripped ribbons. -/
theorem bands_figure_loop_eq {A' B' : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (hA' : A'.pts = ∅) (hB' : B'.pts = ∅) (X Y : C) (ε ε' : Bool) :
    (loop hA hB X ε : Diagram A B).figure.bands =
      (loop hA' hB' Y ε' : Diagram A' B').figure.bands := by
  ext z
  rw [mem_bands_figure_loop, mem_bands_figure_loop]

end Diagram

end RibbonGraphB
