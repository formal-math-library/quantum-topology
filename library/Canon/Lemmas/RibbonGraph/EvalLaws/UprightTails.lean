/-
Systems of tails that stand upright near the bottom of the cube.
-/
import Canon.Lemmas.RibbonGraph.Tail.Basic

/-!
# Upright tails

* `RibbonGraphB.Diagram.TailSystem.IsUpright`: up to a given height, the bands of the tails of a
  system are vertical strips over the centre line of the bottom face.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The tails of a system stand upright up to the height `h`: below a row of its band that lies
above the height `h`, the chart of every tail is a vertical strip over the centre line of the
bottom face. -/
def TailSystem.IsUpright {D : Diagram A B} (τ : D.TailSystem) (h : ℝ) : Prop :=
  ∀ c, ∃ y₁ ∈ Icc (-(τ c).depth) 0,
    (∀ q : ℝ × ℝ, q.2 < y₁ →
      ((τ c).chart q).1 = 1 / 2 ∧ ((τ c).chart q).2.1 = (τ c).shift + q.1) ∧
    ∀ x ∈ Icc ((τ c).column - (τ c).halfWidth) ((τ c).column + (τ c).halfWidth),
      h < ((τ c).chart (x, y₁)).2.2

/-- Tails that stand upright up to a height stand upright up to every smaller height. -/
theorem TailSystem.IsUpright.mono {D : Diagram A B} {τ : D.TailSystem} {h h' : ℝ}
    (hτ : τ.IsUpright h) (hh : h' ≤ h) : τ.IsUpright h' := fun c =>
  let ⟨y₁, hy₁, hv, hrow⟩ := hτ c
  ⟨y₁, hy₁, hv, fun x hx => hh.trans_lt (hrow x hx)⟩

end Diagram

end RibbonGraphB
