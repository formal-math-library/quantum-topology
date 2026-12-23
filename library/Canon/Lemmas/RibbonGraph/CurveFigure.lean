/-
The figure of a single ribbon along a parametrised curve (Cooke, Excision of skein categories
and factorisation homology, Definition 1.3).
-/
import Canon.RibbonGraph.Monoidal

/-!
# The figure of a ribbon along a curve

The figure of a ribbon diagram without coupons is a union of figures of single ribbons, each
given by a parametrised curve and a vector field along it. This file names these figures, so
that figures of tubes, of arcs and of their stacks and juxtapositions can be compared ribbon by
ribbon.

## Main definitions

* `RibbonGraphB.curveFigureOn`: the figure of a ribbon along a curve, for parameters in a set.
* `RibbonGraphB.curveFigure`: the same for parameters in `[0, 1]`.
-/

open CategoryTheory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The figure of the single ribbon of colour `X` along the curve `γ`, for parameters in the set
`I`, framed by `ν`, and directed along the curve when `σ` is positive and against it when `σ` is
negative: the set of all `(γ s, τ, n, X)` with `s ∈ I`, where `τ` is a positive multiple of
`σ • deriv γ s` and `n` is a positive multiple of `ν s` up to adding a multiple of
`deriv γ s`. It has no coupon. -/
def curveFigureOn (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) : Figure C :=
  ({z | ∃ s ∈ I, ∃ a > 0, ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (γ s, (a * σ) • deriv γ s, b • ν s + e • deriv γ s, X)}, ∅)

/-- The figure of the single ribbon of colour `X` along the curve `γ`, for parameters in
`[0, 1]`, framed by `ν` and directed according to the sign of `σ`. -/
def curveFigure (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) : Figure C :=
  curveFigureOn (Icc 0 1) γ ν σ X

/-- The figure of a ribbon along an arc is the figure of the ribbon along that curve. -/
theorem arcFigure_eq_curveFigure (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C) :
    arcFigure top c p v σ X = curveFigure (arc top c p) (arcFraming v) σ X :=
  rfl

/-- The figure of a ribbon along a curve has no coupon. -/
@[simp]
theorem curveFigureOn_snd (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn I γ ν σ X).2 = ∅ :=
  rfl

/-- The figure of a ribbon along a curve, for parameters in a union of two sets, is the union
of the figures for the two sets. -/
theorem curveFigureOn_union (I J : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigureOn (I ∪ J) γ ν σ X = curveFigureOn I γ ν σ X ⊔ curveFigureOn J γ ν σ X := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [curveFigureOn, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs | hs, h⟩
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr ⟨s, hs, h⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · exact ⟨s, Or.inl hs, h⟩
      · exact ⟨s, Or.inr hs, h⟩
  · simp [curveFigureOn]

end RibbonGraphB

end
