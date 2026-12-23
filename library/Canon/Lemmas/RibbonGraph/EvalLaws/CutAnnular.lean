/-
A ribbon diagram without annular ribbons, cut along tails, has no annular ribbon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue

/-!
# The cut diagram of a diagram without annular ribbons

Cutting a ribbon graph off its coupons keeps its ribbons, with their directions, and its
annuli. Hence a diagram with the ribbons of a diagram cut along tails, in particular the cut
diagram of a cutting, has no annular ribbon when the diagram has none.

* `RibbonGraphB.annular_cut`: the annuli of the cut graph.
* `RibbonGraphB.Diagram.HasStrands.annular_ribbon`,
  `RibbonGraphB.Diagram.HasStrands.annular_eq_false`: the annuli of a diagram with a given
  graph.
* `RibbonGraphB.Diagram.TailSystem.IsCut.annular_eq_false`,
  `RibbonGraphB.Diagram.Cutting.annular_diagram`: the cut diagram has no annular ribbon.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

namespace RibbonGraphB

/-- The annuli of the graph cut off its coupons are those of the graph. -/
@[simp]
theorem annular_cut (Γ : RibbonGraphB) (r : Fin Γ.ribbons) : Γ.cut.annular r = Γ.annular r :=
  rfl

namespace Diagram

section HasStrands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {Γ : RibbonGraphB}
  {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}

/-- The ribbon of a diagram with the graph `Γ` that is a given ribbon of `Γ` is an annulus
exactly when that ribbon is. -/
theorem HasStrands.annular_ribbon (h : D.HasStrands Γ γ ν) (r : Fin Γ.ribbons) :
    D.graph.annular (h.ribbon r) = Γ.annular r :=
  annular_cast h.1 r

/-- A diagram whose graph is a graph without annular ribbons has no annular ribbon. -/
theorem HasStrands.annular_eq_false (h : D.HasStrands Γ γ ν) (hΓ : ∀ r, Γ.annular r = false)
    (r : Fin D.graph.ribbons) : D.graph.annular r = false := by
  obtain ⟨r', rfl⟩ := h.exists_ribbon_eq r
  rw [h.annular_ribbon]
  exact hΓ r'

/-- A diagram with the ribbons of a diagram without annular ribbons, cut off its coupons, has
no annular ribbon. -/
theorem HasStrands.annular_eq_false_of_cut {A₀ B₀ : Boundary C} {W : Diagram A₀ B₀}
    {γ ν : Fin W.graph.cut.ribbons → ℝ → ℝ × ℝ × ℝ} (h : D.HasStrands W.graph.cut γ ν)
    (hW : ∀ r, W.graph.annular r = false) (r : Fin D.graph.ribbons) :
    D.graph.annular r = false :=
  h.annular_eq_false hW r

end HasStrands

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram without annular ribbons, cut along tails, has no annular ribbon. -/
theorem TailSystem.IsCut.annular_eq_false {τ : D.TailSystem} {A' : Boundary V}
    {E : Diagram A' B} (h : τ.IsCut E) (hD : ∀ r, D.graph.annular r = false)
    (r : Fin E.graph.ribbons) : E.graph.annular r = false := by
  obtain ⟨-, -, δ, -, hE⟩ := h.exists_width
  exact hE.annular_eq_false_of_cut hD r

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The cut diagram of a cutting of a diagram without annular ribbons has no annular ribbon. -/
theorem Cutting.annular_diagram (X : D.Cutting) (hD : ∀ r, D.graph.annular r = false)
    (r : Fin X.diagram.graph.ribbons) : X.diagram.graph.annular r = false :=
  X.isCut.annular_eq_false hD r

end Diagram

end RibbonGraphB
