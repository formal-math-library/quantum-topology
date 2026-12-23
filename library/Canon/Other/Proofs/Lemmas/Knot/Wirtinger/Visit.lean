import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# The strands of a projection

The functions on the link that are constant along the arcs of a diagram drawn on it: off the
visits of lower strands they are locally constant.
-/

noncomputable section

open Filter Topology

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

namespace Visits

variable (V : D.Visits L)

/-- The parameter is that of a lower strand. -/
def IsUnder (i : Fin L.numComponents) (t : ℝ) : Prop :=
  ∃ c, ∃ k : ℤ, (V.strand (c, false)).1 = i ∧ t = (V.strand (c, false)).2 + k

/-- A function on the components that is constant along arcs: periodic, and locally constant
off the lower strands. -/
structure IsArcFunction {α : Type*} (M : Fin L.numComponents → ℝ → α) : Prop where
  periodic : ∀ i, Function.Periodic (M i) 1
  eventually_eq : ∀ i t, ¬ V.IsUnder i t → ∀ᶠ u in 𝓝 t, M i u = M i t

/-- The values `g` of a function at the edge-ends: at the upper strand of a crossing its value
there, at the lower one its limits before and after. -/
structure HasEndValues {α : Type*} (M : Fin L.numComponents → ℝ → α)
    (g : Fin D.numCrossings × Fin 4 → α) : Prop where
  upper_left : ∀ c, g (c, 1) = M (V.strand (c, true)).1 (V.strand (c, true)).2
  upper_right : ∀ c, g (c, 3) = M (V.strand (c, true)).1 (V.strand (c, true)).2
  before : ∀ c, ∀ᶠ u in 𝓝[<] (V.strand (c, false)).2,
    M (V.strand (c, false)).1 u = g (c, 0)
  after : ∀ c, ∀ᶠ u in 𝓝[>] (V.strand (c, false)).2,
    M (V.strand (c, false)).1 u = g (c, 2)

end Visits

end LinkDiagram

end Canon
