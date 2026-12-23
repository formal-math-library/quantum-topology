/-
What the proofs read from the colourings of the edges of a spine.
-/
import Canon.DGGPR.SpineHandlebody

/-!
# Colourings of a spine: the properties that are used

The proofs of the graph bases see a colouring of the edges of the graph of a cobordism only as an
assignment that keeps the colours of the free ends; they pass between the two through this file
alone.

## Main results

* `SkeinStructure.GraphBasis.eq_of_mem_edgeColourings`: a colouring keeps the colours at free ends.
* `SkeinStructure.GraphBasis.mem_edgeColourings`: what keeps them is a colouring.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {M : DecoratedCobordism S S'} {ι : Type*} {V : ι → C}
  {c : Fin M.graph.diagram.graph.ribbons → ι}

/-- A colouring keeps the colours of the ribbons with free ends. -/
theorem eq_of_mem_edgeColourings (hc : c ∈ M.edgeColourings V)
    (b : Fin M.graph.diagram.graph.ribbons × Bool) (hb : M.graph.diagram.graph.IsFree b) :
    V (c b.1) = M.graph.diagram.colouring.ribbon b.1 :=
  hc b hb

/-- An assignment that keeps the colours of the ribbons with free ends is a colouring. -/
theorem mem_edgeColourings
    (hc : ∀ b, M.graph.diagram.graph.IsFree b →
      V (c b.1) = M.graph.diagram.colouring.ribbon b.1) :
    c ∈ M.edgeColourings V :=
  hc

end SkeinStructure.GraphBasis

end
