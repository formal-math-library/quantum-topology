import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Simple C_k-moves of knots

A simple `C_k`-move of a knot is surgery on a simple strict tree clasper of degree `k` for it.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A simple `C_k`-move from the knot type `k₁` to `k₂`: some knot of type `k₁` has a simple
strict tree clasper of degree `k`, surgery on which carries it to a knot of type `k₂`.

-/
def IsSimpleCkMove (k : ℕ) (k₁ k₂ : KnotType) : Prop :=
  ∃ (K K' : Knot) (G : GraphClasper (standardOrientation 3)),
    K.type = k₁ ∧ K'.type = k₂ ∧ G.IsTree ∧ G.IsStrict ∧ G.treeDegree = k ∧
      G.IsSimpleFor (range K.curve) ∧ ∃ ψ, G.IsTamingMap ψ ∧ K'.curve = ψ ∘ K.curve

end Canon
