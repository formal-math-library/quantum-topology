/-
What the comparison of the spheres of boxes asks of each of the two modular functors.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxRelations

/-!
# Inputs of the comparison on spheres of boxes

Each functor has pants of the dimensions of a graph of boxes, twists at points act by scalars of
the labels, the half turn of two boxes in three points satisfies an equation of degree two, and
morphisms of the class of the identity act by the powers of one scalar.

## Main definitions

* `FarTopology.ConformalBlocks.HasBoxInputs`: these facts for one functor.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (β : Λ) {I : ℕ → Type}
  (edge : ∀ m, I m → I (m + 1) → Prop) (out : ∀ m, I m → Λ)

/-- **The inputs of one functor**: the dimensions of paths of boxes, the twist scalars `θ`, the
eigenvalues `a`, `b` of the half turn of two boxes and the scalar `w` of the integer `1`. -/
structure HasBoxInputs (θ : Λ → ℂ) (a b w : ℂ) (V : BordismB.ModularFunctor Λ) : Prop where
  /-- The pants follow the graph. -/
  paths : HasBoxPaths β edge out V
  /-- Twists at points are scalars of the labels. -/
  turn : ∀ (n : ℕ) [NeZero n] (l : Fin n → Λ) (j : Fin n) (k : ℤ)
    (v : V.obj (standardLabeled l)), V.map (pointTurnHom l j k 0) v = θ (l j) ^ k • v
  /-- The half turn of two boxes in three points has two eigenvalues. -/
  quadratic : ∀ (x : Λ) (v : V.obj (standardLabeled ![β, β, x])),
    V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0)
      (V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0) v) =
      (a + b) • V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0) v - (a * b) • v
  /-- The class of the identity with the integer `s` acts by a power of one scalar. -/
  weight : ∀ (X : Labeled Λ) (f : X ⟶ X),
    f.toMorphism.isotopyClass = (Morphism.id X.toMarkedSurface).isotopyClass →
      ∀ v, V.map f v = w ^ f.toMorphism.weight • v

end FarTopology.ConformalBlocks
