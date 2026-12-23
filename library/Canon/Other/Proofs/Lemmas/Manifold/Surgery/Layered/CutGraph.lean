import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Logic.Relation

/-!
# Paths of cut systems

Two maximal cut systems are neighbours when they differ by an isotopy and a renumbering, when one
curve is replaced by a disjoint one, so that the handlebody stays, or by a curve crossing it once.
Paths are compared by backtracking, by commuting isotopies, and across triangles and squares.

## Main definitions

* `CutVertex n F`: maximal cut systems of `n` curves;
* `CutVertex.IsNeutralStep`, `CutVertex.IsSimpleStep`: the two kinds of neighbours;
* `CutVertex.IsPath`, `CutVertex.IsHomotopic`: paths and their homotopy.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Two curves cross exactly once, transversally. -/
def SimpleClosedCurve.MeetsOnce (γ δ : SimpleClosedCurve (𝓡 2) F) : Prop :=
  γ.IsTransverse δ ∧ (γ.range ∩ δ.range).ncard = 1

/-- A cut system which no further curve can extend. -/
structure CutVertex (n : ℕ) (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] where
  /-- The curves. -/
  curve : Fin n → SimpleClosedCurve (𝓡 2) F
  isCutSystem : IsCutSystem curve
  maximal : ∀ γ : SimpleClosedCurve (𝓡 2) F, (∀ i, Disjoint (curve i).range γ.range) →
    ¬ IsPreconnected ((⋃ i, (curve i).range)ᶜ \ γ.range)

namespace CutVertex

variable {n : ℕ}

/-- An isotopy of the surface and a renumbering carry one system to the other. -/
def IsIsotopyStep (x y : CutVertex n F) : Prop :=
  ∃ (h : F → F) (σ : Equiv.Perm (Fin n)), IsCompactlyIsotopicToId (𝓡 2) h ∧
    ∀ i, h '' (x.curve i).range = (y.curve (σ i)).range

/-- The `i`-th curve is replaced by one missing it, the others are kept. -/
def IsDisjointStepAt (i : Fin n) (x y : CutVertex n F) : Prop :=
  Disjoint (x.curve i).range (y.curve i).range ∧ ∀ j, j ≠ i → (x.curve j).range = (y.curve j).range

/-- A step which keeps the handlebody: an isotopy, or the replacement of a curve by one missing
it, either followed by a renumbering. -/
def IsNeutralStep (x y : CutVertex n F) : Prop :=
  x.IsIsotopyStep y ∨ ∃ (i : Fin n) (σ : Equiv.Perm (Fin n)),
    Disjoint (x.curve i).range (y.curve (σ i)).range ∧
      ∀ j, j ≠ i → (x.curve j).range = (y.curve (σ j)).range

/-- The `i`-th curve is replaced by one crossing it once, the others are kept. -/
def IsSimpleStepAt (i : Fin n) (x y : CutVertex n F) : Prop :=
  (x.curve i).MeetsOnce (y.curve i) ∧ ∀ j, j ≠ i → (x.curve j).range = (y.curve j).range

/-- One curve is replaced by one missing it or crossing it once. -/
def IsStepAt (i : Fin n) (x y : CutVertex n F) : Prop :=
  IsDisjointStepAt i x y ∨ IsSimpleStepAt i x y

/-- One curve is replaced by one crossing it once. -/
def IsSimpleStep (x y : CutVertex n F) : Prop := ∃ i, IsSimpleStepAt i x y

/-- Neighbours in the graph of cut systems. -/
def IsStep (x y : CutVertex n F) : Prop := x.IsNeutralStep y ∨ x.IsSimpleStep y

/-- A path in the graph of cut systems. -/
def IsPath (p : List (CutVertex n F)) : Prop := p.IsChain IsStep

/-- The elementary changes of a piece of a path. -/
inductive Face : List (CutVertex n F) → List (CutVertex n F) → Prop
  /-- A step and the step back. -/
  | backtrack {x y} : IsStep x y → IsStep y x → Face [x, y, x] [x]
  /-- Two neutral steps make one. -/
  | neutral {x y z} : IsNeutralStep x y → IsNeutralStep y z → IsNeutralStep x z →
      Face [x, y, z] [x, z]
  /-- A trivial step. -/
  | trivial {x} : Face [x, x] [x]
  /-- An isotopy commutes with a simple step. -/
  | transport {x y x' y'} (h : F → F) (σ : Equiv.Perm (Fin n)) :
      IsCompactlyIsotopicToId (𝓡 2) h → (∀ i, h '' (x.curve i).range = (x'.curve (σ i)).range) →
      (∀ i, h '' (y.curve i).range = (y'.curve (σ i)).range) → IsSimpleStep x y →
      IsSimpleStep x' y' → Face [x, x', y'] [x, y, y']
  /-- Three curves crossing one another once, in one place of the system: a twist along a band
  round the second carries the first to the third up to isotopy. -/
  | triangle {x y z} (i : Fin n) {e : ℝ × ℝ → F} (ε : ℤˣ) {h : F → F} :
      IsSimpleStepAt i x y → IsSimpleStepAt i y z → IsSimpleStepAt i x z →
      IsAnnularBand (𝓡 2) e → range (fun t => e (t, 0)) = (y.curve i).range →
      IsCompactlyIsotopicToId (𝓡 2) h →
      h '' (Band.twist e (ε : ℤ) '' (x.curve i).range) = (z.curve i).range → Face [x, y, z] [x, z]
  /-- Two disjoint curves crossed once by a third, in one place of the system. -/
  | slide {x y z} (i : Fin n) : IsDisjointStepAt i x y → IsSimpleStepAt i y z →
      IsSimpleStepAt i x z → Face [x, y, z] [x, z]
  /-- Replacements in different places commute. -/
  | square {x y y' z} (i j : Fin n) : i ≠ j → IsStepAt i x y → IsStepAt j y z →
      IsStepAt j x y' → IsStepAt i y' z → Face [x, y, z] [x, y', z]

/-- One elementary change inside a path. -/
def IsMove (p q : List (CutVertex n F)) : Prop :=
  ∃ u v s t, Face s t ∧ p = u ++ s ++ v ∧ q = u ++ t ++ v ∧ IsPath p ∧ IsPath q

/-- Homotopy of paths. -/
def IsHomotopic : List (CutVertex n F) → List (CutVertex n F) → Prop :=
  Relation.EqvGen IsMove

end CutVertex

end Canon
