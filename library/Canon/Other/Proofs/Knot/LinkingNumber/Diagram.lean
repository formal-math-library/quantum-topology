import Canon.Other.Proofs.Knot.Diagram.Components
import Mathlib.Data.Rat.Defs

/-!
# Linking numbers read from a diagram

Half the sum of the local writhes of the crossings between two components.
-/

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The crossings between the components `x` and `y`, either one being on top. -/
def mixedCrossings (x y : D.Component) : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c =>
    D.componentAt (c, true) = x ∧ D.componentAt (c, false) = y ∨
    D.componentAt (c, true) = y ∧ D.componentAt (c, false) = x

/-- The diagrammatic linking number of two different components: half the sum of the local
writhes of the crossings between them.

-/
def linkingNumber {x y : D.Component} (_h : x ≠ y) : ℚ :=
  ((∑ c ∈ D.mixedCrossings x y, D.sign c : ℤ) : ℚ) / 2

/-- The total linking number read from a diagram: half the sum of the local writhes of the
crossings between different components.
-/
def totalLinkingNumber : ℚ :=
  ((∑ c ∈ Finset.univ.filter (fun c => (c, 1) ∉ closureUnder D.edge D.opposite (c, 0)),
    D.sign c : ℤ) : ℚ) / 2

end LinkDiagram

end Canon
