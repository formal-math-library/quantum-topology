/-
Isotopies and handleslides of pointed Heegaard diagrams.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Topology.UnitInterval

/-!
# Heegaard moves: isotopies and handleslides

Two moves change a pointed Heegaard diagram on a fixed Heegaard splitting, with fixed
basepoints, without changing the three-manifold.  An isotopy moves the lower circles and the
upper circles through two one-parameter families in the surface without the basepoints; in
each family the circles stay pairwise disjoint.  A handleslide replaces one circle of a family
by a new circle such that the old circle, the new circle and a third circle of the same family
bound a pair of pants in the surface without the basepoints, which meets no other circle of
the family.  A diagram is a pair `(α, β)` of the family of lower circles and the family of
upper circles; the relations below are between two such pairs.

## Main definitions

* `Manifold3.IsDiagramIsotopy g k H₁ H₂ w d d'`: the diagram `d'` is obtained from `d` by an
  isotopy.
* `Manifold3.IsHandleslide g k H₁ H₂ w d d'`: the diagram `d'` is obtained from `d` by a
  handleslide of the lower circles or of the upper circles.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The family `γ'` of circles is *isotopic* to the family `γ` in the surface `S` without the
points of `b`: there is a continuous one-parameter family of families of circles, for times
from `0` to `1`, which at time `0` consists of the circles of `γ` and at time `1` of the
circles of `γ'`, each up to its parametrisation, such that at every time every circle is a
simple closed curve in `S` off `b` and distinct circles are disjoint. -/
def IsCircleIsotopy (S b : Set M) {n : ℕ} (γ γ' : Fin n → Circle → M) : Prop :=
  ∃ F : Fin n → unitInterval × Circle → M, (∀ i, Continuous (F i)) ∧
    (∀ i, (range fun u => F i (0, u)) = range (γ i)) ∧
    (∀ i, (range fun u => F i (1, u)) = range (γ' i)) ∧
    ∀ t : unitInterval,
      (∀ i, IsEmbedding (fun u => F i (t, u)) ∧ (range fun u => F i (t, u)) ⊆ S \ b) ∧
        Pairwise fun i j => Disjoint (range fun u => F i (t, u)) (range fun u => F j (t, u))

/-- The family `γ'` of circles is obtained from the family `γ` by a *handleslide* in the surface
`S` without the points of `b`: for two different indices `i` and `j`, the two families consist
of the same circles except at `j`, and there is a pair of pants embedded in `S` off `b` whose
three boundary circles are, in some order, the circle `γ i`, the old circle `γ j` and the new
circle `γ' j`, and which meets no other circle of the family.  The pair of pants is the disc
with two holes: the closed disc of radius `3` without the open discs of radius `1 / 4` about
`0` and `1`. -/
def IsCircleHandleslide (S b : Set M) {n : ℕ} (γ γ' : Fin n → Circle → M) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ (∀ l, l ≠ j → range (γ' l) = range (γ l)) ∧
    ∃ P : C(discWithHoles 2, M), IsEmbedding P ∧ range P ⊆ S \ b ∧
      (∀ l, l ≠ i → l ≠ j → Disjoint (range P) (range (γ l))) ∧
      ({P '' {z | ‖(z : ℂ)‖ = 3}, P '' {z | ‖(z : ℂ)‖ = 1 / 4},
          P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set M)) =
        {range (γ i), range (γ j), range (γ' j)}

/-- The diagram `d' = (α', β')` is obtained from the diagram `d = (α, β)` by an *isotopy* of
pointed Heegaard diagrams of genus `g` with the `k` basepoints `w` on the Heegaard splitting
`(H₁, H₂)`: both are pointed Heegaard diagrams with these basepoints, the lower circles move
from those of `α` to those of `α'` and the upper circles from those of `β` to those of `β'`
through one-parameter families of simple closed curves in the Heegaard surface without the
basepoints, and at every time the lower circles are pairwise disjoint and the upper circles
are pairwise disjoint.  During the isotopy a lower circle may cross an upper circle in any way.

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: a diagram is the pair of its two families of circles, on a fixed Heegaard splitting with fixed basepoints, and enters through the images of its circles only; an isotopy is a continuous family of embedded circles, not of homeomorphisms of the surface; only the ends are asked to be pointed diagrams. -/
def IsDiagramIsotopy [T2Space M] (g k : ℕ) (H₁ H₂ : Set M) (w : Fin k → M)
    (d d' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)) : Prop :=
  IsPointedHeegaardDiagram g k H₁ H₂ d.1 d.2 w ∧ IsPointedHeegaardDiagram g k H₁ H₂ d'.1 d'.2 w ∧
    IsCircleIsotopy (H₁ ∩ H₂) (range w) d.1 d'.1 ∧ IsCircleIsotopy (H₁ ∩ H₂) (range w) d.2 d'.2

/-- The diagram `d' = (α', β')` is obtained from the diagram `d = (α, β)` by a *handleslide* of
pointed Heegaard diagrams of genus `g` with the `k` basepoints `w` on the Heegaard splitting
`(H₁, H₂)`: both are pointed Heegaard diagrams with these basepoints, and either the upper
circles are the same and one lower circle `α j` is replaced by a circle `α' j` such that some
other lower circle `α i`, the circle `α j` and the circle `α' j` bound a pair of pants in the
Heegaard surface without the basepoints that meets no other lower circle (a handleslide of the
lower circles), or the same holds with the two families exchanged (a handleslide of the upper
circles).

See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: a diagram is the pair of its two families of circles, on a fixed Heegaard splitting with fixed basepoints, and enters through the images of its circles only; either family may be slid. -/
def IsHandleslide [T2Space M] (g k : ℕ) (H₁ H₂ : Set M) (w : Fin k → M)
    (d d' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)) : Prop :=
  IsPointedHeegaardDiagram g k H₁ H₂ d.1 d.2 w ∧ IsPointedHeegaardDiagram g k H₁ H₂ d'.1 d'.2 w ∧
    (((∀ l, range (d'.2 l) = range (d.2 l)) ∧
        IsCircleHandleslide (H₁ ∩ H₂) (range w) d.1 d'.1) ∨
      ((∀ l, range (d'.1 l) = range (d.1 l)) ∧
        IsCircleHandleslide (H₁ ∩ H₂) (range w) d.2 d'.2))

end Manifold3
