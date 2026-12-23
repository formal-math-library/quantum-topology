/-
Doubly-pointed Heegaard diagrams.
-/
import Canon.Manifold3.HeegaardDiagram

/-!
# Doubly-pointed Heegaard diagrams

A doubly-pointed Heegaard diagram of a closed three-manifold is a Heegaard diagram together
with two distinct points of the Heegaard surface off all the attaching circles.  Such diagrams
present knots: the two points are joined by an arc off the lower circles, pushed into the lower
handlebody, and by an arc off the upper circles, pushed into the upper handlebody.

## Main definitions

* `Manifold3.IsDoublyPointedHeegaardDiagram g H₁ H₂ α β w z`: the circles `α`, `β` and the
  points `w`, `z` form a doubly-pointed Heegaard diagram of genus `g` on the Heegaard splitting
  `(H₁, H₂)`.

The predicate is built on `Manifold3.IsHeegaardDiagram`; the tests link it with the pointed
Heegaard diagrams and with the Heegaard diagrams compatible with a knot of the library.
-/

open Set

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The closed curves `α 0, …, α (g - 1)` and `β 0, …, β (g - 1)` and the points `w` and `z`
form a *doubly-pointed Heegaard diagram* of genus `g` on the Heegaard splitting `(H₁, H₂)` of
the space `M`.

This means two things.  First, the curves form a Heegaard diagram on the splitting: `(H₁, H₂)`
is a Heegaard splitting of genus `g`, so that `M` is cut along the Heegaard surface `H₁ ∩ H₂`
into two handlebodies, and the `α i` are attaching circles of the handlebody `H₁` and the `β j`
attaching circles of the handlebody `H₂`.  Second, `w` and `z` are two different points of the
Heegaard surface, and neither of them lies on any of the curves `α i`, `β j`.

The curves `α i` may meet the curves `β j`, and nothing links the two points with the curves
beyond this.

See more: ozsvath-szabo-knot-invariants p.8
Convention: no orientation is part of the data, as no clause uses one; the diagram is given on a Heegaard splitting `(H₁, H₂)` of a Hausdorff space, which is then a closed connected three-manifold, with surface `H₁ ∩ H₂`; the circles are parametrised, but only their images are used. -/
def IsDoublyPointedHeegaardDiagram [T2Space M] (g : ℕ) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) (w z : M) : Prop :=
  IsHeegaardDiagram g H₁ H₂ α β ∧
    w ∈ (H₁ ∩ H₂) \ ((⋃ i, range (α i)) ∪ ⋃ j, range (β j)) ∧
    z ∈ (H₁ ∩ H₂) \ ((⋃ i, range (α i)) ∪ ⋃ j, range (β j)) ∧ w ≠ z

end Manifold3
