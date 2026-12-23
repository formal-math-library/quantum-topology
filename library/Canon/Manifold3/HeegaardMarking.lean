/-
Markings of Heegaard splittings of oriented three-manifolds.
-/
import Canon.Manifold3.Handlebody
import Canon.Manifold.Orientation.LocalSign

/-!
# Markings of Heegaard splittings

A marking compares a genus `g` splitting `(U, V)` of an oriented three-manifold with the standard
model: it is a homeomorphism of the first piece with the standard handlebody which matches the
Heegaard surface with the boundary surface of the model and respects orientations.

The model is `Manifold3.handlebody g ⊆ ℂ × ℝ`.  It is oriented as a subset of space by the
coordinates `(x, y, z) ↦ (x + y i, z)`.  The identification is only a homeomorphism, so that
orientations are compared by the local sign of its inverse on the open handlebody.

## Main definitions

* `Manifold3.modelPoint`: the point of `ℂ × ℝ` with given coordinates in space.
* `Manifold3.HeegaardMarking o g U V`: the markings of the pair `(U, V)` with respect to `o`.
-/

open scoped Manifold

namespace Manifold3

/-- The point `(x + y i, z)` of `ℂ × ℝ` with the coordinates `(x, y, z)`. -/
def modelPoint (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ := (⟨p 0, p 1⟩, p 2)

/-- A marking of genus `g` of the pair `(U, V)` with respect to the orientation `o` of the
three-manifold: a homeomorphism of `U` onto the standard handlebody of genus `g` under which
`U ∩ V` corresponds to the boundary surface of the handlebody and which preserves orientation on
the open handlebody, in the sense that every map of space which inverts it there has local sign
`1` at each point over the open handlebody.  The pair is meant to be a Heegaard splitting, and
then the marking identifies the Heegaard surface with the standard surface of genus `g`.

See more: standard textbooks
Convention: a marking is a homeomorphism of the first piece with the standard handlebody, taken as a map and not up to isotopy; the model has the orientation of the coordinates `(x, y, z) ↦ (x + y i, z)`; the definition is kept for every pair of subsets, the splitting being asked where it is used. -/
structure HeegaardMarking {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (g : ℕ) (U V : Set M) where
  /-- The identification of the first piece with the standard handlebody. -/
  toModel : U ≃ₜ handlebody g
  /-- The common surface goes exactly to the boundary surface of the model. -/
  mem_iff : ∀ x : U, (x : M) ∈ V ↔ (toModel x : ℂ × ℝ) ∈ frontier (handlebody g)
  /-- The identification preserves orientation on the open handlebody. -/
  hasLocalSign : ∀ f : EuclideanSpace ℝ (Fin 3) → M,
    (∀ (p : EuclideanSpace ℝ (Fin 3)) (hp : modelPoint p ∈ handlebody g),
      f p = toModel.symm ⟨modelPoint p, hp⟩) →
    ∀ p, modelPoint p ∈ interior (handlebody g) → o.HasLocalSign f p 1

end Manifold3
