/-
The mapping torus of a diffeomorphism, as a relation between the diffeomorphism and a manifold.
-/
import Canon.Manifold3.MappingTorusQuotient

/-!
# The mapping torus of a diffeomorphism

The integers act on `S × ℝ` through a diffeomorphism `f` of the manifold `S`: the integer `n`
sends `(x, t)` to `(f ^ n x, t + n)`.  The action is free, and the quotient of `S × ℝ` by it is
a manifold of one dimension more than `S`, the mapping torus of `f`; for a surface it is a
three-manifold.

As elsewhere in this library, the quotient is not made into a manifold by a construction:
this file says when a given manifold *is* the mapping torus of `f`.

## Main definition

* `Manifold3.IsMappingTorusOf I f M`: the manifold `M` is the mapping torus of the
  diffeomorphism `f`.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {E₂ H₂ E H : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The manifold `M` is the **mapping torus** of the diffeomorphism `f` of the manifold `S`:
it is the quotient of `S × ℝ` by the action of the integers in which `n` sends `(x, t)` to
`(f ^ n x, t + n)`.  This means that some map `S × ℝ → M` is the projection onto that quotient
(`Manifold3.IsMappingTorusQuotient`): a surjective local diffeomorphism that identifies two
points exactly when an integer carries one to the other, and that induces a homeomorphism from
the quotient space onto `M`.

See more: bonahon-liu-quantum-teichmuller-representations p.33
See more: atiyah-tqft-1988 p.7
See more: bonahon-liu-quantum-teichmuller-representations p.33
Convention: `S` is any smooth manifold and `f` any diffeomorphism of it; in the source `S` is a surface and `f` preserves orientation, and then `M` is a three-manifold.  No orientation is part of the relation. -/
def IsMappingTorusOf (I : ModelWithCorners ℝ E H) [IsManifold J ∞ S] (f : S ≃ₘ^∞⟮J, J⟯ S)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Prop :=
  ∃ q : S × ℝ → M, IsMappingTorusQuotient I f q

end Manifold3
