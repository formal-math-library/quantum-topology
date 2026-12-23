import Canon.Topology.MappingTorus
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Mapping tori of diffeomorphisms as oriented manifolds

The mapping torus of a diffeomorphism `f` of a manifold `S` is again a manifold: the quotient
map `S × ℝ → MappingTorusB f` is a covering map whose deck transformations
`(x, t) ↦ (f ^ n x, t + n)` are diffeomorphisms, so the quotient has exactly one smooth
structure for which the quotient map is a local diffeomorphism.  If `S` is oriented and `f`
preserves the orientation, the product orientation of `S × ℝ` descends as well.

Following the convention of this library for cut-and-paste constructions, this file does not
put these structures on the quotient but says when a given oriented manifold `M` *is* the
mapping torus of `f`, and which maps `S × ℝ → M` exhibit it as such.

The mapping torus without orientations is `Manifold3.IsMappingTorusQuotient`, in
`Canon.Manifold3.MappingTorusQuotient`, which says of a map `q : S × ℝ → M` that it is the
projection onto the mapping torus of `f`.  The notions of this file are its oriented form:
`IsMappingTorusMap oS f oM q` holds exactly when `q` is such a projection and carries the
product orientation of `S × ℝ` to the orientation `oM`.

## Main definitions

* `Manifold3.IsMappingTorusMap oS f oM q`: the map `q : S × ℝ → M` is the quotient map onto the
  mapping torus of `f`, up to a homeomorphism onto `M`, and is compatible with the smooth
  structures and the orientations.
* `Manifold3.IsMappingTorus oS f oM`: the manifold `M`, oriented by `oM`, is the mapping torus
  of the diffeomorphism `f` of the manifold `S`, oriented by `oS`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold3

/-- The standard orientation of the real line, in which the vector `1` is positive. -/
def realLine : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

variable {E₂ H₂ E H : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The map `q : S × ℝ → M` exhibits the oriented manifold `M` as the mapping torus of the
diffeomorphism `f` of the oriented manifold `S`: it is the quotient map `MappingTorusB.mk` onto
the topological mapping torus of `f` followed by a homeomorphism onto `M`, it is a smooth local
diffeomorphism, and it carries the product orientation of `S × ℝ` to the orientation of `M`,
the real line having its standard orientation.  In particular `q (f x, t + 1) = q (x, t)`. -/
def IsMappingTorusMap (oS : Manifold.Orientation J S) (f : S ≃ₘ^∞⟮J, J⟯ S)
    (oM : Manifold.Orientation I M) (q : S × ℝ → M) : Prop :=
  (∃ e : MappingTorusB f.toHomeomorph ≃ₜ M, q = e ∘ MappingTorusB.mk f.toHomeomorph) ∧
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q ∧ (oS.prod realLine).Preserves oM q

/-- The oriented manifold `M` **is the mapping torus** of the diffeomorphism `f` of the oriented
manifold `S`: some map `S × ℝ → M` is, up to a homeomorphism from the topological mapping torus
of `f` onto `M`, the quotient map of the mapping torus, and this map is a smooth local
diffeomorphism which carries the product orientation of `S × ℝ` to the orientation of `M`.
Here `ℝ` has its standard orientation.

This is the oriented form of `Manifold3.IsMappingTorusQuotient`, which says of a given map, and
without any orientation, that it is the projection onto the mapping torus: `M` is the mapping
torus of `f` in the present sense when some such projection carries the product orientation of
`S × ℝ` to the orientation of `M`.

Nothing is assumed of `f`, but the condition forces `f` to preserve the orientation of `S`.

See more: bonahon-liu-quantum-teichmuller-representations p.33
See more: bonahon-liu-quantum-teichmuller-representations p.32
Convention: as in the source (p.32), `S` is oriented and `f` preserves orientation; the mapping torus has the orientation of `S × ℝ`, `S` first, the line second; `(x, 0)` is glued to `(f x, 1)`; gluing `(x, 1)` to `(f x, 0)` gives the mapping torus of the inverse of `f`, this one with orientation reversed. -/
def IsMappingTorus (oS : Manifold.Orientation J S) (f : S ≃ₘ^∞⟮J, J⟯ S)
    (oM : Manifold.Orientation I M) : Prop :=
  ∃ q : S × ℝ → M, IsMappingTorusMap oS f oM q

end Manifold3
