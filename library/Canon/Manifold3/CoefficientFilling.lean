/-
Dehn filling of the interior of a 3-manifold with boundary tori, with a coefficient at each torus.
-/
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.DehnFilling
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Dehn filling with coefficients

Let `M` be a 3-manifold with boundary whose boundary consists of the tori `T₁, …, T_k`, each with
two generators `mᵢ`, `lᵢ` of its fundamental group, as given by `T : Manifold3.BoundaryTori M k`.
A tuple of coefficients assigns to each torus a pair `(α, β)` of coprime integers or the symbol
`∞`. The manifold with these coefficients is the interior of the manifold obtained from `M` by
attaching a solid torus along each torus whose coefficient is a pair `(α, β)`, the meridian of
the solid torus being glued onto a curve of the class `α mᵢ + β lᵢ`; nothing is attached at the
tori with coefficient `∞`.

## Main definitions

* `Manifold3.BoundaryTori.IsFilling T d X`: the space `X` is the manifold with coefficients `d`.

## Implementation notes

The manifold is determined up to homeomorphism only, so it is given by a relation, which holds
for a whole homeomorphism class of spaces. A coefficient is an element of `OnePoint (ℤ × ℤ)`,
the pairs of integers together with the point `∞`. The attaching is `Manifold3.IsDehnFilling`,
for the family of the tori whose coefficient is not `∞`, and the slopes are the curves
`Manifold3.BoundaryTori.curve`.
-/

namespace Manifold3

universe u

/-- `T.IsFilling d X` says that the space `X` is the manifold `M_{d₁, …, d_k}` obtained by Dehn
filling from the interior of `M`, a 3-manifold with boundary whose boundary tori `T₁, …, T_k`,
each with its generators `mᵢ` and `lᵢ`, are given by `T`. Each coefficient `d i` is either the
symbol `∞` or a pair `(α, β)` of coprime integers. A solid torus is attached to `M` along each
boundary torus `Tᵢ` whose coefficient is a pair `(α, β)`, so that a meridian of the solid torus
is glued onto the curve `T.curve i α β` of the class `α mᵢ + β lᵢ`, and nothing is attached at
the tori with coefficient `∞`, which stay in the boundary of the resulting manifold `W`. The
space `X` is homeomorphic to the interior of `W`, the complement of its boundary. When every
coefficient is `∞`, this is the interior of `M` itself. No space satisfies the relation when
some pair is not coprime, or when `M` is not Hausdorff and second countable.

See more: thurston-gt3m-notes p.67
See more: thurston-gt3m-notes p.68
See more: thurston-gt3m-notes p.68
Convention: `M` is the source's compact manifold with boundary, and compactness is not assumed; the generators are the coordinate circles of the tori of `T`; coefficients lie in `OnePoint (ℤ × ℤ)`; the relation holds for the spaces homeomorphic to the manifold, for none if some pair is not coprime. -/
def BoundaryTori.IsFilling {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (T : BoundaryTori M k)
    (d : Fin k → OnePoint (ℤ × ℤ)) (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ p : {i // d i ≠ OnePoint.infty} → ℤ × ℤ,
    (∀ i, d i.1 = p i ∧ IsCoprime (p i).1 (p i).2) ∧
    ∃ (W : Type u) (_ : TopologicalSpace W),
      IsDehnFilling M (fun i : {i // d i ≠ OnePoint.infty} => Set.range (T.torus i))
        (fun i => T.curve i (p i).1 (p i).2) W ∧
      Nonempty (X ≃ₜ ↥(TopManifold.boundary 3 W)ᶜ)

end Manifold3
