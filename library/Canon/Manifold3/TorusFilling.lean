/-
Dehn filling of a space along a parametrised embedded torus, with the slope given by two integers.
-/
import Canon.Topology.ThreeManifold.TuraevViro.Growth

/-!
# Dehn filling along an embedded torus with slope `p/q`

A parametrisation `e : S¹ × S¹ → M` of a torus in `M` names its slopes by pairs of coprime
integers: `(p, q)` is the class of the curve `u ↦ e (u ^ p, u ^ q)`.  Filling `M` along the torus
with this slope attaches a solid torus whose meridian goes onto that curve.

## Main definition

* `Manifold3.IsTorusFilling e p q N`: the space `N` is a Dehn filling of `M` along the embedded
  torus `e` with slope `p/q`.
-/

namespace Manifold3

/-- The space `N` is a **Dehn filling of `M` along the embedded torus `e` with slope `p/q`**: the
map `e` is a topological embedding, and `N` is homeomorphic to `M` with a solid torus `S¹ × D²`
attached by `e ∘ φ`, for some homeomorphism `φ` of the torus that takes the meridian `{1} × ∂D²`
onto the curve `u ↦ (u ^ p, u ^ q)`.  So that curve, of class `p` times the first generator plus
`q` times the second, bounds a disc in `N`.

Such a `φ` exists only for coprime `p` and `q`; for other pairs no space is such a filling.

See more: purcell-hyperbolic-knot-theory p.119
See more: kegel-legendrian-knot-complement p.4
Convention: the torus may be any embedded torus of any space, not only a boundary component of a 3-manifold, where the notion is `Manifold3.IsDehnFilling`; the slope is given by the representative `u ↦ (u ^ p, u ^ q)` of its class, and `(-p, -q)` gives the same slope. -/
def IsTorusFilling {M : Type*} [TopologicalSpace M] (e : Circle × Circle → M) (p q : ℤ)
    (N : Type*) [TopologicalSpace N] : Prop :=
  ∃ (he : Topology.IsEmbedding e) (φ : (Circle × Circle) ≃ₜ (Circle × Circle)),
    (∀ u : Circle, φ (1, u) = (u ^ p, u ^ q)) ∧
      Nonempty (N ≃ₜ DehnFilling fun _ : Unit =>
        (⟨e, he.continuous⟩ : C(Circle × Circle, M)).comp
          (φ : C(Circle × Circle, Circle × Circle)))

end Manifold3
