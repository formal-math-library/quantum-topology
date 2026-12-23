import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Isomorphisms of points that come from a subalgebra

For a stack with closed diagonal an isomorphism of two points over an ordinary algebra is defined
over each subalgebra over which the points are.  Edges of points over an injective map of ordinary
algebras are then cartesian, and along an affine map to the stack, as along its graphs, they lift.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasCartesianInjections Y`: edges over injective maps are cartesian.
* `SatakeTheory.CoarseFunctor.LiftsInjections π p`: edges over injective maps lift along `π`.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k]

/-- Edges of points of `Y` over injective maps of ordinary algebras are cartesian: isomorphisms of
points come from a subalgebra as soon as the points do. -/
def HasCartesianInjections (Y : Prestack k) : Prop :=
  ∀ {a a' b : DiscretePoint Y.proj} (u : Edge a.pt b.pt) (u' : Edge a'.pt b.pt) (β : a.R ⟶ a'.R),
    β ≫ DiscretePoint.hom u' = DiscretePoint.hom u →
      Function.Injective (DiscretePoint.hom u').hom →
        ∃ θ : Edge a.pt a'.pt, DiscretePoint.hom θ = β ∧ Nonempty (Edge.CompStruct θ u' u)

/-- Edges of points over injective maps of ordinary algebras lift along `π`, up to homotopy and
with given target. -/
def LiftsInjections {P Q : SSet.{u + 1}} (π : Q ⟶ P) (p : P ⟶ animatedAlgebras k) : Prop :=
  ∀ (v : DiscretePoint p) (z : DiscretePoint (π ≫ p)) (a : Edge v.pt (π.app _ z.pt)),
    Function.Injective (DiscretePoint.hom (x := v) (y := z.map π rfl) a).hom →
      ∃ (z₀ : Q _⦋0⦌) (h : π.app _ z₀ = v.pt) (e : Edge z₀ z.pt),
        Nonempty (Edge.CompStruct (Edge.id v.pt) ((e.map π).ofEq h rfl) a)

end SatakeTheory.CoarseFunctor
