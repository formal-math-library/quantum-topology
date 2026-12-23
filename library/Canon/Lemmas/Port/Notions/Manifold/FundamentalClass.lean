import Canon.Lemmas.Port.Notions.Manifold.SingularHomology
import Canon.Lemmas.Port.Manifold.Topological

/-!
# Fundamental classes of closed manifolds

A fundamental class of a closed `n`-manifold has, over each of its connected components, a free
generator of that component's top homology as its part; it exists exactly when the manifold is
orientable, and choices of it are the orientations. The oriented notion on the level of chains,
for smooth manifolds with boundary, is `IsFundamentalCycle` of `Port.Manifold.FundamentalCycle`.
-/

namespace Port

/-- `g` is a fundamental class of the closed `n`-manifold `X`: for the component `C` of every point
it is the sum of a free generator of `Hₙ(C; ℤ)` and a class of the complement of `C`, both mapped
to `Hₙ(X; ℤ)` by the inclusions.

-/
def IsFundamentalClass (n : ℕ) (X : Type) [TopologicalSpace X] (g : singularHomology n X) :
    Prop :=
  IsClosedTopologicalManifold n X ∧ ∀ x : X,
    ∃ (a : singularHomology n (connectedComponent x))
      (b : singularHomology n ((connectedComponent x)ᶜ : Set X)),
      singularHomologyMap n ⟨Subtype.val, continuous_subtype_val⟩ a +
          singularHomologyMap n ⟨Subtype.val, continuous_subtype_val⟩ b = g ∧
        Function.Bijective fun k : ℤ => k • a

end Port
