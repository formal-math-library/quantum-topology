/-
Oriented connected sums of smooth manifolds, as a relation.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Oriented connected sums

## Main definition

* `Manifold3.IsConnectedSum oM oN oP`: the oriented smooth manifold `(P, oP)` is an oriented
  connected sum of the oriented smooth manifolds `(M, oM)` and `(N, oN)`.

The notion is a relation between three oriented manifolds and not a construction: it says that
`P` is covered by a copy of `M` minus a point and a copy of `N` minus a point, which overlap in
a punctured ball, and the two punctured balls are matched by the inversion in the unit sphere.
Existence of a sum and its uniqueness up to orientation preserving diffeomorphism are theorems
about the relation, not part of it.

The definition is stated for manifolds of any dimension modelled on a real inner product space,
with or without boundary; the three manifolds share one model.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- `IsConnectedSum oM oN oP` says that the oriented smooth manifold `(P, oP)` is an **oriented
connected sum** of the oriented smooth manifolds `(M, oM)` and `(N, oN)`.

In full: there are smooth open embeddings `i₁ : E → M` and `i₂ : E → N` of the model vector
space (injective local diffeomorphisms: the two balls), open subsets `U₁` and `U₂` of `P` and maps
`k₁ : P → M`, `k₂ : P → N` such that

* for some orientation of `E`, the first ball `i₁` preserves orientation and the second ball
  `i₂` reverses it;
* `k₁` maps `U₁` diffeomorphically onto `M` minus the centre `i₁ 0` of the first ball and preserves
  orientation there, and likewise `k₂` maps `U₂` onto `N` minus the centre `i₂ 0` of the second
  ball;
* `U₁` and `U₂` cover `P`;
* the part of `U₁` that lies in `U₂` is the punctured ball `i₁ (E ∖ {0})`;
* on that punctured ball the two copies are matched by the inversion in the unit sphere: the point
  that is `i₁ x` in `M` is `i₂ (x / ‖x‖²)` in `N`.

So `P` is `M` minus the open unit ball `i₁ (ball 0 1)` glued to `N` minus the open unit ball
`i₂ (ball 0 1)` along the unit spheres by `i₁ x ↦ i₂ x`.  In dimension zero the balls are points and
the spheres are empty: the sum of two single points is the empty manifold.

See more: fnop-foundations-four-manifolds p.31
See more: meilhan-borromean-casson p.2
Convention: smooth form: the two balls are charts on the whole model space `E`, glued by the inversion in the unit sphere, compared against any orientation of `E`; for `E` of infinite dimension, outside the sources' domain, `Module.finrank ℝ E` is 0 and orientations are locally constant signs. -/
def IsConnectedSum (oM : Manifold.Orientation I M) (oN : Manifold.Orientation I N)
    (oP : Manifold.Orientation I P) : Prop :=
  ∃ (i₁ : E → M) (i₂ : E → N) (U₁ U₂ : Set P) (k₁ : P → M) (k₂ : P → N),
    IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁ ∧ Function.Injective i₁ ∧
    IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂ ∧ Function.Injective i₂ ∧
    (∃ oE : Orientation ℝ E (Fin (Module.finrank ℝ E)),
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁ ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂) ∧
    IsOpen U₁ ∧ IsLocalDiffeomorphOn I I ∞ k₁ U₁ ∧ Set.BijOn k₁ U₁ {i₁ 0}ᶜ ∧
    IsOpen U₂ ∧ IsLocalDiffeomorphOn I I ∞ k₂ U₂ ∧ Set.BijOn k₂ U₂ {i₂ 0}ᶜ ∧
    (∀ p ∈ U₁, oP.PreservesAt oM k₁ p) ∧ (∀ p ∈ U₂, oP.PreservesAt oN k₂ p) ∧
    U₁ ∪ U₂ = Set.univ ∧ k₁ '' (U₁ ∩ U₂) = i₁ '' {0}ᶜ ∧
    ∀ p ∈ U₁ ∩ U₂, ∀ x : E, k₁ p = i₁ x → k₂ p = i₂ (EuclideanGeometry.inversion 0 1 x)

end Manifold3
