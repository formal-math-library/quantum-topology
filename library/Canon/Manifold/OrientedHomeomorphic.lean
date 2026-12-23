/-
Homeomorphisms between oriented manifolds that respect the orientations.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Orientation-preserving homeomorphisms

A homeomorphism of oriented manifolds need not have a differential, so its effect on orientations
has to be read off in another way, namely from its local degree.  Near an interior point, and in
charts, the homeomorphism should deform to an invertible linear map that matches the two
orientations, while no other point ever meets the image of the given one during the deformation.
Every manifold considered here is finite-dimensional.

## Main definitions

* `Manifold.Orientation.HomeomorphPreserves a b f`: the homeomorphism `f` takes the orientation `a`
  of its source to the orientation `b` of its target.
-/

open scoped Manifold Topology
open Module

namespace Manifold

variable {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {A : Type*}
  [TopologicalSpace A] {J : ModelWithCorners ℝ X A} {P : Type*}
  [TopologicalSpace P] [ChartedSpace A P]
  [IsManifold J 1 P]

variable {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {B : Type*}
  [TopologicalSpace B] {K : ModelWithCorners ℝ Y B} {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace B Q]
  [IsManifold K 1 Q]

/-- A homeomorphism `f : P ≃ₜ Q` of finite-dimensional oriented manifolds preserves orientation
when its local degree is `+1` at every interior point `m` of `P`.  No differentiability of `f` is
assumed.

In detail, write `φ` and `ψ` for the preferred charts at `m` and at `f m`, with values in the model
vector spaces.  There should exist:

* a linear isomorphism `T` between the tangent spaces at `m` and at `f m` that turns the
  orientation `a` at `m` into the orientation `b` at `f m`;
* a neighbourhood `U` of `m` inside the domain of `φ`, which `f` maps into the domain of `ψ`;
* a map `G` that is continuous on `U × [0, 1]`.

For each `x` in `U` we ask that `G (x, 0) = ψ (f x)` and `G (x, 1) - ψ (f m) = T (φ x - φ m)`, and
that for each `t` in `[0, 1]` one has `G (x, t) = ψ (f m)` exactly when `x = m`.

Thus `G` deforms `ψ ∘ f`, near `m`, to an affine isomorphism with linear part `T`, and `m` remains
the only point over `ψ (f m)` throughout.

See more: standard textbooks
Convention: the local degree is taken through a homotopy to a linear isomorphism, which for a homeomorphism is the same as asking that it carry local orientation classes to local orientation classes; nothing is asked at boundary points. -/
def Orientation.HomeomorphPreserves
    [FiniteDimensional ℝ X]
    (a : Orientation J P) (b : Orientation K Q)
    (f : P ≃ₜ Q) : Prop :=
  ∀ m : P, J.IsInteriorPoint m →
    ∃ T : TangentSpace J m ≃ₗ[ℝ] TangentSpace K (f m),
    ∃ U : Set P, ∃ G : P × ℝ → Y,
      _root_.Orientation.reindex ℝ (TangentSpace K (f m))
          (finCongr T.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ X)) T (a.toFun m)) =
        b.toFun (f m) ∧
      U ∈ 𝓝 m ∧ U ⊆ (extChartAt J m).source ∧
      Set.MapsTo f U (extChartAt K (f m)).source ∧
      ContinuousOn G (U ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ U, G (x, 0) = extChartAt K (f m) (f x) ∧
        G (x, 1) - extChartAt K (f m) (f m) =
          T (extChartAt J m x - extChartAt J m m) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          G (x, t) = extChartAt K (f m) (f m) ↔ x = m

end Manifold
