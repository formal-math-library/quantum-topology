/-
Incompressible and π₁-injective surfaces in 3-manifolds.
-/
import Canon.Surface.Curve
import Canon.Surface.ProjectivePlane
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.UnitInterval

/-!
# Incompressible surfaces

A surface in a 3-manifold `M` is handled as a subset `S : Set M` of a topological space, so
that the notions below apply to charted spaces, to open complements and to compact pieces taken
as subtypes alike.  Incompressibility carries its setting with it: `M` is a topological
3-manifold, possibly with boundary (`TopManifold.IsTopologicalManifold 3 M`), and `S`, with the
subspace topology, is a surface (`TopManifold.IsTopologicalManifold 2 S`), not empty and closed in
`M`, whose boundary points are boundary points of `M`.  The surface may have several components:
the three excluded surfaces are excluded as components, and the loop condition is that of the
whole surface.  The surface may lie in the boundary of `M`.  Two-sidedness (`Manifold3.IsTwoSided S`) and local flatness
(`TopManifold.IsProperSubmanifold 3 2 S`) are separate hypotheses.

The closed disc `D²` is `Metric.closedBall (0 : ℂ) 1` and its boundary circle is the set of its
points of norm `1`.  The 2-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 3)`, and a
projective plane is a space with `Surface.IsProjectivePlane`, a quotient of that sphere whose
fibres are the pairs of antipodal points.

## Main definitions

* `Manifold3.IsLoopIncompressible S`: the loop condition. Whenever an embedded disc of `M` meets
  `S` exactly in its boundary circle, that circle bounds an embedded disc in `S`.
* `Manifold3.IsIsotopicIntoBoundary S`: `S` moves into the boundary of `M` through embeddings
  that keep the boundary of `S` in the boundary of `M`.
* `Manifold3.IsIncompressible S`: `M` is a 3-manifold, `S` is a nonempty closed subset of `M`
  that is a surface with `∂S ⊂ ∂M`, no component of which is a 2-sphere, a projective plane or a
  disc that is isotopic into the boundary of `M`, and it satisfies the loop condition.
* `Manifold3.IsPi1Injective S`: the inclusion of `S` is injective on fundamental groups at every
  base point.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The loop condition for a subset `S` of a space `M`: for every topological embedding `d` of
the closed disc `D²` into `M` that meets `S` exactly along the boundary circle
(`d ⁻¹' S = ∂D²`), the boundary circle of `d`, a simple closed curve of `S`, bounds a disc in
`S`: it is the boundary circle of a topologically embedded closed disc of `S`
(`Surface.BoundsDisk`, read in `S` with its subspace topology). -/
def IsLoopIncompressible (S : Set M) : Prop :=
  ∀ d : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding d →
    d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} →
    Surface.BoundsDisk (X := ↥S)
      (Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}))

/-- A subset `S` of a space `M` *is isotopic into the boundary* of `M` if its inclusion moves
into the boundary through embeddings under which the boundary of `S` stays in the boundary of
`M`: there is a continuous map `h : S × [0,1] → M` such that every `h (·, t)` is a topological
embedding of `S`, `h (s, 0) = s` for all `s`, the last embedding `h (·, 1)` maps `S` into the
boundary `∂M` of `M` as a 3-manifold, and `h (s, t)` lies in `∂M` for all `t` whenever `s` is a
boundary point of `S` as a 2-manifold. -/
def IsIsotopicIntoBoundary (S : Set M) : Prop :=
  ∃ h : S × unitInterval → M, Continuous h ∧ (∀ t, Topology.IsEmbedding fun s : S => h (s, t)) ∧
    (∀ s : S, h (s, 0) = s) ∧ (∀ s : S, h (s, 1) ∈ TopManifold.boundary 3 M) ∧
    ∀ s : S, s ∈ TopManifold.boundary 2 S → ∀ t, h (s, t) ∈ TopManifold.boundary 3 M

/-- A surface `S` in a 3-manifold `M`, with `∂S ⊂ ∂M`, is *incompressible* if none of its
components is a 2-sphere, a projective plane or a disc that can be pushed into the boundary of
`M`, and if every loop on `S` that bounds a disc in the complement of `S` also bounds a disc in
`S`.  The surface may have several components, like the boundary of a 3-manifold with
incompressible boundary; the loop condition is that of the whole of `S`.

In detail, for a subset `S` of a space `M`: the space `M` is a topological manifold of dimension
3, possibly with boundary; the set `S`, with the subspace topology, is a topological manifold of
dimension 2, possibly with boundary; every boundary point of `S` is a boundary point of `M`; `S`
is closed in `M` and not empty; for every point `x` of `S` the component `C` of `x` in `S` is not
homeomorphic to the unit sphere of `ℝ³`, it is not a projective plane
(`Surface.IsProjectivePlane`), and it is not a closed disc that is isotopic into the boundary of
`M` (`Manifold3.IsIsotopicIntoBoundary C`); and for every topological embedding `d` of the closed
disc `D²` into `M` that meets `S` exactly along the boundary circle, that circle, a simple closed
curve of `S`, is the boundary circle of a topologically embedded closed disc of `S`.

A disc may meet the boundary of `M` off its own boundary circle: it is excluded only if it can
be moved into the boundary, as a disc contained in the boundary can by the constant isotopy.

See more: thurston-gt3m-notes p.82
Convention: a surface may be disconnected but not empty, and the excluded surfaces are excluded as components; false outside the source's domain: if M is not a 3-manifold or S not a nonempty surface, closed in M, with ∂S ⊂ ∂M, or a component is a 2-sphere, a projective plane or a disc isotopic into ∂M through embeddings keeping its boundary in ∂M; discs are topologically embedded. -/
def IsIncompressible (S : Set M) : Prop :=
  TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsTopologicalManifold 2 S ∧
    (∀ x : S, x ∈ TopManifold.boundary 2 S → (x : M) ∈ TopManifold.boundary 3 M) ∧
    IsClosed S ∧ S.Nonempty ∧
    (∀ x ∈ S, ¬ Nonempty
      (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    (∀ x ∈ S, ¬ Surface.IsProjectivePlane (connectedComponentIn S x)) ∧
    (∀ x ∈ S, ¬ (Nonempty (connectedComponentIn S x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
      IsIsotopicIntoBoundary (connectedComponentIn S x))) ∧
    IsLoopIncompressible S

/-- A subset `S` of a space `M` is *π₁-injective* if, for every base point `x` of `S`, the
homomorphism `π₁(S, x) → π₁(M, x)` induced by the inclusion of `S` (with its subspace topology)
is injective.  Base points range over all of `S`, so every path component of `S` is tested.

See more: thurston-gt3m-notes p.82 ; purcell-hyperbolic-knot-theory p.164 -/
def IsPi1Injective (S : Set M) : Prop :=
  ∀ x : S, Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x)

end Manifold3
