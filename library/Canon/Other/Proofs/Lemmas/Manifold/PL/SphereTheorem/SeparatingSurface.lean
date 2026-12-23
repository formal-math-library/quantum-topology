import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Surfaces with a separating lift

A closed connected piece of a level of a function affine on the faces of a polyhedron in a
3-manifold, over which some compact connected piece of a covering space separates it into two
sides, neither of them compact and free of the boundary, the sides being those of the level.
Nested cuts give such a surface and compression turns it into a sphere.
-/

open Set Topology
open scoped Manifold

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polyhedron `K` is carried into `M` by `ρ`. The surface `S` is a compact connected piece,
open in it, of the level zero of the function with vertex values `P`, in the interior of `K`. It
has a lift, the zero set of `h`, on which `h` has the signs of that function and which separates
the covering space into two large sides. -/
structure IsSeparatingSurface (p : X → M) (K : Geometry.SimplicialComplex ℝ E) (ρ : E → M)
    (P : E → ℝ) (S : Set E) (h : X → ℝ) : Prop where
  finite : K.faces.Finite
  manifold : IsPLManifoldSet 3 K.space
  isPLMapOn : IsPLMapOn (𝓡∂ 3) ρ K.space
  injOn : InjOn ρ K.space
  isOpen_interior : IsOpen (ρ '' (K.space \ plBoundary 3 K.space))
  interior_off_boundary : Disjoint (ρ '' (K.space \ plBoundary 3 K.space)) ((𝓡∂ 3).boundary M)
  ne_zero : ∀ s ∈ K.faces, ∀ v ∈ s, P v ≠ 0
  exists_isOpen : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}
  isCompact : IsCompact S
  isConnected : IsConnected S
  subset_interior : Disjoint S (plBoundary 3 K.space)
  continuous : Continuous h
  isCompact_zero : IsCompact {z | h z = 0}
  isConnected_zero : _root_.IsConnected {z | h z = 0}
  image_zero : p '' {z | h z = 0} = ρ '' S
  sign_eq : ∀ z, h z = 0 → ∀ᶠ w in 𝓝 z, ∀ y ∈ K.space, ρ y = p w →
    SignType.sign (h w) = SignType.sign (vertexMap K P y)
  large_pos : IsCompact {z | 0 ≤ h z} → ∃ z, 0 ≤ h z ∧ p z ∈ (𝓡∂ 3).boundary M
  large_neg : IsCompact {z | h z ≤ 0} → ∃ z, h z ≤ 0 ∧ p z ∈ (𝓡∂ 3).boundary M

end Canon.SphereTheorem
