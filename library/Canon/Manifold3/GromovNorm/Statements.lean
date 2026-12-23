/-
Statements about the simplicial volume of 3-manifolds: proportionality with the hyperbolic
volume, Seifert fibred manifolds, JSJ tori and knot exteriors.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.Manifold
import Canon.Hyperbolic.Volume
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.Knot.SmoothAmbient
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ToroidalBoundary
import Canon.Manifold3.TorusDecomposition
import Canon.Manifold.Orientation
import Canon.TopManifold.Basic
import Canon.TopManifold.OpenSimplicialVolume
import Canon.TopManifold.SimplicialVolume
import Canon.TopManifold.SmallBoundaryVolume
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The simplicial volume of 3-manifolds

* `Manifold3.volume_eq_v3_mul_simplicialVolume`: proportionality of Gromov and Thurston.
* `Manifold3.simplicialVolume_eq_zero_of_seifertFibration`: Seifert fibred manifolds.
* `Manifold3.smallBoundaryVolume_eq_tsum_jsjPieces`: additivity over the JSJ tori.
* `Manifold3.simplicialVolume_knotExterior_eq_sum_volume`: knot exteriors.
-/

open scoped Manifold ContDiff
open Metric TopManifold

universe u

namespace Manifold3

/-- **Gromov–Thurston proportionality.** Let `X` be a connected, oriented, complete hyperbolic
3-manifold of finite volume.  It is the interior of a compact oriented 3-manifold with boundary.
For every compact 3-manifold `M` with interior homeomorphic to `X` the boundary of `M` is a
finite union of tori, empty when `X` is compact, and for every orientation the relative
fundamental class exists and `Vol X = v₃ ‖M, ∂M‖`.

Catalogue: qt-thm-w-gromovthurston-proportionality-for-finite-volume
Convention: a complete hyperbolic manifold is an orbit space of H³, oriented by some orientation in singular homology; an orientation of M is one of its interior, and as the simplicial volume is the same for both, every orientation is allowed.
First proved or stated (we believe): Gromov (1982), Volume and bounded cohomology (closed case); Thurston (1980), The Geometry and Topology of Three-Manifolds (cusped case). -/
theorem volume_eq_v3_mul_simplicialVolume {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    (S : Hyperbolic.CompleteStructure X) (hX : Nonempty (ROrientation ℤ 3 X))
    (hvol : S.volume ≠ ⊤) :
    (∃ (M : Type u) (_ : TopologicalSpace M), CompactSpace M ∧ IsTopologicalManifold 3 M ∧
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) ∧
      Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)) ∧
    ∀ (M : Type u) [TopologicalSpace M] [CompactSpace M], IsTopologicalManifold 3 M →
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) →
        HasToroidalBoundary M ∧ (CompactSpace X → TopManifold.boundary 3 M = ∅) ∧
        ∀ μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ,
          (∃ z : AlgebraicTopology.relativeHomology ℤ (Set.univ : Set M)
              (TopManifold.boundary 3 M) (Set.subset_univ _) 3,
            IsRelativeFundamentalClass μ z) ∧
            S.volume.toReal = Hyperbolic.v3 * simplicialVolume μ := sorry

/-- **Seifert fibred 3-manifolds have zero simplicial volume.** A compact, connected, oriented
3-manifold with a Seifert fibration has empty or toroidal boundary, its relative fundamental
class exists, and its simplicial volume vanishes.

Catalogue: qt-thm-w-seifert-fibred-3-manifolds-have-zero-simplicial
Convention: a Seifert fibration asks that the space be an orientable 3-manifold for some C¹ atlas, which is no restriction in dimension three; the orientation is any orientation of the interior.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds; Gromov (1982), Volume and bounded cohomology. -/
theorem simplicialVolume_eq_zero_of_seifertFibration {S : Type u} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (F : SeifertFibration S)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 S)ᶜ) :
    HasToroidalBoundary S ∧
      (∃ z : AlgebraicTopology.relativeHomology ℤ (Set.univ : Set S)
          (TopManifold.boundary 3 S) (Set.subset_univ _) 3, IsRelativeFundamentalClass μ z) ∧
      simplicialVolume μ = 0 := sorry

/-- **Additivity of the simplicial volume over the JSJ tori.** Let `M` be a compact, connected,
orientable, irreducible 3-manifold with empty or toroidal boundary.  Its Gromov norm, the limit
of the norms of fundamental cycles with smaller and smaller boundary, is finite; `M` has a JSJ
family of tori, a torus decomposition without superfluous tori, unique up to isotopy; and when
`M` is cut open along a JSJ family the pieces are finitely many compact 3-manifolds with empty
or toroidal boundary whose norms add up to that of `M`.

Catalogue: qt-thm-w-additivity-of-simplicial-volume-over-the-jsj-tor
Convention: smooth category for the tori, the manifold having a smooth structure on the half-space; the norms do not depend on the orientations of connected manifolds, so each piece may carry either orientation, in particular that of M.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds; Soma (1981), The Gromov invariant of links; Gromov (1982), Volume and bounded cohomology. -/
theorem smallBoundaryVolume_eq_tsum_jsjPieces
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : HasToroidalBoundary M) (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ) :
    smallBoundaryVolume μ ≠ ⊤ ∧
    (∃ 𝒯 : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
    (∀ 𝒯 𝒯' : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
      Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
        ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
          Set.range g = ⋃₀ 𝒯') ∧
    ∀ (𝒯 : Set (Set M)) (N : Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
      IsCutAlong (⋃₀ 𝒯) N →
      {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
      (∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
        CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧ HasToroidalBoundary ↥P ∧
          Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥P)ᶜ)) ∧
      ∀ ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
          ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ,
        smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) := sorry

/-- **The simplicial volume of a knot complement from its JSJ pieces.** Let `E` be the exterior
of a knot `K` in the 3-sphere.  It is a compact, orientable, irreducible 3-manifold bounded by a
torus; its relative simplicial volume is that of the open manifold `S³ ∖ K`; it has a JSJ family
of tori, unique up to isotopy; the volume of a hyperbolic piece depends only on the piece; and
the simplicial volume is `1/v₃` times the sum of the volumes of the hyperbolic pieces.

Catalogue: qt-thm-w-simplicial-volume-of-a-knot-complement-from-its
Convention: tame knots are taken smooth, as the unit sphere of ℝ⁴ has its smooth structure; any smooth structure on E may be used, all being diffeomorphic; a piece is hyperbolic when the piece without its boundary has a complete hyperbolic structure of finite volume.
First proved or stated (we believe): Soma (1981), The Gromov invariant of links. -/
theorem simplicialVolume_knotExterior_eq_sum_volume
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hE : K.IsCompactComplement E) :
    CompactSpace ↥E ∧ Nonempty (↥(TopManifold.boundary 3 ↥E) ≃ₜ Circle × Circle) ∧
    IsIrreducible ↥E ∧ Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) ∧
    (∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥E) (_ : IsManifold (𝓡∂ 3) ∞ ↥E),
      Manifold.IsOrientableB (𝓡∂ 3) ↥E) ∧
    (∀ (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ)
      (ν : ROrientation ℤ (2 + 1) ↥K.complement),
      ENNReal.ofReal (simplicialVolume μ) = openSimplicialVolume ν) ∧
    ∀ [ChartedSpace (EuclideanHalfSpace 3) ↥E] [IsManifold (𝓡∂ 3) ∞ ↥E],
      (∃ 𝒯 : Set (Set ↥E), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
      (∀ 𝒯 𝒯' : Set (Set ↥E), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
          ∃ g : ↥(⋃₀ 𝒯) → ↥E, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
            Set.range g = ⋃₀ 𝒯') ∧
      ∀ (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) (𝒯 : Set (Set ↥E)) (N : Set ↥E),
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 → IsCutAlong (⋃₀ 𝒯) N →
        (∀ x ∈ N, ∀ S S' : Hyperbolic.CompleteStructure
            ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ,
          S.volume ≠ ⊤ → S'.volume ≠ ⊤ → S.volume = S'.volume) ∧
        {P : Set ↥E | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
        simplicialVolume μ = 1 / Hyperbolic.v3 *
          ∑ᶠ P ∈ {P : Set ↥E | (∃ x ∈ N, P = connectedComponentIn N x) ∧
              ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, S.volume ≠ ⊤},
            (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ).toReal := sorry

end Manifold3
