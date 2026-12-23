import Canon.Manifold3.LensSpaceProjection
import Canon.EulerStructure.Canonical
import Canon.Manifold.Orientation
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Data.Int.ModEq

/-!
# The classification of three-dimensional lens spaces

The lens spaces `L(p, q)` are classified up to homeomorphism, up to homotopy equivalence and up
to piecewise-linear homeomorphism, and Brody's theorem identifies the first and the last of these
relations.

The piecewise-linear structure of `L(p, q)` is that of a smooth triangulation, for the smooth
structure of a quotient of the sphere
(`Manifold3.IsLensSpaceProjection`), which is unique up to diffeomorphism.  Two triangulated
spaces are piecewise-linearly homeomorphic when their complexes are
(`Geometry.SimplicialComplex.PLEquiv`): the composite with the two triangulations is then a
homeomorphism of the spaces that is simplicial between subdivisions.
-/

open Geometry
open scoped Manifold ContDiff

namespace Manifold3.LensSpace

/-- The homeomorphism classification: for coprime parameters, `L(p, q)` and `L(p, q')` are
homeomorphic, with no condition on orientations, exactly when `q q' ≡ ±1` or `q' ≡ ±q`
modulo `p`.

Catalogue: qt-thm-w-homeomorphism-classification-of-3-dimensional-le
First proved or stated (we believe): Reidemeister (1935), Homotopieringe und Linsenräume (PL classification); Moise (1952), Affine structures in 3-manifolds V (passage to homeomorphisms).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.339.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Theorem 1.3; Martelli, An Introduction to
Geometric Topology, arXiv:1610.02592, 10.1.4 -/
theorem nonempty_homeomorph_iff (p : ℕ) (hp : 0 < p) (q q' : ℤ) (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') :
    Nonempty (LensSpace p q ≃ₜ LensSpace p q') ↔
      (q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p]) ∨
        (q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p]) :=
  sorry

/-- The homotopy classification: for `p ≥ 2` and coprime parameters, `L(p, q)` and `L(p, q')`
are homotopy equivalent exactly when `q q'` is plus or minus a square modulo `p`.

Catalogue: qt-thm-w-homotopy-classification-of-three-dimensional-len
First proved or stated (we believe): Whitehead (1941), On incidence matrices, nuclei and homotopy types.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.339.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, Theorem 1.3; Martelli, An Introduction to
Geometric Topology, arXiv:1610.02592, 10.1.4 -/
theorem nonempty_homotopyEquiv_iff (p : ℕ) (hp : 2 ≤ p) (q q' : ℤ) (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') :
    Nonempty (ContinuousMap.HomotopyEquiv (LensSpace p q) (LensSpace p q')) ↔
      ∃ n : ℤ, q * q' ≡ n ^ 2 [ZMOD p] ∨ q * q' ≡ -n ^ 2 [ZMOD p] :=
  sorry

/-- The piecewise-linear classification (Reidemeister, Whitehead): a lens space `L(p, q)` with
`p ≥ 2` is an orientable smooth manifold covered by the sphere and has a smooth triangulation, and for any
smooth triangulations of `L(p, q)` and of `L(p, q')` the triangulating complexes are
piecewise-linearly homeomorphic exactly when `q' ≡ ± q^{±1}` modulo `p`.

Catalogue: qt-thm-w-pl-classification-of-lens-spaces-reidemeisterwhi
First proved or stated (we believe): Reidemeister (1935), Homotopieringe und Linsenräume.
See more: afw-3-manifold-groups p.21 -/
theorem plEquiv_iff (p : ℕ) (hp : 2 ≤ p) (q q' : ℤ) (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') :
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p q)),
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) ∧
        Nonempty (Manifold.Orientation (𝓡 3) (LensSpace p q)) ∧
        ∃ T : TriangulationB (LensSpace p q), T.IsOfClass (𝓡 3) ∞) ∧
    ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q)]
      [IsManifold (𝓡 3) ∞ (LensSpace p q)]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q')]
      [IsManifold (𝓡 3) ∞ (LensSpace p q')],
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) →
      (∃ π, IsLensSpaceProjection (M := LensSpace p q') (𝓡 3) p q' π) →
      ∀ (T : TriangulationB (LensSpace p q)) (T' : TriangulationB (LensSpace p q')),
        T.IsOfClass (𝓡 3) ∞ → T'.IsOfClass (𝓡 3) ∞ →
        (Nonempty (SimplicialComplex.PLEquiv
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T'.complex.toPreAbstractSimplicialComplex)) ↔
          (q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p]) ∨
            (q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p])) :=
  sorry

/-- Brody's theorem: `L(p, q)` is an orientable smooth manifold covered by the sphere and has a
smooth triangulation, and for any smooth triangulations of `L(p, q)` and `L(p', q')` the spaces are
homeomorphic exactly when the triangulating complexes are piecewise-linearly homeomorphic, so
that the classifications up to the two relations coincide.

Catalogue: qt-thm-w-brody-s-theorem-homeomorphic-lens-spaces-are-pl
First proved or stated (we believe): Moise (1952), Affine structures in 3-manifolds V (general 3-manifolds); Brody (1960), The topological classification of the lens spaces (direct proof).
See more: afw-3-manifold-groups p.21 -/
theorem nonempty_homeomorph_iff_plEquiv (p p' : ℕ) (hp : 2 ≤ p) (hp' : 2 ≤ p') (q q' : ℤ)
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p' : ℤ) q') :
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p q)),
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) ∧
        Nonempty (Manifold.Orientation (𝓡 3) (LensSpace p q)) ∧
        ∃ T : TriangulationB (LensSpace p q), T.IsOfClass (𝓡 3) ∞) ∧
    ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q)]
      [IsManifold (𝓡 3) ∞ (LensSpace p q)]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p' q')]
      [IsManifold (𝓡 3) ∞ (LensSpace p' q')],
      (∃ π, IsLensSpaceProjection (M := LensSpace p q) (𝓡 3) p q π) →
      (∃ π, IsLensSpaceProjection (M := LensSpace p' q') (𝓡 3) p' q' π) →
      ∀ (T : TriangulationB (LensSpace p q)) (T' : TriangulationB (LensSpace p' q')),
        T.IsOfClass (𝓡 3) ∞ → T'.IsOfClass (𝓡 3) ∞ →
        (Nonempty (LensSpace p q ≃ₜ LensSpace p' q') ↔
          Nonempty (SimplicialComplex.PLEquiv
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
            (SimplicialComplex.onFinsupp (𝕜 := ℝ) T'.complex.toPreAbstractSimplicialComplex))) :=
  sorry

end Manifold3.LensSpace
