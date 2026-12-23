/-
The skein algebra of a smoothly triangulated punctured surface at a root of unity is affine
almost Azumaya, with the PI-degree given by the balanced Chekhov–Fock algebra.
-/
import Canon.Lemmas.Skein.FiniteGeneration.PuncturedBordered
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Unicity.SkeinTriangulated
import Canon.RingTheory.AlmostAzumaya

/-!
# The skein algebra of a triangulated punctured surface is affine almost Azumaya

Let `S` be a punctured bordered surface without boundary, with a smooth ideal triangulation
`lam` for which every family of corner numbers giving one number to every edge is realised by a
curve system in normal position, and let `ξ` be a complex root of unity.  Then the Kauffman
bracket skein algebra of the thickened surface at `A = ξ⁻²` is affine almost Azumaya: it is
finitely generated as an algebra, prime, and finitely generated as a module over its centre.
The balanced Chekhov–Fock algebra of `lam` with parameter `ξ` has irreducible representations,
and the dimension of every one of them is the PI-degree of the skein algebra.

## Main results

* `Skein.SkeinAlgebra.isAffineAlmostAzumaya_and_dim_eq_piDegree`: the theorem.
-/

open scoped Manifold ContDiff

universe u v t

namespace Skein

/-- **The skein algebra of a triangulated punctured surface at a root of unity.**  Let `S` be a
punctured bordered surface without boundary, with a smooth ideal triangulation `lam` such that
every family of corner numbers `x` which gives one number `k e` to every edge, by
`k (side f j) = x f j + x f (j + 1)`, is realised by a curve system in normal position which
meets every edge `e` in `k e` points.  Let `ξ` be a complex root of unity.  Then the Kauffman
bracket skein algebra of the thickened surface at `A = ξ⁻²` is affine almost Azumaya, the
balanced Chekhov–Fock algebra of `lam` with parameter `ξ` has an irreducible representation, and
every irreducible representation of it has dimension the PI-degree of the skein algebra. -/
theorem SkeinAlgebra.isAffineAlmostAzumaya_and_dim_eq_piDegree {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : Surface.IsPuncturedBordered o)
    (hS' : (𝓡∂ 2).boundary S = ∅) {F : Type v} [Fintype F] {E : Type t}
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hreal : ∀ (k : E → ℤ) (x : F → Fin 3 → ℕ),
      (∀ f j, k (lam.side f j) = x f j + x f (j + 1)) → ∃ C, lam.IsNormalCurve C k)
    (ξ : ℂˣ) (hξ : IsOfFinOrder ξ) :
    IsAffineAlmostAzumaya ℂ (SkeinModule (thickenedOrientation o) ℂ (ξ ^ 2)⁻¹) ∧
      Nonempty (MatrixRep.Irrep ℂ (ChekhovFock.balanced ξ lam.side)) ∧
      ∀ x : MatrixRep.Irrep ℂ (ChekhovFock.balanced ξ lam.side),
        x.dim = Ring.piDegreeB (SkeinModule (thickenedOrientation o) ℂ (ξ ^ 2)⁻¹) := by
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.of_boundary_eq_empty hS'
  have := lam.finite_edges
  rw [← inv_pow]
  obtain ⟨hprime, hfin, hdim⟩ :=
    SkeinAlgebra.isPrimeRing_and_finite_center_and_dim_eq_piDegree o lam h hreal ξ hξ
  exact ⟨⟨SkeinAlgebra.finiteType_of_isPuncturedBordered hS hS' ℂ _, hprime, hfin⟩,
    ChekhovFock.nonempty_irrep_balanced ξ hξ lam.side, hdim⟩

end Skein
