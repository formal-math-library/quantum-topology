/-
A searchable decomposition of a listed manifold along discs.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.PlanTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Sides
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.ListRim

/-!
# Banded lists

A datum consists of a list, bands, signs and a certificate.  A band is six labels, the corners of
two triangles; it adds the three tetrahedra of the prism between them.  The datum decomposes a
listed manifold when the triangles are separate sides of the list, the banded list is
homeomorphic to the manifold and signed as an oriented manifold, and every component of the list
passes the rim test, so that cutting the bands leaves a boundary that is injective.

## Main definitions

* `LowDimensionalTopology.DiscDatum`, `LowDimensionalTopology.DiscDatum.banded`.
* `LowDimensionalTopology.DiscDatum.isBands`, `LowDimensionalTopology.DiscDatum.isDecomposition`.

## Main results

* `LowDimensionalTopology.DiscDatum.isDecomposition_iff`: the clauses of the test.
-/

open LowDimensionalTopology.ListedGroup
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (HomeoCert componentsList homeoTest isPassingRim isTetraListTest
  sharesLabel)

namespace LowDimensionalTopology

/-- A list, bands, signs of the banded list, and a certificate. -/
abbrev DiscDatum : Type := (ℕ × List (List ℕ)) × List (List ℕ) × List Bool × HomeoCert

namespace DiscDatum

/-- The three tetrahedra of the prism between the two triangles of a band. -/
def prism (q : List ℕ) : List (List ℕ) :=
  [[q.getD 0 0, q.getD 1 0, q.getD 2 0, q.getD 5 0],
    [q.getD 0 0, q.getD 1 0, q.getD 4 0, q.getD 5 0],
    [q.getD 0 0, q.getD 3 0, q.getD 4 0, q.getD 5 0]]

/-- The two triangles of each band. -/
def endTriangles (bands : List (List ℕ)) : List (List ℕ) :=
  bands.flatMap fun q =>
    [[q.getD 0 0, q.getD 1 0, q.getD 2 0], [q.getD 3 0, q.getD 4 0, q.getD 5 0]]

/-- A list with the prisms of the bands. -/
def banded (P : ℕ × List (List ℕ)) (bands : List (List ℕ)) : ℕ × List (List ℕ) :=
  (P.1, P.2 ++ bands.flatMap prism)

/-- The corners of the bands are all different, their triangles are sides, and no member meets
two triangles. -/
def isBands (P : ℕ × List (List ℕ)) (bands : List (List ℕ)) : Bool :=
  ((bands.all fun q => decide (q.length = 6)) &&
    (List.range bands.flatten.length).all fun i =>
      decide (bands.flatten.idxOf (bands.flatten.getD i 0) = i)) &&
  ((endTriangles bands).all fun t => (sideList P).any fun u =>
    t.all fun a => u.any fun b => decide (b = a)) &&
  P.2.all fun l => (List.range (endTriangles bands).length).all fun i =>
    (List.range (endTriangles bands).length).all fun j => decide (i = j) ||
      !(sharesLabel l ((endTriangles bands).getD i []) &&
        sharesLabel l ((endTriangles bands).getD j []))

/-- The signs cancel off the sides and give each side a unit. -/
def isSigned (R : ℕ × List (List ℕ)) (s : List Bool) : Bool :=
  boundsTest (tetraList R) s (sideList R) && (sideList R).all fun u =>
    decide (faceCoeff (signedFaces (tetraList R) s) u = 1) ||
      decide (faceCoeff (signedFaces (tetraList R) s) u = -1)

/-- **The test of a decomposition of a listed manifold along discs.** -/
def isDecomposition (c : ℕ × List (List ℕ)) (D : DiscDatum) : Bool :=
  (isTetraListTest c && isTetraListTest D.1) &&
  (isBands D.1 D.2.1 && isSigned (banded D.1 D.2.1) D.2.2.1) &&
  homeoTest (banded D.1 D.2.1) c D.2.2.2 &&
  (componentsList D.1).all fun e => isPassingRim e []

/-- The clauses of the test. -/
theorem isDecomposition_iff {c : ℕ × List (List ℕ)} {D : DiscDatum} :
    isDecomposition c D = true ↔ isTetraListTest c = true ∧ isTetraListTest D.1 = true ∧
      isBands D.1 D.2.1 = true ∧ isSigned (banded D.1 D.2.1) D.2.2.1 = true ∧
      homeoTest (banded D.1 D.2.1) c D.2.2.2 = true ∧
      ∀ e ∈ componentsList D.1, isPassingRim e [] = true := by
  simp only [isDecomposition, Bool.and_eq_true, List.all_eq_true]
  tauto

end DiscDatum

end LowDimensionalTopology
