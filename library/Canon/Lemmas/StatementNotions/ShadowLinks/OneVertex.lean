/-
A simple polyhedron with one true vertex whose regions are collars of the components of a link.
-/
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedFrames
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedRegions

/-!
# A shadow with one true vertex

The singular graph has one true vertex `0` and two loops `0 1 2` and `0 3 4`.  Each of the three
regions is an annulus between a closed path on the loops and a component of the boundary.

## Main definitions

* `StatementNotions.ShadowLinks.OneVertex.triangles`: the triangles.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel SpineModels
  FurtherTheory FurtherTheory.ShadowFrames

namespace StatementNotions.ShadowLinks.OneVertex

/-- The triangles of the three regions, in positive orders. -/
def region : Fin 3 → List (Fin 15 × Fin 15 × Fin 15) :=
  ![[(0, 1, 5), (1, 6, 5), (1, 2, 6), (2, 7, 6), (2, 0, 7), (0, 5, 7)],
    [(0, 3, 8), (3, 9, 8), (3, 4, 9), (4, 10, 9), (4, 0, 10), (0, 8, 10)],
    [(1, 2, 11), (2, 0, 11), (0, 3, 11), (3, 12, 11), (3, 4, 12), (4, 0, 12), (0, 2, 12),
      (2, 13, 12), (2, 1, 13), (1, 0, 13), (0, 4, 13), (4, 14, 13), (4, 3, 14), (3, 0, 14),
      (0, 1, 14), (1, 11, 14)]]

/-- The triangles. -/
def triangles : Finset (Finset (Fin 15)) :=
  ((region 0 ++ region 1 ++ region 2).map fun p => {p.1, p.2.1, p.2.2}).toFinset

/-- The positive orders of the triangles. -/
def positive : Finset (Fin 15 × Fin 15 × Fin 15) :=
  ((region 0 ++ region 1 ++ region 2).flatMap fun p =>
    [p, (p.2.1, p.2.2, p.1), (p.2.2, p.1, p.2.1)]).toFinset

/-- The region of a triangle. -/
def regionOf (t : Finset (Fin 15)) : Fin 3 :=
  if 5 ∈ t ∨ 6 ∈ t ∨ 7 ∈ t then 0 else if 8 ∈ t ∨ 9 ∈ t ∨ 10 ∈ t then 1 else 2

/-- The vertices of the components of the boundary. -/
def boundary : Fin 3 → Finset (Fin 15) :=
  ![{5, 6, 7}, {8, 9, 10}, {11, 12, 13, 14}]

/-- The third vertices of the triangles at the germs. -/
def side : Fin 15 → Fin 15 → Fin 3 → Fin 15
  | 0, 1 => ![5, 13, 14]
  | 1, 0 => ![14, 13, 5]
  | 1, 2 => ![6, 13, 11]
  | 2, 1 => ![11, 13, 6]
  | 2, 0 => ![7, 12, 11]
  | 0, 2 => ![11, 12, 7]
  | 0, 3 => ![14, 8, 11]
  | 3, 0 => ![11, 8, 14]
  | 3, 4 => ![14, 9, 12]
  | 4, 3 => ![12, 9, 14]
  | 4, 0 => ![13, 10, 12]
  | 0, 4 => ![12, 10, 13]
  | _, _ => 0

/-- The starts and the ends of the edges of the loops. -/
def step : Fin 6 → Fin 15 × Fin 15 :=
  ![(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]

/-- The germs at the vertices of valence two. -/
def pair : Fin 15 → Fin 2 → Fin 15
  | 1 => ![2, 0]
  | 2 => ![0, 1]
  | 3 => ![4, 0]
  | 4 => ![0, 3]
  | _ => 0

section Tables

attribute [local instance 10000] Nat.decidableForallFin Finset.decidableDforallFinset
  List.decidableBAll

/-- The regions are oriented by the positive orders. -/
theorem isOrientationTable : IsOrientationTable triangles positive := by
  constructor <;> decide +kernel

/-- The tables of the germs are a frame. -/
theorem isFrameTable : IsFrameTable triangles side (fun i j => ∃ m, step m = (i, j)) pair
    fun _ => ![1, 3, 2, 4] := by
  constructor <;> decide +kernel

/-- The regions, by their triangles. -/
theorem isRegionTable : IsRegionTable triangles regionOf
    fun r => (region r).map fun p => {p.1, p.2.1, p.2.2} := by
  constructor <;> decide +kernel

/-- The vertices of the boundary of each region. -/
theorem mem_boundary_iff : ∀ r i, i ∈ boundary r ↔
    ∃ t ∈ triangles, (regionOf t = r ∧ i ∈ t) ∧
      ∃ j ∈ t, i ≠ j ∧ triangles.filter (fun s => i ∈ s ∧ j ∈ s) = {t} := by
  decide +kernel

/-- The regions are annuli. -/
theorem regionEuler_eq_zero (Y : Regions (listed triangles).space) :
    regionEuler (listed triangles) Y.1 = 0 := by
  have h := isRegionTable.two_mul_regionEuler Y
  rw [(by decide +kernel : ∀ r, (∑ t ∈ triangles with regionOf t = r,
    (2 - ((t.powersetCard 2).filter fun u => degree triangles u = 2).card : ℤ)) = 0)] at h
  omega

/-- The singular edges are the steps of the two loops. -/
theorem nbrs_triangles : ∀ i j, j ∈ nbrs triangles i ↔
    ∃ m, step m = (i, j) ∨ step m = (j, i) := by
  decide +kernel

end Tables

end StatementNotions.ShadowLinks.OneVertex
