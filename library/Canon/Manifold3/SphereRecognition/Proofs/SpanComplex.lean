/-
The complex spanned by sets of labels on the coordinate unit vectors.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# The complex of given sets of labels

A finite list of simplices on the labels `0, …, n` is realised in `ℝ^(n+1)` with the labels at
the unit vectors.  The proofs about such lists share one complex for that.

## Main definitions and results

* `NormalSurfaces.spanComplex`: the complex of the nonempty parts of given sets of labels.
* `NormalSurfaces.space_spanComplex`: its space is the union of their closed faces.
* `NormalSurfaces.space_spanComplex_members`, `NormalSurfaces.compactSpace_tetrahedraSpace`:
  the space of a list is that of the complex of its members, so it is compact.

This file contains lemmas and auxiliary definitions only.
-/

open Geometry

namespace NormalSurfaces

variable {N : ℕ}

/-- The complex of the nonempty parts of given sets of labels, on the coordinate unit vectors. -/
noncomputable def spanComplex (F : Set (Finset (Fin N))) : SimplicialComplex ℝ (Fin N → ℝ) where
  faces := (fun s => s.map Canon.unitVertex) '' {s | s.Nonempty ∧ ∃ t ∈ F, s ⊆ t}
  isRelLowerSet_faces := by
    rintro _ ⟨s, ⟨hne, t, ht, hst⟩, rfl⟩
    refine ⟨hne.map, fun u hu hu0 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.subset_map_iff.1 hu
    exact ⟨w, ⟨Finset.map_nonempty.1 hu0, t, ht, hw.trans hst⟩, rfl⟩
  indep := by
    rintro _ ⟨s, -, rfl⟩
    exact Canon.affineIndependent_map_unitVertex s
  inter_subset_convexHull := by
    rintro _ _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩
    rw [← Finset.coe_inter, ← Finset.map_inter, Canon.convexHull_map_unitVertex,
      Canon.convexHull_map_unitVertex, Canon.convexHull_map_unitVertex]
    exact fun x hx => ⟨hx.1.1, fun v hv => by
      by_cases hvs : v ∈ s
      · exact hx.2.2 v fun h => hv (Finset.mem_inter.2 ⟨hvs, h⟩)
      · exact hx.1.2 v hvs⟩

variable {F : Set (Finset (Fin N))}

/-- The faces are finitely many. -/
theorem finite_faces_spanComplex : (spanComplex F).faces.Finite :=
  (Set.toFinite _).image _

/-- The faces are the nonempty parts of the given sets. -/
theorem map_mem_faces_spanComplex {s : Finset (Fin N)} :
    s.map Canon.unitVertex ∈ (spanComplex F).faces ↔ s.Nonempty ∧ ∃ t ∈ F, s ⊆ t :=
  ⟨fun ⟨_, hu, e⟩ => Finset.map_injective _ e ▸ hu, fun h => ⟨s, h, rfl⟩⟩

/-- The space is the union of the closed faces of the given sets. -/
theorem space_spanComplex :
    (spanComplex F).space = ⋃ t ∈ F, AbstractSimplicialComplex.closedFace t := by
  ext x
  simp only [SimplicialComplex.mem_space_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, ⟨-, t, ht, hst⟩, rfl⟩, hx⟩
    rw [Canon.convexHull_map_unitVertex] at hx
    exact ⟨t, ht, hx.1, fun v hv => hx.2 v fun h => hv (hst h)⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨_, map_mem_faces_spanComplex.2 ⟨?_, t, ht, subset_rfl⟩,
      (Canon.convexHull_map_unitVertex t).symm ▸ hx⟩
    by_contra h
    have h1 := hx.1.2
    rw [Finset.sum_eq_zero fun i _ => hx.2 i fun hi => h ⟨i, hi⟩] at h1
    exact zero_ne_one h1

variable {d : ℕ × List (List ℕ)}

/-- The space of a list is that of the complex of its members. -/
theorem space_spanComplex_members :
    (spanComplex {q : Finset (Fin (d.1 + 1)) | ∃ l ∈ d.2,
      q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l}).space =
      Manifold3.tetrahedraSpace d := by
  rw [space_spanComplex]
  ext x
  simp only [Manifold3.tetrahedraSpace, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨_, ⟨l, hl, rfl⟩, hx⟩ => ⟨l, hl, hx⟩, fun ⟨l, hl, hx⟩ => ⟨_, ⟨l, hl, rfl⟩, hx⟩⟩

/-- The space of a list is compact. -/
theorem compactSpace_tetrahedraSpace : CompactSpace (Manifold3.tetrahedraSpace d) := by
  refine isCompact_iff_compactSpace.1 ?_
  rw [← space_spanComplex_members]
  exact finite_faces_spanComplex.isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull ℝ

end NormalSurfaces
