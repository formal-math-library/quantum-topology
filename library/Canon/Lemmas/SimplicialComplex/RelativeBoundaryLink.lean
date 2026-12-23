/-
The boundary of the abstract complex of a simplicial complex is the boundary of the complex.
-/
import Canon.Lemmas.SimplicialComplex.RelativeOrientation
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# The two forms of the boundary of a simplicial complex

The boundary `AbstractSimplicialComplex.boundary` of the abstract complex underlying a
simplicial complex `K` of dimension `n`, modulo which the orientations relative to the boundary
are cycles, is the boundary `Geometry.SimplicialComplex.boundary K n` of `K`: a set of vertices
of `K` spans a simplex of the first exactly when it is a face of the second.

## Main results

* `Geometry.SimplicialComplex.mem_boundary_abstractComplex_iff_mem_faces_boundary`: the two
  boundaries have the same simplices.
* `Geometry.SimplicialComplex.CycleOrientation.RelBoundary.exists_sign_eq_iff_of_boundary`: the
  orientations relative to the boundary in terms of `Geometry.SimplicialComplex.boundary`.
-/

universe u

open Finset

namespace Geometry.SimplicialComplex

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}

/-- Every face of `K` is the set of points of a finite set of vertices of `K`. -/
theorem exists_map_subtype_eq_of_mem_faces {u : Finset E} (hu : u ∈ K.faces) :
    ∃ t : Finset K.vertices, t.map (Function.Embedding.subtype _) = u := by
  classical
  refine ⟨u.subtype (· ∈ K.vertices), Finset.subtype_map_of_mem fun x hx => ?_⟩
  exact K.down_closed hu (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)

/-- A set of vertices of `K` spans a simplex of the boundary of the abstract complex of `K`
exactly when it is a face of the boundary of `K`. -/
theorem mem_boundary_abstractComplex_iff_mem_faces_boundary (n : ℕ) (s : Finset K.vertices) :
    s ∈ K.abstractComplex.boundary n ↔
      s.map (Function.Embedding.subtype _) ∈ (K.boundary n).faces := by
  constructor
  · rintro ⟨hs, t, ht, hst, htc, u, ⟨hu, htu, huc⟩, huniq⟩
    refine ⟨hs, t.map _, ht, map_subset_map.2 hst, by rw [card_map, htc], u.map _,
      ⟨hu, map_subset_map.2 htu, by rw [card_map, huc]⟩, fun w hw => ?_⟩
    obtain ⟨w', rfl⟩ := exists_map_subtype_eq_of_mem_faces hw.1
    rw [huniq w' ⟨hw.1, map_subset_map.1 hw.2.1, by rw [← hw.2.2, card_map]⟩]
  · rintro ⟨hs, u, hu, hsu, huc, w, ⟨hw, huw, hwc⟩, huniq⟩
    obtain ⟨t, rfl⟩ := exists_map_subtype_eq_of_mem_faces hu
    obtain ⟨v, rfl⟩ := exists_map_subtype_eq_of_mem_faces hw
    refine ⟨hs, t, hu, map_subset_map.1 hsu, by rw [← huc, card_map], v,
      ⟨hw, map_subset_map.1 huw, by rw [← hwc, card_map]⟩, fun v' hv' => ?_⟩
    exact map_injective _ (huniq (v'.map _)
      ⟨hv'.1, map_subset_map.2 hv'.2.1, by rw [card_map, hv'.2.2]⟩)

variable [LinearOrder K.vertices] {n : ℕ}

/-- A choice of signs on the `n`-simplices is an orientation relative to the boundary exactly
when the complex is finite and, in the boundary of the signed sum of the `n`-simplices, every
`(n - 1)`-simplex which is not a face of the boundary `Geometry.SimplicialComplex.boundary` of
the complex has the coefficient `0`. -/
theorem CycleOrientation.RelBoundary.exists_sign_eq_iff_of_boundary
    (ε : K.abstractComplex.Simplex n → ℤˣ) :
    (∃ o : CycleOrientation.RelBoundary K n, o.sign = ε) ↔ K.faces.Finite ∧
      ∀ t : K.abstractComplex.Simplex (n - 1),
        t.vertices.map (Function.Embedding.subtype _) ∉ (K.boundary n).faces →
          Finsupp.lapply (R := ℤ) t
            (((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom (K.signedSum n ε)) =
              0 := by
  rw [CycleOrientation.RelBoundary.exists_sign_eq_iff]
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  rw [mem_boundary_abstractComplex_iff_mem_faces_boundary]

end Geometry.SimplicialComplex
