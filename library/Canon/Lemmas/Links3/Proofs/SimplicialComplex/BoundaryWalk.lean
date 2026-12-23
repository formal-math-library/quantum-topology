import Canon.Lemmas.Links3.Proofs.SimplicialComplex.BoundaryCocycle
import Canon.Published3.SimplicialComplex.EdgePath

/-!
# Walks along the boundary of listed tetrahedra

The certificate of knottedness uses closed walks all of whose steps stay in a face that belongs to
only one of the listed tetrahedra.  These are the closed edge paths in the boundary, and the walks
without a step, which may stand at any vertex.

## Main result

* `Published3.Links.BoundaryCocycle.isBoundaryWalk_iff`
-/

open NormalSurfaces.Knottedness.Stage

namespace Published3.Links.BoundaryCocycle

variable {V : Type*} [DecidableEq V] {n : ℕ} (v : Fin n → Fin 4 → V)

/-- Two vertices lie in one face without partner exactly when they are an edge of the boundary. -/
theorem exists_mem_boundary_iff {a b : V} :
    (∃ s ∈ ((boundary v).map Subtype.val).faces, a ∈ s ∧ b ∈ s) ↔
      ∃ p, partner v p = none ∧ a ∈ faceSet v p ∧ b ∈ faceSet v p := by
  constructor
  · rintro ⟨_, ⟨s, ⟨-, p, hp, hs⟩, rfl⟩, ha, hb⟩
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    exact ⟨p, hp, hs a ha', hs b hb'⟩
  · rintro ⟨p, hp, ha, hb⟩
    refine ⟨_, ⟨{⟨a, p, hp, ha⟩, ⟨b, p, hp, hb⟩}, ⟨Finset.insert_nonempty _ _, p, hp, ?_⟩, rfl⟩, ?_⟩
    · simp [ha, hb]
    · simp

/-- **Closed walks along the boundary** with at least one step are the closed edge paths in it,
given by their vertices `x 0`, …, `x k`. -/
theorem isBoundaryWalk_iff (x : ℕ → V) (k : ℕ) :
    IsBoundaryWalk v x k ↔ k = 0 ∨ SimplicialComplex.IsEdgePath ((boundary v).map Subtype.val)
      (x 0) (x 0) ((List.range (k + 1)).map x) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [IsBoundaryWalk]
  have h0 : IsBoundaryWalk v x k → {x 0} ∈ ((boundary v).map Subtype.val).faces := fun h => by
    obtain ⟨s, hs, h0, -⟩ := (exists_mem_boundary_iff v).2 (h.2 0 hk)
    exact (((boundary v).map Subtype.val).isRelLowerSet_faces hs).2
      (Finset.singleton_subset_iff.2 h0) (Finset.singleton_nonempty _)
  have h1 : IsBoundaryWalk v x k ↔ x k = x 0 ∧ ((List.range (k + 1)).map x).IsChain fun a b =>
      ∃ s ∈ ((boundary v).map Subtype.val).faces, a ∈ s ∧ b ∈ s := by
    simp only [IsBoundaryWalk, List.isChain_map, List.isChain_range_succ, exists_mem_boundary_iff]
  have h2 : ((List.range (k + 1)).map x).head? = some (x 0) := by
    simp [List.range_succ_eq_map]
  have h3 : ((List.range (k + 1)).map x).getLast? = some (x k) := by
    simp [List.range_succ]
  rw [or_iff_right hk.ne', SimplicialComplex.IsEdgePath, h2, h3, Option.some_inj, Option.some_inj]
  exact ⟨fun h => ⟨h0 h, rfl, h1.1 h⟩, fun h => h1.2 h.2.2⟩

end Published3.Links.BoundaryCocycle
