/-
The lone faces of a list of tetrahedra are the free triangles of its complex.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.SignedList
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.StarList
import Canon.Published3.SimplicialComplex.FreeFace

/-!
# Lone faces of a list of tetrahedra

## Main results

* `Published3.Links.LoneFace.isLoneFace_iff`: three labels have one tetrahedron of a list over them
  iff they are a free face of it in the complex of the list.
-/

open Finset LowDimensionalTopology Published3.Links.SignedList

namespace Published3.Links.LoneFace

/-- **Lone faces are free faces**: the three labels of `f` have exactly one tetrahedron over them,
with the fourth label `w`, iff they are a free face of that tetrahedron. -/
theorem isLoneFace_iff {P : ℕ × List (List ℕ)} (hP : Manifold3.IsTetrahedronList P) {f : Finset ℕ}
    {w : ℕ} : IsLoneFace P f w ↔ f.card = 3 ∧ w ∉ f ∧ IsFreeFace (complex P) f (insert w f) := by
  constructor
  · rintro ⟨h3, hw, ⟨M, hM, he⟩, huniq⟩
    refine ⟨h3, hw, ⟨card_pos.1 (by omega), M, hM, he ▸ subset_insert w f⟩,
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨insert_nonempty w f, M, hM, he.ge⟩, ssubset_insert hw⟩,
        fun ρ ⟨⟨_, M', hM', hρ⟩, hf⟩ => ?_⟩⟩
    rw [huniq M' hM' (hf.subset.trans hρ)] at hρ
    refine eq_of_subset_of_card_le hρ ?_
    rw [card_insert_of_notMem hw]
    exact card_lt_card hf
  · rintro ⟨h3, hw, -, hF⟩
    have h4 : (insert w f).card = 4 := by rw [card_insert_of_notMem hw, h3]
    have hcard : ∀ M ∈ P.2, M.toFinset.card = 4 := fun M hM =>
      (List.toFinset_card_of_nodup (hP M hM).2.1).trans (hP M hM).1
    obtain ⟨⟨-, M, hM, hle⟩, -⟩ := hF.ge (Set.mem_singleton _)
    refine ⟨h3, hw, ⟨M, hM, (eq_of_subset_of_card_le hle (by rw [h4, hcard M hM])).symm⟩,
      fun M' hM' hf => hF.le ⟨⟨card_pos.1 (by rw [hcard M' hM']; omega), M', hM', subset_rfl⟩, ?_⟩⟩
    exact hf.ssubset_of_ne fun h => by rw [h, hcard M' hM'] at h3; omega

end Published3.Links.LoneFace
