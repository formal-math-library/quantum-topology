/-
The listed tetrahedra over some labels are those of the star of a simplex.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.SignedList
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.SideCounts
import Canon.SimplicialComplex.StarLink

/-!
# The tetrahedra over a simplex

## Main results

* `Published3.Links.TetrahedraOver.bijOn_membersOver`: the listed tetrahedra over the labels of a
  simplex are the tetrahedra of its star.
-/

open Set

namespace Published3.Links.TetrahedraOver

open LowDimensionalTopology.ListedGroup SignedList

variable {c : ℕ × List (List ℕ)} {u : List ℕ}

/-- **Stars agree**: the listed tetrahedra over the labels of a simplex are the tetrahedra of the
star of the simplex in the complex of the list. -/
theorem bijOn_membersOver (hc : Manifold3.IsTetrahedronList c)
    (hu : u.toFinset ∈ (complex c).faces) :
    BijOn List.toFinset (membersOver c u : Set (List ℕ))
      {t | t ∈ ((complex c).simplexStar ⟨u.toFinset, hu⟩).faces ∧ t.card = 4} := by
  have hcard : ∀ l : List ℕ, l.Nodup → l.length = 4 → l.toFinset.card = 4 := fun l h h4 =>
    (List.toFinset_card_of_nodup h).trans h4
  refine ⟨fun l hl => ?_, fun l hl l' hl' h => ?_, ?_⟩
  · obtain ⟨hl, hul⟩ := mem_membersOver.1 (Finset.mem_coe.1 hl)
    obtain ⟨k, hk, hkl, hinc, h4⟩ := exists_member_of_mem_tetraList hc hl
    have h := hcard l (hinc.imp fun h => h.ne) h4
    have hne : l.toFinset.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨⟨hne, l.toFinset, ⟨hne, k, hk, fun v hv => by simpa [hkl] using hv⟩,
      fun v hv => List.mem_toFinset.2 (hul (List.mem_toFinset.1 hv)), subset_rfl⟩, h⟩
  · obtain ⟨-, -, -, hinc, -⟩ := exists_member_of_mem_tetraList hc
      (mem_membersOver.1 (Finset.mem_coe.1 hl)).1
    obtain ⟨-, -, -, hinc', -⟩ := exists_member_of_mem_tetraList hc
      (mem_membersOver.1 (Finset.mem_coe.1 hl')).1
    exact eq_of_pairwise_lt hinc hinc' fun v => by simpa using Finset.ext_iff.1 h v
  · rintro t ⟨⟨-, w, ⟨-, k, hk, hwk⟩, huw, htw⟩, h4⟩
    obtain ⟨hk4, hkn, hle⟩ := hc k hk
    have ht : t = k.toFinset :=
      Finset.eq_of_subset_of_card_le (htw.trans hwk) (by rw [h4, hcard k hkn hk4])
    have hl : ∀ v, v ∈ NormalSurfaces.sortLabels c.1 k ↔ v ∈ k := fun v =>
      NormalSurfaces.mem_sortLabels.trans (and_iff_right_of_imp fun hv => (hle v hv).2)
    refine ⟨_, Finset.mem_coe.2 (mem_membersOver.2 ⟨NormalSurfaces.mem_tetraList.2 ⟨k, hk, rfl⟩,
      fun v hv => (hl v).2 ?_⟩), ?_⟩
    · simpa using hwk (huw (List.mem_toFinset.2 hv))
    · rw [ht]
      ext v
      simp [hl]

end Published3.Links.TetrahedraOver
