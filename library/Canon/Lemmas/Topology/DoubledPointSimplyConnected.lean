/-
Simple connectedness of a space with a doubled point.
-/
import Canon.Lemmas.Topology.DoubledPoint
import Canon.Lemmas.FundamentalGroup.OpenCover

/-!
# Doubling a point of a simply connected space

The space `DoubledPoint T N` is the union of two open copies of `T`, which meet in the image of
`{N}ᶜ`. So it is simply connected when `T` is and `{N}ᶜ` is path connected.
-/

open Set Topology

namespace DoubledPoint

variable {T : Type*} [TopologicalSpace T] [T1Space T] {N : T}

/-- A simply connected space stays simply connected when a point with path connected complement
is doubled. -/
theorem simplyConnectedSpace [SimplyConnectedSpace T] (h : IsPathConnected ({N}ᶜ : Set T)) :
    SimplyConnectedSpace (DoubledPoint T N) := by
  have hs : ∀ k : Bool, IsSimplyConnected (range (copy N k)) := fun k =>
    (isOpenEmbedding_copy k).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  refine SimplyConnectedSpace.of_isOpen_union (isOpenEmbedding_copy false).isOpen_range
    (isOpenEmbedding_copy true).isOpen_range ?_ (hs false) (hs true) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨_ | _, x, rfl⟩ := exists_copy_eq p
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self x)
  · have he : range (copy N false) ∩ range (copy N true) = copy N false '' {N}ᶜ := by
      ext p
      constructor
      · rintro ⟨⟨x, rfl⟩, y, hy⟩
        obtain ⟨rfl, h2⟩ := copy_eq_copy_iff.mp hy
        exact ⟨y, h2.resolve_left (by simp), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, x, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hx⟩⟩
    rw [he]
    exact h.image (continuous_copy false)

end DoubledPoint
