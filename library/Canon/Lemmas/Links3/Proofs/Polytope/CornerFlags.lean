import Canon.Lemmas.Links3.Convex.PolytopalComplex
import Canon.Lemmas.NormalSurfaces.Crushing.FlagModel

/-!
# Weights on chains of faces

The proofs about normal surfaces give a polytope by affine forms and corners, and a face by the set
of the forms that vanish on it.  They describe the points of the polytope by weights on chains of
such sets.  These are the official weights on chains of the partially ordered set of these sets.

## Main result

* `Published3.Links.CornerFlags.mem_flags_iff`: the weights are the same.
-/

namespace Published3.Links.CornerFlags

variable {I J : Type*} [Fintype I] (T : J → Finset I)

/-- **Weights on chains of faces.**  Let `T j` be the set of the forms that vanish at the corner
`j`.  The weights of the proof are the official weights on chains of sets of forms that vanish
together at some corner, with the weight zero for all other sets of forms. -/
theorem mem_flags_iff (l : Finset I → ℝ) :
    l ∈ NormalSurfaces.flags T ↔ (∀ S, l S ≠ 0 → ∃ j, S ⊆ T j) ∧
      (fun S => l S.1) ∈ chainWeights {S : Finset I // ∃ j, S ⊆ T j} := by
  classical
  have := Fintype.ofFinite {S : Finset I // ∃ j, S ⊆ T j}
  rw [mem_chainWeights_iff]
  have h (h : ∀ S, l S ≠ 0 → ∃ j, S ⊆ T j) :
      ∑ S : {S : Finset I // ∃ j, S ⊆ T j}, l S.1 = ∑ S, l S := by
    rw [← Finset.sum_subtype {S | ∃ j, S ⊆ T j} (by simp) l]
    exact Finset.sum_filter_of_ne fun S _ => h S
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h2, fun S => h0 S.1, fun S S' hS hS' => h3 _ _ hS hS', (h h2).trans h1⟩
  · rintro ⟨h2, h0, h3, h1⟩
    refine ⟨fun S => ?_, (h h2).symm.trans h1, h2, fun S S' hS hS' => ?_⟩
    · by_contra hS
      exact hS (h0 ⟨S, h2 S fun h => hS h.ge⟩)
    · exact h3 ⟨S, h2 S hS⟩ ⟨S', h2 S' hS'⟩ hS hS'

end Published3.Links.CornerFlags
