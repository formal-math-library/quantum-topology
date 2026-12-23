/-
A loop made of two arcs is locally flat away from one of the common end points.
-/
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Lemmas.MarkedSurface.PlanarLocal

/-!
# A loop of two arcs is locally flat

Two arcs `γ`, `β` of a Hausdorff space from `p` to `b` that meet in their end points only form a
loop `γ ∪ β`.  At each point of the loop other than `p` that lies in the domain of a planar
chart, the loop is a line in a planar chart (`MarkedSurface.planarAt_union_of_isArc`).  At an
inner point of one of the arcs this is the statement for that arc, as the other arc is closed
and misses the point; at `b` the loop is, near `b`, the arc made of `γ` and of a final piece of
`β`, of which `b` is an inner point.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A loop made of two arcs from `p` to `b`, which meet in `p` and `b` only, is a line in a
planar chart at each of its points other than `p` that lies in the domain of a planar chart of
the space. -/
theorem planarAt_union_of_isArc {γ β : Set S} {p b x : S} (hγ : Jordan.IsArc γ p b)
    (hβ : Jordan.IsArc β p b) (hγβ : γ ∩ β = {p, b}) (hx : x ∈ γ ∪ β) (hxp : x ≠ p)
    (f : OpenPartialHomeomorph S ℂ) (hxf : x ∈ f.source) :
    PlanarAt (γ ∪ β) x {z | z.im = 0} := by
  by_cases hxb : x = b
  · -- at `b`: cut `β` at an inner point `m`, the loop is near `b` an arc from `p` to `m`
    subst hxb
    obtain ⟨m, hmβ, hm⟩ : (β \ {p, x}).Nonempty :=
      closure_nonempty_iff.1 ⟨p, hβ.left_mem_closure_diff⟩
    have hmp : m ≠ p := fun h => hm (h ▸ mem_insert _ _)
    have hmx : m ≠ x := fun h => hm (h ▸ mem_insert_of_mem _ rfl)
    obtain ⟨β₁, β₂, hβ₁, hβ₂, hβu, hβi⟩ := hβ.exists_split hmβ hmp hmx
    have hpβ₂ : p ∉ β₂ := fun h =>
      hmp (hβi.subset (⟨hβ₁.left_mem, h⟩ : p ∈ β₁ ∩ β₂)).symm
    have hxβ₁ : x ∉ β₁ := fun h =>
      hmx (hβi.subset (⟨h, hβ₂.right_mem⟩ : x ∈ β₁ ∩ β₂)).symm
    have hi : γ ∩ β₂ = {x} := by
      ext y
      constructor
      · rintro ⟨hyγ, hyβ₂⟩
        have hy : y ∈ γ ∩ β := ⟨hyγ, hβu ▸ Or.inr hyβ₂⟩
        rw [hγβ] at hy
        rcases hy with rfl | hy
        · exact absurd hyβ₂ hpβ₂
        · exact hy
      · rintro rfl
        exact ⟨hγ.right_mem, hβ₂.right_mem⟩
    have harc : Jordan.IsArc (γ ∪ β₂) p m := hγ.union hβ₂.symm hi
    refine (planarAt_of_isArc_of_mem_source f harc (Or.inl hγ.right_mem) hxp hmx.symm
      hxf).of_inter_eq hβ₁.isClosed.isOpen_compl hxβ₁ ?_
    rw [← hβu]
    ext y
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  · -- at an inner point of one of the arcs the other arc is far
    have hnot : ¬(x ∈ γ ∧ x ∈ β) := fun h => by
      have h' : x ∈ γ ∩ β := h
      rw [hγβ] at h'
      rcases h' with h' | h'
      · exact hxp h'
      · exact hxb h'
    rcases hx with hx | hx
    · refine (planarAt_of_isArc_of_mem_source f hγ hx hxp hxb hxf).of_inter_eq
        hβ.isClosed.isOpen_compl (fun h => hnot ⟨hx, h⟩) ?_
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto
    · refine (planarAt_of_isArc_of_mem_source f hβ hx hxp hxb hxf).of_inter_eq
        hγ.isClosed.isOpen_compl (fun h => hnot ⟨h, hx⟩) ?_
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto

end MarkedSurface
