/-
The linked simplices of a list as one component of its space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ComponentPart
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents

/-!
# Linked simplices and components

The simplices with a label linked to a label of one simplex are those of the component of that
simplex, so they span the component of the space through it.

## Main results

* `LowDimensionalTopology.Tower.Bundle.mem_componentList_iff_membersIn`: the same simplices.
* `LowDimensionalTopology.Tower.Bundle.connectedComponentIn_eq_membersIn`: **the space of the part**.
-/

open Set Relation Manifold3 NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Bundle

variable {d : ℕ × List (List ℕ)} {l : List ℕ}

/-- A component consists of the simplices linked with one label of its first. -/
theorem mem_componentList_iff_membersIn (hl : l ∈ d.2) {i : ℕ}
    (hi : i ∈ l) {m : List ℕ} :
    m ∈ (componentList d l).2 ↔ m ∈ membersIn d.2 (linkedLabels d.2 i) := by
  rw [mem_componentList_iff hl, mem_membersIn]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨hl, i, hi, .refl _⟩
    | @tail u w _ hw ih =>
      obtain ⟨hu, a, hau, ha⟩ := ih
      obtain ⟨v, hvu, hvw⟩ := sharesLabel_iff.1 hw.2
      exact ⟨hw.1, v, hvw, .trans _ _ _ ha (.rel _ _ ⟨u, hu, hau, hvu⟩)⟩
  · rintro ⟨hm, j, hj, hlink⟩
    let R := ReflTransGen (fun u v => v ∈ d.2 ∧ sharesLabel u v = true) l
    let U : Set ℕ := {a | ∀ k ∈ d.2, a ∈ k → R k}
    have hsat : IsSaturated d.2 U := fun k hk a ha b hb haU q hq hbq =>
      (haU k hk ha).tail ⟨hq, sharesLabel_iff.2 ⟨b, hb, hbq⟩⟩
    have hiU : i ∈ U := fun k hk hik => .single ⟨hk, sharesLabel_iff.2 ⟨i, hi, hik⟩⟩
    exact hsat.linkedLabels_subset (EqvGen.refl i) hiU hlink m hm hj

/-- **The linked simplices span the component of the space.** -/
theorem connectedComponentIn_eq_membersIn (hd : IsTetrahedronList d) {U : Set ℕ} {i : ℕ}
    (hU : U = linkedLabels d.2 i) (hl : l ∈ d.2) (hi : i ∈ l) {x : Fin (d.1 + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace d) (hxU : ∀ v, x v ≠ 0 → (v : ℕ) ∈ U) :
    connectedComponentIn (tetrahedraSpace d) x = tetrahedraSpace (d.1, membersIn d.2 U) := by
  subst hU
  have hne := ne_nil_and_le_of_isTetrahedronList hd
  have hsame : tetrahedraSpace (componentList d l) =
      tetrahedraSpace (d.1, membersIn d.2 (linkedLabels d.2 i)) := by
    ext y
    simp only [tetrahedraSpace, mem_iUnion, exists_prop,
      mem_componentList_iff_membersIn hl hi]
  rw [← hsame]
  refine connectedComponentIn_eq hne hl ?_
  obtain ⟨m, hm, hxm⟩ := mem_tetrahedraSpace_iff.1 hx
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra! h
    simpa [h] using hxm.1.2
  refine mem_componentList_space_iff.2 ⟨m, ?_, hxm⟩
  refine (mem_componentList_iff_membersIn hl hi).2
    (mem_membersIn.2 ⟨hm, v, ?_, hxU v hv⟩)
  by_contra h
  exact hv (hxm.2 v (by simp [memberFace, h]))

end LowDimensionalTopology.Tower.Bundle
