/-
The sides of the 2-cells that come first, before and after an edge is removed.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeErasure.Faces

/-!
# The sides that come first after the removal of an edge

The 2-cells of the new manifold are those of the old one, besides one that is made of two.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.face_partner_of_ne`: the other side of a
  2-cell that is kept.
* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.exists_sideChoices`: for every interior
  2-cell one of its sides comes first, in the same way in both manifolds.
-/

namespace TuraevViro.CombinatorialThreeManifold

/-- Sides of different interior 2-cells can be chosen to come first. -/
theorem exists_sideChoice (M : CombinatorialThreeManifold) (b : M.FirstSides)
    {P : Set (Σ p, M.Face p)} (hP : ∀ i ∈ P, M.partner b i ≠ i ∧ M.partner b i ∉ P) :
    ∃ S : M.SideChoice b, P ⊆ S.chosen := by
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  refine ⟨⟨{i | i ∈ P ∨ i ∈ S.chosen ∧ M.partner b i ∉ P}, fun i hi =>
    hi.elim (fun hi => (hP i hi).1) fun hi => S.partner_ne i hi.1, fun i hi => ?_⟩, fun i => .inl⟩
  have h₁ := hP i
  have h₂ := hP (M.partner b i)
  have h₃ := S.mem_iff i hi
  simp only [Set.mem_ofPred_eq, M.involutive_partner b i] at h₂ ⊢
  tauto

namespace IsEdgeErasure

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} {d : Σ p, M.Dart p} (h : M.IsEdgeErasure M' σ ι d)
  {b : M.FirstSides} (hd : M.IsJoint b d) {b' : M'.FirstSides}
  {π : (Σ p, M'.Face p) → Σ p, M.Face p}
  (hπ : ∀ i, M.firstSide b (π i) = Sigma.map σ ι (M'.firstSide b' i))
include h hd hπ

/-- The 2-cell on the one side of the removed edge is kept. -/
theorem exists_face_eq : ∃ m, π m = M.toCellGluing.faceOf d := by
  by_contra hm
  have h₀ := (h.notMem_range_iff d).2 (.inl rfl)
  rcases (h.notMem_range_face_iff hd hπ (M.toCellGluing.faceOf d)).1 hm with e | e
  · exact (M.sphere d.1).flip_ne d.2
      (sigma_mk_injective (h.faceOf_injOn h₀ (mt h.flip_mem_range_iff.1 h₀) e).symm)
  · exact h.isInterior (h.faceOf_injOn h₀ (mt h.glue_mem_range_iff.1 h₀) e).symm

variable {m : Σ p, M'.Face p} (hm : π m = M.toCellGluing.faceOf d)
include hm

/-- The other side of the 2-cell that is made of two. -/
theorem face_partner_of_eq :
    π (M'.partner b' m) = M.partner b (M.toCellGluing.faceOf (M.toCellGluing.flip d)) := by
  have h₀ := (h.notMem_range_iff d).2 (.inl rfl)
  rw [M.partner_faceOf, h.glue_flip]
  rcases h.face_partner hπ m with e | ⟨z, hz, e, e'⟩
  · rw [hm, M.partner_faceOf] at e
    exact absurd ⟨_, e⟩ ((h.notMem_range_face_iff hd hπ _).2 (.inr rfl))
  · rw [hm, M.partner_faceOf] at e'
    rw [← e, ← h.faceOf_injOn (mt h.flip_mem_range_iff.1 hz) (mt h.glue_mem_range_iff.1 h₀) e',
      M.flip_flip']

/-- The other 2-cells are not next to the removed edge. -/
theorem faceOf_ne_face {i : Σ p, M'.Face p} (h₁ : i ≠ m) (h₂ : M'.partner b' i ≠ m)
    {y : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι)) : M.toCellGluing.faceOf y ≠ π i := by
  intro e
  obtain rfl | rfl | rfl | rfl := (h.notMem_range_iff y).1 hy
  · exact h₁ (h.injective_face hπ (e.symm.trans hm.symm))
  · exact (h.notMem_range_face_iff hd hπ _).2 (.inl rfl) ⟨_, e.symm⟩
  · exact (h.notMem_range_face_iff hd hπ _).2 (.inr rfl) ⟨_, e.symm⟩
  · rw [← h.glue_flip, ← M.partner_faceOf b, ← h.face_partner_of_eq hd hπ hm] at e
    rw [← h.injective_face hπ e, M'.involutive_partner b' m] at h₂
    exact h₂ rfl

/-- The other side of a 2-cell that is not next to the removed edge. -/
theorem face_partner_of_ne {i : Σ p, M'.Face p} (h₁ : i ≠ m) (h₂ : M'.partner b' i ≠ m) :
    π (M'.partner b' i) = M.partner b (π i) := by
  refine (h.face_partner hπ i).resolve_right ?_
  rintro ⟨z, hz, e, -⟩
  exact h.faceOf_ne_face hd hπ hm h₂ ((M'.involutive_partner b' i).trans_ne h₁) hz e

/-- **The sides that come first**, before and after the removal of the edge. -/
theorem exists_sideChoices : ∃ (S : M.SideChoice b) (S' : M'.SideChoice b') (R : Type)
    (_ : Finite R) (e' : Option R ≃ S'.chosen) (e : Option (Option R) ≃ S.chosen), (e' none).1 = m ∧
      (e none).1 = M.toCellGluing.faceOf (M.toCellGluing.flip d) ∧
      ∀ t, (e (some t)).1 = π (e' t).1 := by
  classical
  have h₀ := (h.notMem_range_iff d).2 (.inl rfl)
  have hf := mt h.flip_mem_range_iff.1 h₀
  have hne {y z : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι))
      (hz : z ∉ Set.range (Sigma.map σ ι)) (e : y ≠ z) :
      M.toCellGluing.faceOf y ≠ M.toCellGluing.faceOf z := mt (h.faceOf_injOn hy hz) e
  obtain ⟨S, hS⟩ := M.exists_sideChoice b (P := {M.toCellGluing.faceOf (M.toCellGluing.flip d),
      M.toCellGluing.faceOf d}) <| by
    rintro _ (rfl | rfl) <;>
      rw [M.partner_faceOf, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    · have hg := mt h.glue_mem_range_iff.1 hf
      have h₁ := hne hg hf h.isInterior_flip
      exact ⟨h₁, h₁, hne hg h₀ fun e => h.flip.glue_ne (e.trans (M.flip_flip' d).symm)⟩
    · have hg := mt h.glue_mem_range_iff.1 h₀
      have h₁ := hne hg h₀ h.isInterior
      exact ⟨h₁, hne hg hf h.glue_ne, h₁⟩
  have hm₁ : π m ∈ S.chosen := hm ▸ hS (.inr rfl)
  have hm₂ : π (M'.partner b' m) ∉ S.chosen := by
    rw [h.face_partner_of_eq hd hπ hm]
    exact (S.mem_iff _ (S.partner_ne _ (hS (.inl rfl)))).1 (hS (.inl rfl))
  let S' : M'.SideChoice b' := by
    refine ⟨π ⁻¹' S.chosen, fun i hi e => ?_, fun i hi => ?_⟩
    · by_cases him : i = m
      · rw [him] at e
        exact hm₂ (by rwa [e])
      · exact S.partner_ne _ hi ((h.face_partner_of_ne hd hπ hm him (e.trans_ne him)).symm.trans
          (congrArg π e))
    · change π i ∈ S.chosen ↔ π (M'.partner b' i) ∉ S.chosen
      by_cases him : i = m
      · rw [him]
        exact iff_of_true hm₁ hm₂
      by_cases him' : M'.partner b' i = m
      · obtain rfl := him'
        rw [M'.involutive_partner b' i] at hm₂
        exact iff_of_false hm₂ (not_not.2 hm₁)
      · have e := h.face_partner_of_ne hd hπ hm him him'
        rw [e]
        exact S.mem_iff _ fun e' => hi (h.injective_face hπ (e.trans e'))
  let e₀ : Option S'.chosen ≃ S.chosen := Equiv.ofBijective
    (fun t => t.elim ⟨_, hS (.inl rfl)⟩ fun s => ⟨π s.1, s.2⟩) <| by
    have hr := (h.notMem_range_face_iff hd hπ _).2 (.inl rfl)
    constructor
    · rintro (_ | s) (_ | t) hst
      · rfl
      · exact absurd ⟨_, (congrArg Subtype.val hst).symm⟩ hr
      · exact absurd ⟨_, congrArg Subtype.val hst⟩ hr
      · exact congrArg some (Subtype.ext (h.injective_face hπ (congrArg Subtype.val hst)))
    · rintro ⟨s, hs⟩
      by_cases hsr : s ∈ Set.range π
      · obtain ⟨i, rfl⟩ := hsr
        exact ⟨some ⟨i, hs⟩, rfl⟩
      · refine ⟨none, Subtype.ext (((h.notMem_range_face_iff hd hπ s).1 hsr).resolve_right
          fun e => ?_).symm⟩
        rw [e, ← M.partner_faceOf b] at hs
        exact (S.mem_iff _ (S.partner_ne _ (hS (.inr rfl)))).1 (hS (.inr rfl)) hs
  let e' := Equiv.optionSubtypeNe (⟨m, hm₁⟩ : S'.chosen)
  exact ⟨S, S', _, inferInstance, e', (Equiv.optionCongr e').trans e₀, rfl, rfl, fun t => rfl⟩

end IsEdgeErasure

end TuraevViro.CombinatorialThreeManifold
