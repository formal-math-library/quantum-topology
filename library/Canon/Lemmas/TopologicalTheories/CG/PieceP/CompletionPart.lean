/-
The part of a completion off the boundary and the branch set.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DiscTower

/-!
# The completion of a degree cover off the boundary and the branch set

Let `C` be the cover with `n` sheets of a degree on the complement of `S` and let the image of a
map into its completion be the part over a set `R`.  Off this image and the branch set the
completion is the part of `C` over the complement of `R ∪ S`, and its projection there is a
finite covering, hence closed.

## Main results

* `FarTopology.CG.DegreeCover.exists_completionPart`: the identification and the projection.
-/

open Set Function Topology AlgebraicTopology CassonGordon

noncomputable section

namespace FarTopology.CG.DegreeCover

variable {X : Type} [TopologicalSpace X] {R S : Set X} {a : singularCochain ↥Sᶜ ℤ 1} {n : ℕ}
  (C : DegreeCover a n) {N : Type}

/-- **The part of the completion off the boundary and the branch set.** -/
theorem exists_completionPart [NeZero n] {iP : N → Completion C.proj}
    (hiP : range iP = Completion.proj ⁻¹' R) {j : C(↥(R ∪ S)ᶜ, ↥Sᶜ)}
    (hj : ∀ w, (j w : X) = w) :
    ∃ (h : ↥(C.proj ⁻¹' range j) ≃ₜ
        ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' S)ᶜ)
      (θ : ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' S)ᶜ → ↥(R ∪ S)ᶜ),
      (∀ u, (h u : Completion C.proj) = Completion.ofCover u.1) ∧
      (∀ v, (θ v : X) = Completion.proj v.1) ∧
      IsCoveringMap θ ∧ IsClosedMap θ ∧ ∀ w, (θ ⁻¹' {w}).Finite := by
  have hj' : ∀ {z : ↥Sᶜ}, (z : X) ∉ R → z ∈ range j := fun {z} hz =>
    ⟨⟨z, fun h => h.elim hz z.2⟩, Subtype.ext (hj _)⟩
  have hι := Completion.isOpenEmbedding_ofCover (p := ⇑C.proj) C.proj.continuous
  let g : ↥(C.proj ⁻¹' range j) → ↥(range iP ∪ Completion.proj (p := C.proj) ⁻¹' S)ᶜ := fun u =>
    ⟨Completion.ofCover u.1, by
      rw [mem_compl_iff, hiP, mem_union, not_or]
      obtain ⟨w, hw⟩ := u.2
      refine ⟨fun h => w.2 (Or.inl ?_), (C.proj u.1).2⟩
      have h' : (C.proj u.1 : X) ∈ R := h
      rwa [← hw, hj] at h'⟩
  have hg : IsEmbedding g :=
    IsEmbedding.of_comp ((hι.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (hι.isEmbedding.comp IsEmbedding.subtypeVal)
  have hgs : Surjective g := fun v => by
    obtain ⟨hvP, hvS⟩ := not_or.1 (fun h : v.1 ∈ range iP ∨ v.1 ∈ Completion.proj ⁻¹' S => v.2 h)
    obtain ⟨z, hz⟩ := Completion.exists_ofCover_of_proj_notMem hvS
    exact ⟨⟨z, hj' fun h => hvP (hiP.superset (by rw [mem_preimage, ← hz]; exact h))⟩,
      Subtype.ext hz⟩
  let h := hg.toHomeomorphOfSurjective hgs
  have hje : IsEmbedding j :=
    IsEmbedding.of_comp j.continuous continuous_subtype_val
      (by rw [show Subtype.val ∘ j = Subtype.val from funext hj]; exact IsEmbedding.subtypeVal)
  let k := hje.toHomeomorph
  let π : ↥(C.proj ⁻¹' range j) → ↥(R ∪ S)ᶜ := k.symm ∘ (range j).restrictPreimage C.proj
  have hfib : ∀ y, (C.proj ⁻¹' {y}).Finite := fun y => finite_coe_iff.1
    (Nat.card_pos_iff.1 ((C.card_fiber y).symm ▸ NeZero.pos n)).2
  have hπ : IsCoveringMap π := (C.isCoveringMap.restrictPreimage _).homeomorph_comp k.symm
  refine ⟨h, π ∘ h.symm, fun u => rfl, fun v => ?_, hπ.comp_homeomorph h.symm,
    (k.symm.isClosedMap.comp (C.isClosedMap_proj.restrictPreimage _)).comp h.symm.isClosedMap,
    fun w => ?_⟩
  · conv_rhs => rw [← h.apply_symm_apply v]
    show (k.symm _ : X) = (C.proj _ : X)
    rw [← hj, show j (k.symm _) = _ from congrArg Subtype.val (k.apply_symm_apply _)]
    rfl
  · refine ((hfib (j w)).preimage (f := fun v => (h.symm v).1)
      (Subtype.val_injective.comp h.symm.injective).injOn).subset fun v hv => ?_
    show C.proj (h.symm v).1 = j w
    rw [← show π (h.symm v) = w from hv]
    exact (congrArg Subtype.val
      (k.apply_symm_apply ((range j).restrictPreimage C.proj (h.symm v)))).symm

end FarTopology.CG.DegreeCover

end
