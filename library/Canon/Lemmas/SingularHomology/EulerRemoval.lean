/-
The Euler characteristic of a space less closed subsets of open pieces.
-/
import Canon.Lemmas.SingularHomology.CellComplement.Basic
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# The Euler characteristic of a space less closed subsets of open pieces

Let `Z i` be a closed subset of an open piece `W i` of a space `X`, for finitely many `i`, where no
piece meets the subset of another one.  By Mayer–Vietoris
`χ(X ∖ ⋃ Z i) = χ(X) + ∑ (χ(W i ∖ Z i) - χ(W i))`.

## Main results

* `AlgebraicTopology.eulerCharacteristic_compl_image`: one piece.
* `AlgebraicTopology.eulerCharacteristic_compl_biUnion_image`: several pieces.
-/

open Set Topology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- **Removing a closed subset `Z` of an open piece `W`.** -/
theorem eulerCharacteristic_compl_image {W : Type} [TopologicalSpace W] {e : W → X}
    (he : IsOpenEmbedding e) {Z : Set W} (hZ : IsClosed (e '' Z)) {N : ℕ}
    (hW : IsHomologyFinite W N) (hI : IsHomologyFinite ↥Zᶜ N) :
    ((∃ n, IsHomologyFinite X n) ↔ ∃ n, IsHomologyFinite ↥(e '' Z)ᶜ n) ∧
      ((∃ n, IsHomologyFinite X n) → eulerCharacteristic ↥(e '' Z)ᶜ =
        eulerCharacteristic X + (eulerCharacteristic ↥Zᶜ - eulerCharacteristic W)) := by
  have hUV : interior (e '' Z)ᶜ ∪ interior (range e) = univ := by
    rw [hZ.isOpen_compl.interior_eq, he.isOpen_range.interior_eq]
    exact eq_univ_of_forall fun x => (em (x ∈ e '' Z)).symm.imp id fun h => image_subset_range e Z h
  let eI : ↥Zᶜ ≃ₜ ↥((e '' Z)ᶜ ∩ range e) :=
    (he.isEmbedding.homeomorphImage Zᶜ).trans (Homeomorph.setCongr (by
      rw [inter_comm, ← sdiff_eq, image_compl_eq_range_sdiff_image he.injective]))
  let eV : W ≃ₜ ↥(range e) := he.isEmbedding.toHomeomorph
  have fU : ∀ n, IsHomologyFinite X n → IsHomologyFinite ↥(e '' Z)ᶜ (max n N) := fun n h =>
    IsHomologyFinite.left_of_cover hUV (h.mono (le_max_left _ _))
      ((hI.of_homeomorph eI).mono (le_max_right _ _))
  have key : ∀ n, IsHomologyFinite ↥(e '' Z)ᶜ n → _ := fun n h =>
    IsHomologyFinite.of_cover _ _ hUV (h.mono (le_max_left n N))
      ((hW.of_homeomorph eV).mono (le_max_right _ _))
      ((hI.of_homeomorph eI).mono (le_max_right _ _))
  refine ⟨⟨fun ⟨n, h⟩ => ⟨_, fU n h⟩, fun ⟨n, h⟩ => ⟨_, (key n h).1⟩⟩, fun ⟨n, h⟩ => ?_⟩
  rw [(key _ (fU n h)).2, ← eulerCharacteristic_eq_of_homeomorph eV,
    ← eulerCharacteristic_eq_of_homeomorph eI]
  ring

/-- **Removing closed subsets `Z i` of open pieces `W i`**, none of which meets another `Z j`. -/
theorem eulerCharacteristic_compl_biUnion_image {ι : Type*} (s : Finset ι) {W : ι → Type}
    [∀ i, TopologicalSpace (W i)] (e : ∀ i, W i → X) (he : ∀ i ∈ s, IsOpenEmbedding (e i))
    (Z : ∀ i, Set (W i)) (hZ : ∀ i ∈ s, IsClosed (e i '' Z i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (range (e i)) (e j '' Z j)) {N : ℕ}
    (hW : ∀ i ∈ s, IsHomologyFinite (W i) N) (hI : ∀ i ∈ s, IsHomologyFinite ↥(Z i)ᶜ N) :
    ((∃ n, IsHomologyFinite X n) ↔ ∃ n, IsHomologyFinite ↥(⋃ i ∈ s, e i '' Z i)ᶜ n) ∧
      ((∃ n, IsHomologyFinite X n) → eulerCharacteristic ↥(⋃ i ∈ s, e i '' Z i)ᶜ =
        eulerCharacteristic X +
          ∑ i ∈ s, (eulerCharacteristic ↥(Z i)ᶜ - eulerCharacteristic (W i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let u : X ≃ₜ ↥(⋃ i ∈ (∅ : Finset ι), e i '' Z i)ᶜ :=
      (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (by simp))
    exact ⟨⟨fun ⟨n, h⟩ => ⟨n, h.of_homeomorph u⟩, fun ⟨n, h⟩ => ⟨n, h.of_homeomorph u.symm⟩⟩,
      fun _ => by simp [← eulerCharacteristic_eq_of_homeomorph u]⟩
  | insert a t ha ih =>
    obtain ⟨hf, hc⟩ := ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
      (fun i hi => hZ i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hW i (Finset.mem_insert_of_mem hi))
      fun i hi => hI i (Finset.mem_insert_of_mem hi)
    have haS := Finset.mem_insert_self a t
    set U : Set X := (⋃ i ∈ t, e i '' Z i)ᶜ with hU
    have haU : ∀ z, e a z ∈ U := fun z hz => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hz
      exact (hd a haS i (Finset.mem_insert_of_mem hi) fun h' => ha (h' ▸ hi)).le_bot
        ⟨mem_range_self z, h⟩
    let e' : W a → U := fun z => ⟨e a z, haU z⟩
    have he' : IsOpenEmbedding e' := IsOpenEmbedding.of_isEmbedding_isOpenMap
      ((he a haS).isEmbedding.codRestrict U haU) ((he a haS).isOpenMap.codRestrict haU)
    have hZ' : e' '' Z a = Subtype.val ⁻¹' (e a '' Z a) := by
      ext x
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext h⟩⟩
    obtain ⟨hf', hc'⟩ := eulerCharacteristic_compl_image he'
      (hZ' ▸ (hZ a haS).preimage continuous_subtype_val) (hW a haS) (hI a haS)
    let u : ↥(e' '' Z a)ᶜ ≃ₜ ↥(⋃ i ∈ insert a t, e i '' Z i)ᶜ :=
      SingularHomology.subspaceHomeomorph _
        (show (⋃ i ∈ insert a t, e i '' Z i)ᶜ ⊆ U by
          rw [hU, Finset.set_biUnion_insert]
          exact compl_subset_compl.2 subset_union_right)
        fun x => by
          rw [hZ', Finset.set_biUnion_insert, compl_union, mem_compl_iff, mem_preimage,
            mem_inter_iff, mem_compl_iff]
          exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    refine ⟨hf.trans (hf'.trans ⟨fun ⟨n, h⟩ => ⟨n, h.of_homeomorph u⟩,
      fun ⟨n, h⟩ => ⟨n, h.of_homeomorph u.symm⟩⟩), fun h => ?_⟩
    rw [← eulerCharacteristic_eq_of_homeomorph u, hc' (hf.1 h), hc h, Finset.sum_insert ha]
    ring

end AlgebraicTopology
