/-
The completion over an embedded closed subspace.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion

/-!
# The completion over a subspace

Let `e : S → X` be an injective map and `q : M → S` a map of a compact space that is injective
over `e ⁻¹' Z` and onto it.  A lift of `e ∘ q` off that set to the covering `p` of `Zᶜ`, one-to-one
onto the part of the covering over `S`, makes `M` the part of the completion of `p` over `S`.

## Main results

* `FarTopology.CG.exists_embedding_completion`.
-/

open Set Topology CassonGordon

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] [T2Space X] {Z : Set X} {E : Type} [TopologicalSpace E]
  [T2Space E] {p : E → ↥Zᶜ} {S M : Type} [TopologicalSpace S] [TopologicalSpace M]

/-- **The completion over a subspace** is any compact space over it that lifts to it off the
branch set. -/
theorem exists_embedding_completion [CompactSpace M] (hZ : IsClosed Z) {e : C(S, X)}
    (he : Function.Injective e) {K : Set S} (hK : e ⁻¹' Z = K) {q : C(M, S)}
    (g : C(↥(q ⁻¹' K)ᶜ, E)) (hg : ∀ m, (p (g m) : X) = e (q m)) (hinj : Function.Injective g)
    (honto : ∀ a y, (p a : X) = e y → ∃ m, g m = a) (hqinj : InjOn q (q ⁻¹' K))
    (hqsurj : K ⊆ range q) :
    ∃ Φ : C(M, Completion p), IsEmbedding Φ ∧ range Φ = Completion.proj ⁻¹' range e ∧
      ∀ m, Completion.proj (Φ m) = e (q m) := by
  classical
  have := Completion.t2Space (p := p)
  have hmem : ∀ {m}, m ∈ q ⁻¹' K → e (q m) ∈ Z := fun {m} h => by
    rw [← hK] at h
    exact h
  let F : M → Completion p := fun m =>
    if h : m ∈ q ⁻¹' K then Completion.ofBranch ⟨e (q m), hmem h⟩
    else Completion.ofCover (g ⟨m, h⟩)
  have hcase : ∀ m, (∃ h : m ∈ q ⁻¹' K, F m = Completion.ofBranch ⟨e (q m), hmem h⟩) ∨
      ∃ h : m ∉ q ⁻¹' K, F m = Completion.ofCover (g ⟨m, h⟩) := fun m =>
    (em (m ∈ q ⁻¹' K)).imp (fun h => ⟨h, dif_pos h⟩) fun h => ⟨h, dif_neg h⟩
  have hproj : ∀ m, Completion.proj (F m) = e (q m) := fun m => by
    rcases hcase m with ⟨h, hF⟩ | ⟨h, hF⟩
    · rw [hF, Completion.proj_ofBranch]
    · rw [hF, Completion.proj_ofCover, hg]
  have hKc : IsClosed (q ⁻¹' K) := by
    rw [← hK]
    exact (hZ.preimage e.continuous).preimage q.continuous
  have hc : Continuous F := by
    refine Completion.continuous_iff.2 ⟨(e.continuous.comp q.continuous).congr
      fun m => (hproj m).symm, fun W hW => ?_⟩
    have h : F ⁻¹' (Completion.ofCover '' W) = Subtype.val '' (g ⁻¹' W) := by
      ext m
      rcases hcase m with ⟨h, hF⟩ | ⟨h, hF⟩
      · refine ⟨fun ⟨b, _, hb⟩ => ?_, fun ⟨m', _, hm'⟩ => absurd h (hm' ▸ m'.2)⟩
        rw [hF] at hb
        exact absurd hb Sum.inl_ne_inr
      · rw [mem_preimage, hF, Completion.ofCover_injective.mem_set_image]
        exact ⟨fun hb => ⟨_, hb, rfl⟩, fun ⟨m', hm', e'⟩ => by subst e'; exact hm'⟩
    rw [h]
    exact hKc.isOpen_compl.isOpenMap_subtype_val _ (hW.preimage g.continuous)
  have hFinj : Function.Injective F := fun m m' hm => by
    have hq : q m = q m' := he (by rw [← hproj, ← hproj, hm])
    rcases hcase m with ⟨h, hF⟩ | ⟨h, hF⟩
    · exact hqinj h (by rwa [mem_preimage, ← hq]) hq
    · rcases hcase m' with ⟨h', hF'⟩ | ⟨h', hF'⟩
      · exact absurd (show m ∈ q ⁻¹' K by rw [mem_preimage, hq]; exact h') h
      · rw [hF, hF'] at hm
        exact congrArg Subtype.val (hinj (Completion.ofCover_injective hm))
  refine ⟨⟨F, hc⟩, (hc.isClosedEmbedding hFinj).isEmbedding, ?_, hproj⟩
  refine subset_antisymm (range_subset_iff.2 fun m => ⟨q m, (hproj m).symm⟩) ?_
  rintro u ⟨y, hy⟩
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨m, rfl⟩ := honto a y hy.symm
    exact ⟨m, dif_neg m.2⟩
  · have hyK : y ∈ K := by
      rw [← hK, mem_preimage, hy]
      exact z.2
    obtain ⟨m, hm⟩ := hqsurj hyK
    refine ⟨m, (Completion.eq_ofBranch_of_proj_mem (u := F m) ?_).trans (congrArg _ ?_)⟩
    · rw [hproj, hm, hy]
      exact z.2
    · exact Subtype.ext ((hproj m).trans (by rw [hm]; exact hy))

end FarTopology.CG
