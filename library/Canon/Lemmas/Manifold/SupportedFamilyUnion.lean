/-
Supported families with disjoint supports.
-/
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Supported families with disjoint supports

Finitely many families supported in disjoint sets combine to one family supported in their union
that is each of them on its set.

## Main results

* `Manifold.exists_supportedFamily_iUnion`
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Families with disjoint supports combine.** -/
theorem exists_supportedFamily_iUnion {α : Type*} [Finite α] {O : α → Set E}
    (hO : Pairwise (Disjoint on O)) {Θ : α → ℝ → E → E}
    (h : ∀ a, IsSupportedFamily (O a) (Θ a)) :
    ∃ Θ' : ℝ → E → E, IsSupportedFamily (⋃ a, O a) Θ' ∧
      ∀ a t, ∀ x ∈ O a, Θ' t x = Θ a t x := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ s : Finset α, ∃ Θ' : ℝ → E → E, IsSupportedFamily (⋃ a ∈ s, O a) Θ' ∧
      ∀ a ∈ s, ∀ t, ∀ x ∈ O a, Θ' t x = Θ a t x by
    obtain ⟨Θ', h1, h2⟩ := this Finset.univ
    exact ⟨Θ', h1.mono (iUnion₂_subset fun a _ => subset_iUnion O a),
      fun a => h2 a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, .refl _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a s has ih =>
    obtain ⟨Θ', h1, h2⟩ := ih
    have hdisj : ∀ b ∈ s, ∀ x ∈ O b, x ∉ O a := fun b hb x hx hxa =>
      (hO (show b ≠ a from fun e => has (e ▸ hb))).le_bot ⟨hx, hxa⟩
    have hu : ∀ x ∈ O a, x ∉ ⋃ b ∈ s, O b := fun x hxa hx => by
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
      exact hdisj b hb x hxb hxa
    refine ⟨fun t x => Θ a t (Θ' t x), (h a).mono (subset_biUnion_of_mem (u := O)
      (Finset.mem_insert_self a s)) |>.comp (h1.mono (biUnion_subset_biUnion_left
        fun b hb => Finset.mem_insert_of_mem hb)), fun b hb t x hx => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · show Θ b t (Θ' t x) = _
      rw [h1.eq_of_notMem t (hu x hx)]
    · show Θ a t (Θ' t x) = _
      rw [h2 b hb t x hx, (h a).eq_of_notMem t (hdisj b hb _ ((h b).mapsTo t hx))]

end Manifold

end
