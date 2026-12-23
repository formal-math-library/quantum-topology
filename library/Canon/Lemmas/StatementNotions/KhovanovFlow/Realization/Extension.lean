/-
Extending a map of a compact subspace by a constant.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending a map of a compact subspace by a constant

Let a compact space `K` be embedded in a Hausdorff space `A`, and let a map of `K` be given that has
the value `y` at all points of the frontier of `K`. It extends to `A` with the value `y` outside
`K`.

## Main results

* `StatementNotions.KhovanovFlow.exists_extension_const`: the extension.
-/

open Set Topology

namespace StatementNotions.KhovanovFlow

/-- **Extension by a constant.** -/
theorem exists_extension_const {A K Y : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] {E : K → A} (hE : Continuous E)
    (hinj : Function.Injective E) {q : K → Y} (hq : Continuous q) {y : Y}
    (h : ∀ k, q k ≠ y → range E ∈ 𝓝 (E k)) :
    ∃ f : C(A, Y), (∀ k, f (E k) = q k) ∧ ∀ a ∉ range E, f a = y := by
  classical
  set f : A → Y := fun a => if h : ∃ k, E k = a then q h.choose else y with hf
  have h₁ : ∀ k, f (E k) = q k := fun k => by
    have h : ∃ k', E k' = E k := ⟨k, rfl⟩
    exact (dif_pos h).trans (congrArg q (hinj h.choose_spec))
  have h₂ : ∀ a ∉ range E, f a = y := fun a ha => dif_neg ha
  refine ⟨⟨f, continuous_iff_isClosed.2 fun C hC => ?_⟩, h₁, h₂⟩
  have h₃ : IsClosed (E '' (q ⁻¹' C)) := ((hC.preimage hq).isCompact.image hE).isClosed
  have h₄ : ∀ k, E k ∈ f ⁻¹' C ↔ k ∈ q ⁻¹' C := fun k => by rw [mem_preimage, h₁, mem_preimage]
  have h₅ : ∀ a ∉ range E, (a ∈ f ⁻¹' C ↔ y ∈ C) := fun a ha => by rw [mem_preimage, h₂ a ha]
  by_cases hy : y ∈ C
  · convert h₃.union (isClosed_closure (s := (range E)ᶜ)) using 1
    ext a
    by_cases haE : a ∈ range E
    · obtain ⟨k, rfl⟩ := haE
      rw [h₄]
      refine ⟨fun hk => Or.inl ⟨k, hk, rfl⟩, ?_⟩
      rintro (⟨k', hk', hkk⟩ | hk)
      · exact hinj hkk ▸ hk'
      · rw [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds] at hk
        by_contra hk'
        exact hk (h k fun hky => hk' (by rwa [mem_preimage, hky]))
    · exact ⟨fun _ => Or.inr (subset_closure haE), fun _ => (h₅ a haE).2 hy⟩
  · convert h₃ using 1
    ext a
    by_cases haE : a ∈ range E
    · obtain ⟨k, rfl⟩ := haE
      rw [h₄]
      exact ⟨fun hk => ⟨k, hk, rfl⟩, fun ⟨k', hk', hkk⟩ => hinj hkk ▸ hk'⟩
    · exact ⟨fun ha => absurd ((h₅ a haE).1 ha) hy, fun ⟨k, _, hk⟩ => absurd ⟨k, hk⟩ haE⟩

end StatementNotions.KhovanovFlow
