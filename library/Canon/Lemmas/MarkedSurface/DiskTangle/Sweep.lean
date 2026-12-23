/-
The sweep of an arc of a curve diagram across a lens.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerChainFinal
import Canon.Lemmas.MarkedSurface.DiskTangle.Star

/-!
# Sweeping an arc across a lens

A state sum `N` on the curve diagrams of a space with finitely many marked points does not change
when an arc `α` of a diagram is swept across a lens `B` to the arc `β`, the rest `K₀` of the
diagram crossing the two arcs transversally, provided that nothing of `K₀` enters the lens at a
corner that is not marked.  At a marked corner any number of rays of `K₀` may start into the
lens: there the arc `α` is first turned past these rays one at a time, each step being a sweep
across a small lens that meets the rest of the diagram in one ray, and then the lens has free
corners.

## Main results

* `MarkedSurface.IsStateSum.sweep`: the sweep.
-/

open Topology Metric Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- The first step of a sweep at a marked corner `a`: the arc `α` is replaced by an arc `α₁`
that leaves `a` next to `β`, without changing the state sum, and nothing of `K₀` enters the new
lens at `a`. -/
private theorem IsStateSum.exists_sweep_corner (hN : IsStateSum M N) (hM : M.Finite)
    {B K₀ α β : Set S} {a b : S} (h : IsSweep M B K₀ α β a b) (ha : a ∈ M) :
    ∃ α₁ B₁ : Set S, IsSweep M B₁ K₀ α₁ β a b ∧ B₁ ⊆ B ∧ (∃ U ∈ 𝓝 a, K₀ ∩ B₁ ∩ U ⊆ {a}) ∧
      N (K₀ ∪ α) = N (K₀ ∪ α₁) := by
  suffices hstep : ∀ (α' T τ τ' ρ : Set S) (c y : S), N (K₀ ∪ α) = N (K₀ ∪ α') → τ ⊆ α' →
      c ∈ α' → IsSweep M T (K₀ ∪ (α' \ τ) ∪ {c}) τ τ' a c → Jordan.IsArc ρ a y → ρ ⊆ K₀ →
      ρ ⊆ T → ρ ∩ (τ ∪ τ') = {a, y} → y ∈ τ' → y ≠ c →
      (K₀ ∪ (α' \ τ) ∪ {c}) ∩ T ⊆ ρ ∪ {c} → N (K₀ ∪ α) = N (K₀ ∪ (τ' ∪ (α' \ τ) ∪ {c})) by
    obtain ⟨α₁, B₁, h1, hB₁, hB₁B, ha'⟩ :=
      h.exists_corner_chain ha (fun α' => N (K₀ ∪ α) = N (K₀ ∪ α')) rfl hstep
    exact ⟨α₁, B₁, hB₁, hB₁B, ha', h1⟩
  intro α' T τ τ' ρ c y hα' hτ hc hT hρ hρK hρT hρτ hy hyc hKT
  have h1 := hN.star hM hT ha hρ (fun x hx => Or.inl (Or.inl (hρK hx))) hρT hρτ hy hyc hKT
  have e1 : K₀ ∪ α' \ τ ∪ {c} ∪ τ = K₀ ∪ α' := by
    ext x
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (((hx | hx) | rfl) | hx)
      · exact Or.inl hx
      · exact Or.inr hx.1
      · exact Or.inr hc
      · exact Or.inr (hτ hx)
    · rintro (hx | hx)
      · exact Or.inl (Or.inl (Or.inl hx))
      · by_cases hxτ : x ∈ τ
        · exact Or.inr hxτ
        · exact Or.inl (Or.inl (Or.inr ⟨hx, hxτ⟩))
  have e2 : K₀ ∪ α' \ τ ∪ {c} ∪ τ' = K₀ ∪ (τ' ∪ α' \ τ ∪ {c}) := by
    ext x
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    tauto
  rw [hα', ← e2, ← e1]
  exact h1

/-- The sweep when nothing of `K₀` enters the lens at the second corner. -/
private theorem IsStateSum.sweep_aux (hN : IsStateSum M N) (hM : M.Finite) {B K₀ α β : Set S}
    {a b : S} (h : IsSweep M B K₀ α β a b)
    (ha : a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a})
    (hb : ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) :
    N (K₀ ∪ α) = N (K₀ ∪ β) := by
  by_cases haM : a ∈ M
  · obtain ⟨α₁, B₁, hB₁, hB₁B, ha', h1⟩ := hN.exists_sweep_corner hM h haM
    obtain ⟨D, C, hD⟩ := hB₁.exists_isRoom hM
    obtain ⟨U, hU, hUb⟩ := hb
    rw [h1]
    exact hN.sweep_of_ends hM hB₁ hD ha'
      ⟨U, hU, (inter_subset_inter_left _ (inter_subset_inter_right _ hB₁B)).trans hUb⟩
  · obtain ⟨D, C, hD⟩ := h.exists_isRoom hM
    exact hN.sweep_of_ends hM h hD (ha haM) hb

/-- **The sweep.**  A state sum does not change when an arc `α` of a diagram is swept across a
lens to the arc `β`, the rest `K₀` of the diagram crossing the lens in any way, provided that at
a corner which is not marked nothing of `K₀` enters the lens (the strand through the corner
arrives from outside).  At a marked corner any number of rays of `K₀` may start into the lens.

Both provisos are needed.  If a strand of `K₀` touches `α` at `x` from outside without crossing
it, `K₀ ∪ α` is still a curve diagram with a crossing at `x`, and the two values differ by the
other resolution at `x`.  If the strand of `K₀` through an unmarked corner continues into the
lens, `K₀ ∪ β` has a curl more than `K₀ ∪ α` and the values differ by the sign `-1`. -/
theorem IsStateSum.sweep (hN : IsStateSum M N) (hM : M.Finite) {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b)
    (ha : a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a})
    (hb : b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) :
    N (K₀ ∪ α) = N (K₀ ∪ β) := by
  by_cases hbM : b ∈ M
  · obtain ⟨α₁, B₁, hB₁, hB₁B, hb', h1⟩ := hN.exists_sweep_corner hM h.reverse hbM
    rw [h1]
    refine hN.sweep_aux hM hB₁.reverse (fun haM => ?_) hb'
    obtain ⟨U, hU, hUa⟩ := ha haM
    exact ⟨U, hU, (inter_subset_inter_left _ (inter_subset_inter_right _ hB₁B)).trans hUa⟩
  · exact hN.sweep_aux hM h ha (hb hbM)

end MarkedSurface
