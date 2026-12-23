/-
Uniform closeness near the diagonal.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Uniform closeness near the diagonal

Closeness in a space without a metric is measured by neighbourhoods of the diagonal.  Maps
continuous over compact parameter sets take close points to close points, points close to a
closed set are in a given neighbourhood of it, and a property which holds eventually for every
degree of closeness can be met by one sequence of choices.

## Main results

* `Topology.exists_nhdsSet_diagonal_forall`: continuity over compact parameters is uniform.
* `Topology.exists_nhdsSet_diagonal_mem`: close to a closed set is inside a neighbourhood.
* `Topology.exists_seq_forall_eventually`: diagonal choice.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

/-- Maps continuous at the points of a compact set of parameters times a closed set take points
close to the set and to each other to close points, uniformly in the parameter. -/
theorem exists_nhdsSet_diagonal_forall {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] {f : P × X → Z} {K : Set P} {C : Set X} (hK : IsCompact K)
    (hC : IsClosed C) (hf : ∀ p ∈ K, ∀ x ∈ C, ContinuousAt f (p, x)) {V : Set (Z × Z)}
    (hV : V ∈ 𝓝ˢ (diagonal Z)) :
    ∃ W ∈ 𝓝ˢ (diagonal X), ∀ p ∈ K, ∀ x x', x ∈ C → (x, x') ∈ W →
      (f (p, x), f (p, x')) ∈ V := by
  refine ⟨{w | w.1 ∈ C → ∀ p ∈ K, (f (p, w.1), f (p, w.2)) ∈ V}, mem_nhdsSet_iff_forall.2 ?_,
    fun p hp x x' hx hw => hw hx p hp⟩
  rintro ⟨x, x'⟩ (rfl : x = x')
  by_cases hx : x ∈ C
  · have h : ∀ᶠ w : X × X in 𝓝 (x, x), ∀ p ∈ K, (f (p, w.1), f (p, w.2)) ∈ V := by
      refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
      have h1 : Tendsto (fun z : (X × X) × P => (f (z.2, z.1.1), f (z.2, z.1.2)))
          (𝓝 ((x, x), p)) (𝓝 (f (p, x), f (p, x))) :=
        ((hf p hp x hx).tendsto.comp
          ((by fun_prop : Continuous fun z : (X × X) × P => (z.2, z.1.1)).tendsto' _ _
            rfl)).prodMk_nhds
          ((hf p hp x hx).tendsto.comp
            ((by fun_prop : Continuous fun z : (X × X) × P => (z.2, z.1.2)).tendsto' _ _ rfl))
      exact h1.eventually (mem_nhdsSet_iff_forall.1 hV _ rfl)
    exact h.mono fun w hw _ => hw
  · exact mem_of_superset ((hC.isOpen_compl.preimage continuous_fst).mem_nhds hx)
      fun w hw h => (hw h).elim

/-- Points close to a point of a closed set lie in a given neighbourhood of the set. -/
theorem exists_nhdsSet_diagonal_mem {X : Type*} [TopologicalSpace X] {C O : Set X}
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ W ∈ 𝓝ˢ (diagonal X), ∀ x ∈ C, ∀ x', (x, x') ∈ W → x' ∈ O := by
  refine ⟨Cᶜ ×ˢ univ ∪ univ ×ˢ O, ((hC.isOpen_compl.prod isOpen_univ).union
    (isOpen_univ.prod hO)).mem_nhdsSet.2 ?_,
    fun x hx x' h => (h.resolve_left fun h' => h'.1 hx).2⟩
  rintro ⟨x, x'⟩ (rfl : x = x')
  by_cases hx : x ∈ C
  · exact Or.inr ⟨trivial, hCO hx⟩
  · exact Or.inl ⟨hx, trivial⟩

/-- Closeness can be turned round. -/
theorem swap_mem_nhdsSet_diagonal {X : Type*} [TopologicalSpace X] {V : Set (X × X)}
    (hV : V ∈ 𝓝ˢ (diagonal X)) : Prod.swap ⁻¹' V ∈ 𝓝ˢ (diagonal X) :=
  continuous_swap.tendsto_nhdsSet (by rintro ⟨x, x'⟩ (rfl : x = x'); rfl) hV

/-- If for every degree in a countable list a choice is possible at all large steps, one sequence
of choices has every degree at all large steps. -/
theorem exists_seq_forall_eventually {α : Type*} [Nonempty α] {Q : ℕ → ℕ → α → Prop}
    (hmono : ∀ m m' k x, m ≤ m' → Q m' k x → Q m k x) (hQ : ∀ m, ∀ᶠ k in atTop, ∃ x, Q m k x) :
    ∃ f : ℕ → α, ∀ m, ∀ᶠ k in atTop, Q m k (f k) := by
  classical
  choose K hK using fun m => eventually_atTop.1 (hQ m)
  let good : ℕ → ℕ → Prop := fun k m => ∃ x, Q m k x
  let lev : ℕ → ℕ := fun k => Nat.findGreatest (good k) k
  have hchoice : ∀ k, ∃ x, ∀ m, m ≤ k → good k m → Q m k x := fun k => by
    by_cases h : ∃ m ≤ k, good k m
    · obtain ⟨m₀, hm₀, hg⟩ := h
      obtain ⟨x, hx⟩ := Nat.findGreatest_spec hm₀ hg
      exact ⟨x, fun m hm hgm => hmono m _ k x (Nat.le_findGreatest hm hgm) hx⟩
    · exact ⟨Classical.arbitrary α, fun m hm hgm => (h ⟨m, hm, hgm⟩).elim⟩
  choose f hf using hchoice
  exact ⟨f, fun m => eventually_atTop.2 ⟨max (K m) m, fun k hk =>
    hf k m ((le_max_right _ _).trans hk) (hK m k ((le_max_left _ _).trans hk))⟩⟩

end Topology
