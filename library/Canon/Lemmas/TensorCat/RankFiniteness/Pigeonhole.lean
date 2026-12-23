/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# A pigeonhole principle for a relation with boundedly many classes

Let `r` be a symmetric and transitive relation such that among any `B + 1` elements two at
distinct places are related.  Then among `B * M + 1` elements some `M + 1`, at distinct places,
are pairwise related: a maximal family of pairwise unrelated elements has at most `B` members,
every other element is related to one of them, and one of the members is related to more than
`M - 1` of the others.

This is the counting step of the proof of rank finiteness for modular categories: finitely many
classes for a coarse equivalence, boundedly many refinements inside each class.

## Main results

* `TensorCat.exists_injective_forall_rel_of_bound`: the pigeonhole principle above.
-/

namespace TensorCat

/-- **Pigeonhole for a relation with boundedly many classes.**  If among any `B + 1` elements two
at distinct places are related by the symmetric transitive relation `r`, then among `B * M + 1`
elements some `M + 1` at distinct places are pairwise related.  Reflexivity is not assumed. -/
theorem exists_injective_forall_rel_of_bound {ι : Type*} (r : ι → ι → Prop)
    (hsymm : ∀ a b, r a b → r b a) (htrans : ∀ a b c, r a b → r b c → r a c) (B M : ℕ)
    (hB : ∀ f : Fin (B + 1) → ι, ∃ i j, i ≠ j ∧ r (f i) (f j))
    (g : Fin (B * M + 1) → ι) :
    ∃ f : Fin (M + 1) → Fin (B * M + 1), Function.Injective f ∧
      ∀ i j, i ≠ j → r (g (f i)) (g (f j)) := by
  classical
  -- a set of indices with pairwise unrelated values, of the largest cardinality
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset (Fin (B * M + 1)) =>
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ r (g a) (g b)) Finset.card ⟨∅, by simp⟩
  have hTP : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ r (g a) (g b) := (Finset.mem_filter.1 hT).2
  -- it has at most `B` members
  have hcard : T.card ≤ B := by
    by_contra hlt
    have hle : B + 1 ≤ T.card := by omega
    obtain ⟨i, j, hij, hr⟩ := hB fun i => g (T.orderEmbOfCardLe hle i)
    exact hTP _ (T.orderEmbOfCardLe_mem hle i) _ (T.orderEmbOfCardLe_mem hle j)
      (fun h => hij ((T.orderEmbOfCardLe hle).injective h)) hr
  -- every other index is related to a member
  have hrel : ∀ i, i ∉ T → ∃ t ∈ T, r (g i) (g t) := by
    intro i hi
    by_contra hno
    have hno' : ∀ t ∈ T, ¬ r (g i) (g t) := fun t ht h => hno ⟨t, ht, h⟩
    have hins : insert i T ∈ Finset.univ.filter fun T : Finset (Fin (B * M + 1)) =>
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ r (g a) (g b) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha b hb hab => ?_⟩
      rcases Finset.mem_insert.1 ha with hai | haT
      · rcases Finset.mem_insert.1 hb with hbi | hbT
        · exact absurd (hai.trans hbi.symm) hab
        · rw [hai]
          exact hno' b hbT
      · rcases Finset.mem_insert.1 hb with hbi | hbT
        · rw [hbi]
          exact fun h => hno' a haT (hsymm _ _ h)
        · exact hTP a haT b hbT hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hi] at this
    omega
  -- send every index to a member related to it, a member to itself
  choose! φ hφT hφr using hrel
  let ψ : Fin (B * M + 1) → Fin (B * M + 1) := fun i => if i ∈ T then i else φ i
  have hψT : ∀ i ∈ (Finset.univ : Finset (Fin (B * M + 1))), ψ i ∈ T := by
    intro i _
    by_cases hi : i ∈ T
    · simpa only [ψ, if_pos hi] using hi
    · simpa only [ψ, if_neg hi] using hφT i hi
  have hlt : T.card * M < (Finset.univ : Finset (Fin (B * M + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right M hcard)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hψT hlt
  -- the indices sent to `y` are pairwise related
  have hpair : ∀ i j, ψ i = y → ψ j = y → i ≠ j → r (g i) (g j) := by
    intro i j hi hj hij
    by_cases hiT : i ∈ T
    · by_cases hjT : j ∈ T
      · simp only [ψ, if_pos hiT] at hi
        simp only [ψ, if_pos hjT] at hj
        exact absurd (hi.trans hj.symm) hij
      · simp only [ψ, if_pos hiT] at hi
        simp only [ψ, if_neg hjT] at hj
        have := hφr j hjT
        rw [hj, ← hi] at this
        exact hsymm _ _ this
    · by_cases hjT : j ∈ T
      · simp only [ψ, if_neg hiT] at hi
        simp only [ψ, if_pos hjT] at hj
        have := hφr i hiT
        rwa [hi, ← hj] at this
      · simp only [ψ, if_neg hiT] at hi
        simp only [ψ, if_neg hjT] at hj
        have h1 := hφr i hiT
        have h2 := hφr j hjT
        rw [hi] at h1
        rw [hj] at h2
        exact htrans _ _ _ h1 (hsymm _ _ h2)
  have hle : M + 1 ≤ (Finset.univ.filter fun i => ψ i = y).card := hy
  refine ⟨fun i => (Finset.univ.filter fun i => ψ i = y).orderEmbOfCardLe hle i,
    (Finset.orderEmbOfCardLe _ hle).injective, fun i j hij => ?_⟩
  exact hpair _ _ (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ hle i)).2
    (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ hle j)).2
    fun h => hij ((Finset.orderEmbOfCardLe _ hle).injective h)

end TensorCat
