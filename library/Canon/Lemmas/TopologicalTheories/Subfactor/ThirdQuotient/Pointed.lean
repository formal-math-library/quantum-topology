/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.GraphRigid
import Canon.PrincipalGraph.Pointed

/-!
# The graphs of the crossed 2D2 pair as pointed graphs

The principal graph has eighteen vertices: a cycle of length twelve with six pendant edges. The
dual principal graph has twelve: a cycle of length four, a path of five vertices, and four pendant
edges, two of them at the base and at its twin. Each graph is determined by its numbers of paths
of length two, the first at the class of the base, the second at the other class.

## Main definitions

* `FarTopology.Subfactor.ThirdQuotient.principalPointed`, `dualPointed`: the pointed graphs.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.principalPointed_rigid`, `dualPointed_rigid`.
-/

open Subfactor.AsaedaHaagerupGram
open SmallIndexSubfactors.ExtendedHaagerup (exists_equiv_of_rows)

namespace FarTopology.Subfactor.ThirdQuotient

/-- The edges of the principal graph, from the class of the base. -/
def principalEdges : List (Fin 18 × Fin 18) :=
  [(0, 14), (1, 13), (1, 15), (2, 12), (2, 14), (3, 13), (4, 16), (4, 17), (5, 16), (6, 17),
    (7, 13), (7, 16), (8, 15), (9, 14), (9, 15), (10, 13), (11, 12), (11, 17)]

/-- The principal graph, pointed at `0`. -/
def principalPointed : PointedGraph (Fin 18) :=
  PointedGraph.ofSimpleGraph
    (SimpleGraph.fromRel fun v w : Fin 18 => (v, w) ∈ principalEdges) 0

/-- The edges of the dual principal graph, from the class of the base. -/
def dualEdges : List (Fin 12 × Fin 12) :=
  [(0, 6), (1, 6), (4, 6), (4, 7), (4, 8), (5, 8), (5, 9), (5, 10), (2, 9), (3, 9), (2, 11),
    (3, 11)]

/-- The dual principal graph, pointed at `0`. -/
def dualPointed : PointedGraph (Fin 12) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 12 => (v, w) ∈ dualEdges) 0

/-- The vertices of the principal graph at even distance from the base. -/
abbrev EvenVertex : Type :=
  {v : Fin 18 // (v : ℕ) < 12}

/-- The vertices of the dual principal graph at odd distance from the base. -/
abbrev DualOddVertex : Type :=
  {v : Fin 12 // 6 ≤ (v : ℕ)}

/-- Edges of the principal graph join the two classes. -/
theorem principalPointed_bipartite : ∀ v w : Fin 18, principalPointed.adj v w ≠ 0 →
    ((v : ℕ) < 12 ↔ ¬ (w : ℕ) < 12) := by
  decide

/-- Edges of the dual principal graph join the two classes. -/
theorem dualPointed_bipartite : ∀ v w : Fin 12, dualPointed.adj v w ≠ 0 →
    (6 ≤ (v : ℕ) ↔ ¬ 6 ≤ (w : ℕ)) := by
  decide

/-- **The principal graph is determined by its paths of length two at the class of the base.** -/
theorem principalPointed_rigid (m : ℕ) (e : Fin m → EvenVertex → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : EvenVertex, ∑ j, e j v * e j v' =
      ∑ w, principalPointed.adj v w * principalPointed.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 18 // ¬ (w : ℕ) < 12},
      ∀ j v, e j v = principalPointed.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, principalPointed.adj v w * principalPointed.adj v' w) hgram (by decide)
  have h1 : ∀ v v' : EvenVertex,
      ∑ w, principalPointed.adj v w * principalPointed.adj v' w = 1 → ∃ x, x ∈ S v ∧ x ∈ S v' :=
    fun v v' h => by
      obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
      exact ⟨x, hx, hx'⟩
  have hne : ∀ {x y : Fin m} {v v' : EvenVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, principalPointed.adj v w * principalPointed.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  have hone : ∀ {v : EvenVertex},
      ∑ w, principalPointed.adj v w * principalPointed.adj v w = 1 →
      ∀ {x y : Fin m}, x ∈ S v → y ∈ S v → x = y := fun {v} h {x y} hx hy =>
    Finset.card_le_one.1 (by rw [← Finset.inter_self (S v), hcard, h]) x hx y hy
  obtain ⟨t₁₂, a₂, a₁₁⟩ := h1 ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide)
  obtain ⟨t₁₃, b₃, b₁⟩ := h1 ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  obtain ⟨x, x₃, x₇⟩ := h1 ⟨3, by decide⟩ ⟨7, by decide⟩ (by decide)
  obtain ⟨y, y₃, y₁₀⟩ := h1 ⟨3, by decide⟩ ⟨10, by decide⟩ (by decide)
  obtain ⟨t₁₄, c₀, c₂⟩ := h1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  obtain ⟨z, z₀, z₉⟩ := h1 ⟨0, by decide⟩ ⟨9, by decide⟩ (by decide)
  obtain ⟨t₁₅, d₈, d₁⟩ := h1 ⟨8, by decide⟩ ⟨1, by decide⟩ (by decide)
  obtain ⟨u, u₈, u₉⟩ := h1 ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide)
  obtain ⟨t₁₆, f₅, f₄⟩ := h1 ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide)
  obtain ⟨p, p₅, p₇⟩ := h1 ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  obtain ⟨t₁₇, g₆, g₄⟩ := h1 ⟨6, by decide⟩ ⟨4, by decide⟩ (by decide)
  obtain ⟨q, q₆, q₁₁⟩ := h1 ⟨6, by decide⟩ ⟨11, by decide⟩ (by decide)
  have b₇ : t₁₃ ∈ S ⟨7, by decide⟩ := hone (by decide) x₃ b₃ ▸ x₇
  have b₁₀ : t₁₃ ∈ S ⟨10, by decide⟩ := hone (by decide) y₃ b₃ ▸ y₁₀
  have c₉ : t₁₄ ∈ S ⟨9, by decide⟩ := hone (by decide) z₀ c₀ ▸ z₉
  have d₉ : t₁₅ ∈ S ⟨9, by decide⟩ := hone (by decide) u₈ d₈ ▸ u₉
  have f₇ : t₁₆ ∈ S ⟨7, by decide⟩ := hone (by decide) p₅ f₅ ▸ p₇
  have g₁₁ : t₁₇ ∈ S ⟨11, by decide⟩ := hone (by decide) q₆ g₆ ▸ q₁₁
  let t : Fin 18 → Fin m := ![t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂, t₁₂,
    t₁₂, t₁₃, t₁₄, t₁₅, t₁₆, t₁₇]
  have hmem : ∀ (w : Fin 18) (v : EvenVertex), principalPointed.adj w v ≠ 0 → t w ∈ S v := by
    rintro w v h
    fin_cases w <;> fin_cases v <;>
      first
      | exact absurd h (by decide)
      | exact a₂ | exact a₁₁ | exact b₁ | exact b₃ | exact b₇ | exact b₁₀ | exact c₀ | exact c₂
      | exact c₉ | exact d₁ | exact d₈ | exact d₉ | exact f₄ | exact f₅ | exact f₇ | exact g₄
      | exact g₆ | exact g₁₁
  have hsep : ∀ w w' : Fin 18, ¬ (w : ℕ) < 12 → ¬ (w' : ℕ) < 12 → w ≠ w' →
      ∃ v v' : EvenVertex, principalPointed.adj w v ≠ 0 ∧ principalPointed.adj w' v' ≠ 0 ∧
        ∑ x, principalPointed.adj v x * principalPointed.adj v' x = 0 := by
    decide +kernel
  refine exists_equiv_of_rows e hrow (fun w v => principalPointed.adj w v) (by decide)
    (fun w => ¬ (w : ℕ) < 12)
    (fun w v h => (principalPointed_bipartite v w (by rwa [principalPointed.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [principalPointed.adj_comm v, principalPointed.adj_comm v'])) t
    (fun w w' hw hw' h => ?_) hmem
  by_contra hww
  obtain ⟨v, v', hv, hv', h0⟩ := hsep w w' hw hw' hww
  exact hne (hmem w v hv) (hmem w' v' hv') h0 h

/-- **The dual principal graph is determined by its paths of length two at the odd class.** -/
theorem dualPointed_rigid (m : ℕ) (e : Fin m → DualOddVertex → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : DualOddVertex, ∑ j, e j v * e j v' =
      ∑ w, dualPointed.adj v w * dualPointed.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 12 // ¬ 6 ≤ (w : ℕ)},
      ∀ j v, e j v = dualPointed.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, dualPointed.adj v w * dualPointed.adj v' w) hgram (by decide)
  have h1 : ∀ v v' : DualOddVertex,
      ∑ w, dualPointed.adj v w * dualPointed.adj v' w = 1 → ∃ x, x ∈ S v ∧ x ∈ S v' :=
    fun v v' h => by
      obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
      exact ⟨x, hx, hx'⟩
  have hne : ∀ {x y : Fin m} {v v' : DualOddVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, dualPointed.adj v w * dualPointed.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  have hsize : ∀ v : DualOddVertex,
      (S v).card = ∑ w, dualPointed.adj v w * dualPointed.adj v w := fun v => by
    rw [← Finset.inter_self (S v), hcard]
  have hone : ∀ {v : DualOddVertex}, ∑ w, dualPointed.adj v w * dualPointed.adj v w = 1 →
      ∀ {x y : Fin m}, x ∈ S v → y ∈ S v → x = y := fun {v} h {x y} hx hy =>
    Finset.card_le_one.1 (by rw [hsize, h]) x hx y hy
  obtain ⟨t₄, a₇, a₆⟩ := h1 ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)
  obtain ⟨x, x₇, x₈⟩ := h1 ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
  obtain ⟨t₅, b₁₀, b₈⟩ := h1 ⟨10, by decide⟩ ⟨8, by decide⟩ (by decide)
  obtain ⟨y, y₁₀, y₉⟩ := h1 ⟨10, by decide⟩ ⟨9, by decide⟩ (by decide)
  have a₈ : t₄ ∈ S ⟨8, by decide⟩ := hone (by decide) x₇ a₇ ▸ x₈
  have b₉ : t₅ ∈ S ⟨9, by decide⟩ := hone (by decide) y₁₀ b₁₀ ▸ y₉
  -- the twins at the base and on the square
  obtain ⟨t₀, t₁, h₀₁, hS₆⟩ := Finset.card_eq_two.1
    (show ((S ⟨6, by decide⟩).erase t₄).card = 2 by
      rw [Finset.card_erase_of_mem a₆, hsize]; decide)
  have e₀ : t₀ ≠ t₄ ∧ t₀ ∈ S ⟨6, by decide⟩ :=
    Finset.mem_erase.1 (by rw [hS₆]; simp)
  have e₁ : t₁ ≠ t₄ ∧ t₁ ∈ S ⟨6, by decide⟩ :=
    Finset.mem_erase.1 (by rw [hS₆]; simp)
  obtain ⟨t₂, t₃, h₂₃, hS₁₁⟩ := Finset.card_eq_two.1
    (show (S ⟨11, by decide⟩).card = 2 by rw [hsize]; decide)
  have hsub : S ⟨11, by decide⟩ ⊆ S ⟨9, by decide⟩ := Finset.inter_eq_left.1
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hsize, hcard]; decide))
  have c₂ : t₂ ∈ S ⟨11, by decide⟩ := by rw [hS₁₁]; simp
  have c₃ : t₃ ∈ S ⟨11, by decide⟩ := by rw [hS₁₁]; simp
  have d₂ : t₂ ∈ S ⟨9, by decide⟩ := hsub c₂
  have d₃ : t₃ ∈ S ⟨9, by decide⟩ := hsub c₃
  let t : Fin 12 → Fin m := ![t₀, t₁, t₂, t₃, t₄, t₅, t₀, t₀, t₀, t₀, t₀, t₀]
  have hmem : ∀ (w : Fin 12) (v : DualOddVertex), dualPointed.adj w v ≠ 0 → t w ∈ S v := by
    rintro w v h
    fin_cases w <;> fin_cases v <;>
      first
      | exact absurd h (by decide)
      | exact e₀.2 | exact e₁.2 | exact a₆ | exact a₇ | exact a₈ | exact b₈ | exact b₉
      | exact b₁₀ | exact c₂ | exact c₃ | exact d₂ | exact d₃
  have hsep : ∀ w w' : Fin 12, ¬ 6 ≤ (w : ℕ) → ¬ 6 ≤ (w' : ℕ) → w ≠ w' →
      (w = 0 ∧ w' = 1 ∨ w = 1 ∧ w' = 0 ∨ w = 0 ∧ w' = 4 ∨ w = 4 ∧ w' = 0 ∨ w = 1 ∧ w' = 4 ∨
        w = 4 ∧ w' = 1 ∨ w = 2 ∧ w' = 3 ∨ w = 3 ∧ w' = 2) ∨
      ∃ v v' : DualOddVertex, dualPointed.adj w v ≠ 0 ∧ dualPointed.adj w' v' ≠ 0 ∧
        ∑ x, dualPointed.adj v x * dualPointed.adj v' x = 0 := by
    decide +kernel
  refine exists_equiv_of_rows e hrow (fun w v => dualPointed.adj w v) (by decide)
    (fun w => ¬ 6 ≤ (w : ℕ))
    (fun w v h => (dualPointed_bipartite v w (by rwa [dualPointed.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [dualPointed.adj_comm v, dualPointed.adj_comm v'])) t (fun w w' hw hw' h => ?_) hmem
  by_contra hww
  rcases hsep w w' hw hw' hww with h' | ⟨v, v', hv, hv', h0⟩
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₀₁ h, h₀₁ h.symm, e₀.1 h, e₀.1 h.symm, e₁.1 h, e₁.1 h.symm, h₂₃ h, h₂₃ h.symm]
  · exact hne (hmem w v hv) (hmem w' v' hv') h0 h

/-- A vertex of the dual principal graph in the class of the base that is joined to no odd
vertex but `6` is the base or its twin, its image under a symmetry. -/
theorem exists_symm_of_adj_eq_zero (w : Fin 12) (hw : ¬ 6 ≤ (w : ℕ))
    (hz : ∀ x : DualOddVertex, x ≠ ⟨6, by decide⟩ → dualPointed.adj w x = 0) :
    ∃ σ : Fin 12 ≃ Fin 12, σ dualPointed.base = w ∧
      ∀ a a', dualPointed.adj (σ a) (σ a') = dualPointed.adj a a' := by
  have hkey : ∀ w : Fin 12, ¬ 6 ≤ (w : ℕ) →
      (∀ x : DualOddVertex, x ≠ ⟨6, by decide⟩ → dualPointed.adj w x = 0) → w = 0 ∨ w = 1 := by
    decide +kernel
  refine ⟨Equiv.swap 0 w, Equiv.swap_apply_left 0 w, ?_⟩
  rcases hkey w hw hz with rfl | rfl <;> decide +kernel

end FarTopology.Subfactor.ThirdQuotient
