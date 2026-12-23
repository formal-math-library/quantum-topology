/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Graphs
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.GraphRigid
import Canon.PrincipalGraph.Pointed

/-!
# The 2D2 pair as pointed graphs

The two graphs of the 2D2 pair, pointed at the vertex of the unit, are each determined by their
numbers of paths of length two: the larger one at the class of the base, the smaller one at the
class not containing the base.

## Main definitions

* `FarTopology.Subfactor.TwoDTwo.bigPointed`, `smallPointed`: the pointed graphs.

## Main statements

* `FarTopology.Subfactor.TwoDTwo.bigPointed_rigid`, `smallPointed_rigid`.
-/

open Subfactor.AsaedaHaagerupGram
open SmallIndexSubfactors.ExtendedHaagerup (exists_equiv_of_rows)

namespace FarTopology.Subfactor.TwoDTwo

/-- The larger graph of the 2D2 pair, pointed at `0`. -/
def bigPointed : PointedGraph (Fin 10) :=
  PointedGraph.ofSimpleGraph
    (SimpleGraph.fromRel fun v w : Fin 10 => bigAdjTable v w = true) 0

/-- The smaller graph of the 2D2 pair, pointed at `0`. -/
def smallPointed : PointedGraph (Fin 8) :=
  PointedGraph.ofSimpleGraph
    (SimpleGraph.fromRel fun v w : Fin 8 => smallAdjTable v w = true) 0

/-- The vertices of the larger graph at even distance from the base. -/
abbrev BigEvenVertex : Type :=
  {v : Fin 10 // bigEven v = true}

/-- The vertices of the smaller graph at odd distance from the base. -/
abbrev SmallOddVertex : Type :=
  {v : Fin 8 // smallEven v = false}

/-- Edges of the larger graph join the two classes. -/
theorem bigPointed_bipartite : ∀ v w : Fin 10, bigPointed.adj v w ≠ 0 →
    (bigEven v = true ↔ ¬ bigEven w = true) := by
  decide

/-- Edges of the smaller graph join the two classes. -/
theorem smallPointed_bipartite : ∀ v w : Fin 8, smallPointed.adj v w ≠ 0 →
    (smallEven v = false ↔ ¬ smallEven w = false) := by
  decide

/-- **The larger graph is determined by its paths of length two at the class of the base.** -/
theorem bigPointed_rigid (m : ℕ) (e : Fin m → BigEvenVertex → ℕ) (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : BigEvenVertex, ∑ j, e j v * e j v' =
      ∑ w, bigPointed.adj v w * bigPointed.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 10 // ¬ bigEven w = true},
      ∀ j v, e j v = bigPointed.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, bigPointed.adj v w * bigPointed.adj v' w) hgram (by decide)
  have h1 : ∀ v v' : BigEvenVertex,
      ∑ w, bigPointed.adj v w * bigPointed.adj v' w = 1 → ∃ x, x ∈ S v ∧ x ∈ S v' :=
    fun v v' h => by
      obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
      exact ⟨x, hx, hx'⟩
  have hne : ∀ {x y : Fin m} {v v' : BigEvenVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, bigPointed.adj v w * bigPointed.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  have hone : ∀ {v : BigEvenVertex}, ∑ w, bigPointed.adj v w * bigPointed.adj v w = 1 →
      ∀ {x y : Fin m}, x ∈ S v → y ∈ S v → x = y := fun {v} h {x y} hx hy =>
    Finset.card_le_one.1 (by rw [← Finset.inter_self (S v), hcard, h]) x hx y hy
  obtain ⟨t₆, a₀, a₁⟩ := h1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  obtain ⟨t₇, b₁, b₂⟩ := h1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  obtain ⟨x, x₂, x₃⟩ := h1 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  obtain ⟨t₈, c₁, c₅⟩ := h1 ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  obtain ⟨y, y₄, y₅⟩ := h1 ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  obtain ⟨t₉, d₃, d₄⟩ := h1 ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have b₃ : t₇ ∈ S ⟨3, by decide⟩ := hone (by decide) x₂ b₂ ▸ x₃
  have c₄ : t₈ ∈ S ⟨4, by decide⟩ := hone (by decide) y₅ c₅ ▸ y₄
  let t : Fin 10 → Fin m := ![t₆, t₆, t₆, t₆, t₆, t₆, t₆, t₇, t₈, t₉]
  have hmem : ∀ (w : Fin 10) (v : BigEvenVertex), bigPointed.adj w v ≠ 0 → t w ∈ S v := by
    rintro w v h
    fin_cases w <;> fin_cases v <;>
      first
      | exact absurd h (by decide)
      | exact a₀ | exact a₁ | exact b₁ | exact b₂ | exact b₃ | exact c₁ | exact c₄ | exact c₅
      | exact d₃ | exact d₄
  have hsep : ∀ w w' : Fin 10, ¬ bigEven w = true → ¬ bigEven w' = true → w ≠ w' →
      ∃ v v' : BigEvenVertex, bigPointed.adj w v ≠ 0 ∧ bigPointed.adj w' v' ≠ 0 ∧
        ∑ x, bigPointed.adj v x * bigPointed.adj v' x = 0 := by
    decide +kernel
  refine exists_equiv_of_rows e hrow (fun w v => bigPointed.adj w v) (by decide)
    (fun w => ¬ bigEven w = true)
    (fun w v h => (bigPointed_bipartite v w (by rwa [bigPointed.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [bigPointed.adj_comm v, bigPointed.adj_comm v'])) t (fun w w' hw hw' h => ?_) hmem
  by_contra hww
  obtain ⟨v, v', hv, hv', h0⟩ := hsep w w' hw hw' hww
  exact hne (hmem w v hv) (hmem w' v' hv') h0 h

/-- **The smaller graph is determined by its paths of length two at the odd class.** -/
theorem smallPointed_rigid (m : ℕ) (e : Fin m → SmallOddVertex → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v' : SmallOddVertex, ∑ j, e j v * e j v' =
      ∑ w, smallPointed.adj v w * smallPointed.adj v' w) :
    ∃ σ : Fin m ≃ {w : Fin 8 // ¬ smallEven w = false},
      ∀ j v, e j v = smallPointed.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns e
    (fun v v' => ∑ w, smallPointed.adj v w * smallPointed.adj v' w) hgram (by decide)
  have h1 : ∀ v v' : SmallOddVertex,
      ∑ w, smallPointed.adj v w * smallPointed.adj v' w = 1 → ∃ x, x ∈ S v ∧ x ∈ S v' :=
    fun v v' h => by
      obtain ⟨x, hx, hx', -⟩ := exists_mem_of_card_inter_eq_one ((hcard v v').trans h)
      exact ⟨x, hx, hx'⟩
  have hne : ∀ {x y : Fin m} {v v' : SmallOddVertex}, x ∈ S v → y ∈ S v' →
      ∑ w, smallPointed.adj v w * smallPointed.adj v' w = 0 → x ≠ y :=
    fun hx hy h hxy => not_mem_of_card_inter_eq_zero ((hcard _ _).trans h) hx (hxy ▸ hy)
  have htwo : ∀ v : SmallOddVertex, (S v).card = 2 := fun v => by
    rw [← Finset.inter_self (S v), hcard]
    revert v
    decide
  obtain ⟨t₁, a₄, a₅⟩ := h1 ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  obtain ⟨t₂, b₅, b₇⟩ := h1 ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
  obtain ⟨t₀, ht₀, hS₄⟩ := exists_eq_pair (htwo ⟨4, by decide⟩) a₄
  obtain ⟨t₃, ht₃, hS₇⟩ := exists_eq_pair (htwo ⟨7, by decide⟩) b₇
  have e₄ : t₀ ∈ S ⟨4, by decide⟩ := by rw [hS₄]; simp
  have e₇ : t₃ ∈ S ⟨7, by decide⟩ := by rw [hS₇]; simp
  have h56 : S ⟨5, by decide⟩ = S ⟨6, by decide⟩ :=
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [htwo, hcard]; decide)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [htwo, hcard]; decide))
  have a₆ : t₁ ∈ S ⟨6, by decide⟩ := h56 ▸ a₅
  have b₆ : t₂ ∈ S ⟨6, by decide⟩ := h56 ▸ b₅
  let t : Fin 8 → Fin m := ![t₀, t₁, t₂, t₃, t₀, t₀, t₀, t₀]
  have hmem : ∀ (w : Fin 8) (v : SmallOddVertex), smallPointed.adj w v ≠ 0 → t w ∈ S v := by
    rintro w v h
    fin_cases w <;> fin_cases v <;>
      first
      | exact absurd h (by decide)
      | exact e₄ | exact a₄ | exact a₅ | exact a₆ | exact b₅ | exact b₆ | exact b₇ | exact e₇
  have hsep : ∀ w w' : Fin 8, ¬ smallEven w = false → ¬ smallEven w' = false → w ≠ w' →
      (w = 0 ∧ w' = 1 ∨ w = 1 ∧ w' = 0 ∨ w = 2 ∧ w' = 3 ∨ w = 3 ∧ w' = 2) ∨
      ∃ v v' : SmallOddVertex, smallPointed.adj w v ≠ 0 ∧ smallPointed.adj w' v' ≠ 0 ∧
        ∑ x, smallPointed.adj v x * smallPointed.adj v' x = 0 := by
    decide +kernel
  refine exists_equiv_of_rows e hrow (fun w v => smallPointed.adj w v) (by decide)
    (fun w => ¬ smallEven w = false)
    (fun w v h => (smallPointed_bipartite v w (by rwa [smallPointed.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [smallPointed.adj_comm v, smallPointed.adj_comm v'])) t (fun w w' hw hw' h => ?_) hmem
  by_contra hww
  rcases hsep w w' hw hw' hww with h' | ⟨v, v', hv, hv', h0⟩
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ht₀ h, ht₀ h.symm, ht₃ h.symm, ht₃ h]
  · exact hne (hmem w v hv) (hmem w' v' hv') h0 h

end FarTopology.Subfactor.TwoDTwo
