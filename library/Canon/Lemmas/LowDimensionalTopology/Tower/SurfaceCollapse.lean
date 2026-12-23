/-
Triangulated surfaces with boundary collapse to graphs in boundedly many rounds.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
# Collapsing a surface with boundary

A finite set of triangles with every edge in at most two of them, each joined through shared edges
to a triangle with an edge in no other, has a free edge and a round for every triangle: the
other triangle on the free edge comes in an earlier round.

## Main results

* `LowDimensionalTopology.Tower.exists_collapse_of_reachable`: each component has a free edge.
* `LowDimensionalTopology.Tower.exists_collapse_of_connected`: the connected case.
-/

open Finset

namespace LowDimensionalTopology.Tower

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Triangles of the set next to each other through an edge. -/
def dualGraph (K : Finset (Finset α)) : SimpleGraph (Finset α) :=
  SimpleGraph.fromRel fun s u => s ∈ K ∧ u ∈ K ∧ ∃ e, e.card = 2 ∧ e ⊆ s ∧ e ⊆ u

omit [DecidableEq α] in
theorem dualGraph_adj {K : Finset (Finset α)} {s u : Finset α} :
    (dualGraph K).Adj s u ↔ s ≠ u ∧ s ∈ K ∧ u ∈ K ∧ ∃ e, e.card = 2 ∧ e ⊆ s ∧ e ⊆ u := by
  simp only [dualGraph, SimpleGraph.fromRel_adj]
  grind

/-- A path of the dual graph from a triangle of the set is shorter than the set. -/
theorem length_lt_card {K : Finset (Finset α)} {s b : Finset α} (hs : s ∈ K)
    {w : (dualGraph K).Walk s b} (hw : w.IsPath) : w.length < K.card := by
  have hsub : ∀ u ∈ w.support, u ∈ K := by
    intro u hu
    clear hw
    induction w with
    | nil => rwa [List.mem_singleton.1 hu]
    | cons h p ih =>
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs
      · exact ih (dualGraph_adj.1 h).2.2.1 hu
  have h := card_le_card (show w.support.toFinset ⊆ K from fun u hu =>
    hsub u (List.mem_toFinset.1 hu))
  rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support] at h
  omega

/-- **A surface with boundary in each component collapses.** -/
theorem exists_collapse_of_reachable {K : Finset (Finset α)}
    (htwo : ∀ e : Finset α, e.card = 2 → ({σ ∈ K | e ⊆ σ} : Finset _).card ≤ 2)
    (hfree : ∀ s ∈ K, ∃ b ∈ K, (dualGraph K).Reachable s b ∧
      ∃ e : Finset α, e.card = 2 ∧ e ⊆ b ∧ ({σ ∈ K | e ⊆ σ} : Finset _).card = 1) :
    ∃ (rank : Finset α → ℕ) (free : Finset α → Finset α), (∀ s ∈ K, rank s < K.card) ∧
      ∀ s ∈ K, free s ⊆ s ∧ (free s).card = 2 ∧
        ∀ u ∈ K, u ≠ s → free s ⊆ u → rank u < rank s := by
  classical
  set P : Finset α → ℕ → Prop := fun s i => ∃ b, b ∈ K ∧
    (∃ e : Finset α, e.card = 2 ∧ e ⊆ b ∧ ({σ ∈ K | e ⊆ σ} : Finset _).card = 1) ∧
      ∃ w : (dualGraph K).Walk s b, w.length = i
  have hP : ∀ s ∈ K, ∃ i, i < K.card ∧ P s i := fun s hs => by
    obtain ⟨b, hb, hr, hbe⟩ := hfree s hs
    obtain ⟨w, hw⟩ := hr.exists_isPath
    exact ⟨w.length, length_lt_card hs hw, b, hb, hbe, w, rfl⟩
  set rank : Finset α → ℕ := fun s => if h : ∃ i, P s i then Nat.find h else 0 with hrank
  have hmin : ∀ {s i}, P s i → rank s ≤ i := fun {s i} h => by
    rw [hrank]; simp only [dif_pos (show ∃ i, P s i from ⟨i, h⟩)]
    exact Nat.find_min' _ h
  have key : ∀ s ∈ K, ∃ e : Finset α, e ⊆ s ∧ e.card = 2 ∧
      ∀ u ∈ K, u ≠ s → e ⊆ u → rank u < rank s := by
    intro s hs
    have hex : ∃ i, P s i := (hP s hs).imp fun _ => And.right
    obtain ⟨b, hb, hbe, w, hlen⟩ := Nat.find_spec hex
    have heq : rank s = w.length := by rw [hrank]; simp only [dif_pos hex]; exact hlen.symm
    cases w with
    | nil =>
      obtain ⟨e, he, heb, hone⟩ := hbe
      obtain ⟨a, ha⟩ := card_eq_one.1 hone
      refine ⟨e, heb, he, fun u hu hne heu => absurd ?_ hne⟩
      have h : ∀ {v}, v ∈ K → e ⊆ v → v = a := fun {v} hv hev =>
        mem_singleton.1 (ha ▸ mem_filter.2 ⟨hv, hev⟩)
      rw [h hu heu, h hs heb]
    | @cons _ v _ h p =>
      obtain ⟨hne, -, hv, e, he, hes, hev⟩ := dualGraph_adj.1 h
      refine ⟨e, hes, he, fun u hu hus heu => ?_⟩
      rw [heq, SimpleGraph.Walk.length_cons]
      suffices u = v by subst this; exact Nat.lt_succ_of_le (hmin ⟨b, hb, hbe, p, rfl⟩)
      by_contra huv
      refine absurd (htwo e he) (Nat.not_le.2 ?_)
      calc 2 < ({s, v, u} : Finset _).card := by
            rw [card_eq_three.2 ⟨s, v, u, hne, hus.symm, fun h => huv h.symm, rfl⟩]; decide
        _ ≤ _ := card_le_card fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp [*]
  choose! free h₁ h₂ h₃ using key
  refine ⟨rank, free, fun s hs => ?_, fun s hs => ⟨h₁ s hs, h₂ s hs, h₃ s hs⟩⟩
  obtain ⟨i, hi, hPi⟩ := hP s hs
  exact (hmin hPi).trans_lt hi

/-- **A connected surface with boundary collapses.** -/
theorem exists_collapse_of_connected {K : Finset (Finset α)}
    (htwo : ∀ e : Finset α, e.card = 2 → ({σ ∈ K | e ⊆ σ} : Finset _).card ≤ 2)
    (hconn : ∀ s ∈ K, ∀ u ∈ K, (dualGraph K).Reachable s u)
    (hfree : ∃ e : Finset α, e.card = 2 ∧ ({σ ∈ K | e ⊆ σ} : Finset _).card = 1) :
    ∃ (rank : Finset α → ℕ) (free : Finset α → Finset α), (∀ s ∈ K, rank s < K.card) ∧
      ∀ s ∈ K, free s ⊆ s ∧ (free s).card = 2 ∧
        ∀ u ∈ K, u ≠ s → free s ⊆ u → rank u < rank s := by
  obtain ⟨e, he, hone⟩ := hfree
  obtain ⟨b, hb⟩ := card_pos.1 (hone ▸ Nat.one_pos)
  rw [mem_filter] at hb
  exact exists_collapse_of_reachable htwo fun s hs =>
    ⟨b, hb.1, hconn s hs b hb.1, e, he, hb.2, hone⟩

end LowDimensionalTopology.Tower
