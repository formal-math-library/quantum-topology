import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.SpokeGraph
import Mathlib.Data.ZMod.Basic

/-!
# The forked graph, dual to the spokes of the cyclic group of order four

The graph has eleven vertices: the path `0 — 1 — ⋯ — 6`, a vertex `7` joined to the centre `3`
with two leaves `8`, `9`, and a leaf `10` at the centre; it is pointed at `0`. Its vertices at odd
distance from the base are numbered by `ZMod 4` and one more, and their paths of length two
determine it.

## Main definitions

* `FarTopology.Subfactor.forkedGraph`: the pointed graph.
* `FarTopology.Subfactor.forkedOddEquiv`: the class of the odd distances.

## Main results

* `FarTopology.Subfactor.forkedGraph_rigid_odd`
-/

open Subfactor.AsaedaHaagerupGram
open SmallIndexSubfactors.ExtendedHaagerup (exists_equiv_of_rows)

namespace FarTopology.Subfactor

/-- **The forked graph**, pointed at `0`. -/
def forkedGraph : PointedGraph (Fin 11) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 11 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (3, 7), (7, 8), (7, 9), (3, 10)]) 0

/-- The class at odd distance from the base. -/
def forkedOdd (w : Fin 11) : Bool :=
  decide (w ∈ ({1, 3, 5, 8, 9} : Finset (Fin 11)))

/-- The numbering of the odd class: the group on the middles of the arms and the two leaves of
the fork, the remaining point on the centre. -/
def forkedOddEquiv : ZMod 4 ⊕ Unit ≃ {w : Fin 11 // forkedOdd w = true} where
  toFun := Sum.elim (fun k : ZMod 4 => (![⟨1, rfl⟩, ⟨8, rfl⟩, ⟨5, rfl⟩, ⟨9, rfl⟩] :
    Fin 4 → {w : Fin 11 // forkedOdd w = true}) k) fun _ => ⟨3, rfl⟩
  invFun w := (![.inr (), .inl 0, .inr (), .inr (), .inr (), .inl 2, .inr (), .inr (), .inl 1,
    .inl 3, .inr ()] : Fin 11 → ZMod 4 ⊕ Unit) w.1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Edges join the two classes. -/
theorem forkedGraph_bipartite : ∀ v w : Fin 11, forkedGraph.adj v w ≠ 0 →
    (forkedOdd v = true ↔ ¬ forkedOdd w = true) := by
  decide +kernel

/-- Only the base has no odd neighbour but `1`. -/
theorem forkedGraph_base_unique (w : Fin 11) (hw : ¬ forkedOdd w = true)
    (h : ∀ x : {x : Fin 11 // forkedOdd x = true}, x ≠ forkedOddEquiv (.inl 0) →
      forkedGraph.adj w x = 0) : w = forkedGraph.base := by
  have key : ∀ w : Fin 11, ¬ forkedOdd w = true → forkedGraph.adj w 3 = 0 →
      forkedGraph.adj w 5 = 0 → forkedGraph.adj w 8 = 0 → w = forkedGraph.base := by
    decide +kernel
  exact key w hw (h ⟨3, rfl⟩ (by decide +kernel)) (h ⟨5, rfl⟩ (by decide +kernel))
    (h ⟨8, rfl⟩ (by decide +kernel))

/-- **The odd class determines the forked graph.** -/
theorem forkedGraph_rigid_odd (m : ℕ) (e : Fin m → {w : Fin 11 // forkedOdd w = true} → ℕ)
    (hrow : ∀ j, ∃ v, e j v ≠ 0)
    (hgram : ∀ v v', ∑ j, e j v * e j v' =
      ∑ w, forkedGraph.adj v.1 w * forkedGraph.adj v'.1 w) :
    ∃ σ : Fin m ≃ {w : Fin 11 // ¬ forkedOdd w = true},
      ∀ j v, e j v = forkedGraph.adj (σ j) v := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_columns_of_one e
    (fun v v' => ∑ w, forkedGraph.adj v.1 w * forkedGraph.adj v'.1 w) hgram (by decide +kernel)
  have hc : ∀ v v', ∀ k, ∑ w, forkedGraph.adj v.1 w * forkedGraph.adj v'.1 w = k →
      (S v ∩ S v').card = k := fun v v' k h => (hcard v v').trans h
  obtain ⟨x, hx₈, hx₃, -⟩ := exists_mem_of_card_inter_eq_one
    (hc ⟨8, rfl⟩ ⟨3, rfl⟩ 1 (by decide +kernel))
  obtain ⟨b, hb₁, hb₃, -⟩ := exists_mem_of_card_inter_eq_one
    (hc ⟨1, rfl⟩ ⟨3, rfl⟩ 1 (by decide +kernel))
  obtain ⟨d, hd₅, hd₃, -⟩ := exists_mem_of_card_inter_eq_one
    (hc ⟨5, rfl⟩ ⟨3, rfl⟩ 1 (by decide +kernel))
  have hx₉ : x ∈ S ⟨9, rfl⟩ := by
    obtain ⟨z, hz, hz', -⟩ := exists_mem_of_card_inter_eq_one
      (hc ⟨8, rfl⟩ ⟨9, rfl⟩ 1 (by decide +kernel))
    have h8 : (S ⟨8, rfl⟩).card = 1 := by
      rw [← Finset.inter_self (S _)]; exact hc _ _ 1 (by decide +kernel)
    rwa [Finset.card_le_one.1 h8.le x hx₈ z hz]
  obtain ⟨a, hab, haS⟩ := exists_eq_pair (show (S ⟨1, rfl⟩).card = 2 by
    rw [← Finset.inter_self (S _)]; exact hc _ _ 2 (by decide +kernel)) hb₁
  obtain ⟨c, hcd, hcS⟩ := exists_eq_pair (show (S ⟨5, rfl⟩).card = 2 by
    rw [← Finset.inter_self (S _)]; exact hc _ _ 2 (by decide +kernel)) hd₅
  have ha₁ : a ∈ S ⟨1, rfl⟩ := by simp [haS]
  have hc₅ : c ∈ S ⟨5, rfl⟩ := by simp [hcS]
  have hdis : ∀ {v v' : {w : Fin 11 // forkedOdd w = true}} {p q : Fin m}, p ∈ S v → q ∈ S v' →
      ∑ w, forkedGraph.adj v.1 w * forkedGraph.adj v'.1 w = 0 → p ≠ q := fun hp hq h hpq =>
    not_mem_of_card_inter_eq_zero (hc _ _ 0 h) hp (hpq ▸ hq)
  obtain ⟨y, hy₃, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({b, d, x} : Finset (Fin m))) (t := S ⟨3, rfl⟩) (by
      have h : (S ⟨3, rfl⟩).card = 4 := by
        rw [← Finset.inter_self (S _)]; exact hc _ _ 4 (by decide +kernel)
      exact Finset.card_le_three.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨hyb, hyd, hyx⟩ := hy
  have hac : a ≠ c := hdis ha₁ hc₅ (by decide +kernel)
  have had : a ≠ d := hdis ha₁ hd₅ (by decide +kernel)
  have hax : a ≠ x := hdis ha₁ hx₈ (by decide +kernel)
  have hcb : c ≠ b := (hdis hb₁ hc₅ (by decide +kernel)).symm
  have hcx : c ≠ x := hdis hc₅ hx₈ (by decide +kernel)
  have hbd : b ≠ d := hdis hb₁ hd₅ (by decide +kernel)
  have hbx : b ≠ x := hdis hb₁ hx₈ (by decide +kernel)
  have hdx : d ≠ x := hdis hd₅ hx₈ (by decide +kernel)
  have hay : a ≠ y := fun h => by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hc ⟨1, rfl⟩ ⟨3, rfl⟩ 1 (by decide +kernel))
    have h1 := Finset.mem_inter.2 ⟨ha₁, h ▸ hy₃⟩
    have h2 := Finset.mem_inter.2 ⟨hb₁, hb₃⟩
    rw [hz, Finset.mem_singleton] at h1 h2
    exact hab (h1.trans h2.symm)
  have hcy : c ≠ y := fun h => by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hc ⟨5, rfl⟩ ⟨3, rfl⟩ 1 (by decide +kernel))
    have h1 := Finset.mem_inter.2 ⟨hc₅, h ▸ hy₃⟩
    have h2 := Finset.mem_inter.2 ⟨hd₅, hd₃⟩
    rw [hz, Finset.mem_singleton] at h1 h2
    exact hcd (h1.trans h2.symm)
  let row : Fin 11 → Fin m := ![a, a, b, a, d, a, c, x, a, a, y]
  refine exists_equiv_of_rows e hrow (fun w v => forkedGraph.adj w v.1) (by decide +kernel)
    (fun w => ¬ forkedOdd w = true)
    (fun w v h => (forkedGraph_bipartite v.1 w (by rwa [forkedGraph.adj_comm])).1 v.2)
    S hS (fun v v' => (hcard v v').trans (Finset.sum_congr rfl fun w _ => by
      rw [forkedGraph.adj_comm v.1, forkedGraph.adj_comm v'.1])) row (fun w w' hw hw' h => ?_) ?_
  · fin_cases w <;> fin_cases w' <;>
      first
      | rfl
      | exact absurd rfl hw
      | exact absurd rfl hw'
      | exact absurd h hab | exact absurd h.symm hab | exact absurd h hcd | exact absurd h.symm hcd
      | exact absurd h hac | exact absurd h.symm hac | exact absurd h had | exact absurd h.symm had
      | exact absurd h hax | exact absurd h.symm hax | exact absurd h hcb | exact absurd h.symm hcb
      | exact absurd h hcx | exact absurd h.symm hcx | exact absurd h hbd | exact absurd h.symm hbd
      | exact absurd h hbx | exact absurd h.symm hbx | exact absurd h hdx | exact absurd h.symm hdx
      | exact absurd h hay | exact absurd h.symm hay | exact absurd h hcy | exact absurd h.symm hcy
      | exact absurd h hyb | exact absurd h.symm hyb | exact absurd h hyd | exact absurd h.symm hyd
      | exact absurd h hyx | exact absurd h.symm hyx
  · rintro w ⟨v, hv⟩ h
    have key : ∀ w v : Fin 11, forkedOdd v = true → forkedGraph.adj w v ≠ 0 → (w, v) ∈
        ([(0, 1), (2, 1), (2, 3), (4, 3), (4, 5), (6, 5), (7, 3), (7, 8), (7, 9), (10, 3)] :
          List (Fin 11 × Fin 11)) := by decide +kernel
    have hwv := key w v hv h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hwv
    rcases hwv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ha₁, hb₁, hb₃, hd₃, hd₅, hc₅, hx₃, hx₈, hx₉, hy₃]

end FarTopology.Subfactor
