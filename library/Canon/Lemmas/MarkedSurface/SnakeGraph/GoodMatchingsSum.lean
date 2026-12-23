/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.BandSum
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum
import Canon.MarkedSurface.BandGraph.GoodMatching

/-!
# The sum over the good matchings of a band graph

The good matchings of the band graph of a closed path are the height vectors that are allowed
round the band, and their weights add up, times the weight of the cut edge, to the trace of the
turns once round the band.

## Main results

* `MarkedSurface.CrossingPath.sum_goodMatchings_eq_bandSum`: the two sums agree.
-/

open Cluster.Snake Cluster.Farey
open scoped Classical

noncomputable section

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- Whether the first triangle of a closed path is left by the side before the last entry. -/
def closingTurn (hd : 0 < d) : Bool :=
  decide (c.exit ⟨0, hd⟩ ≠ c.entry ⟨d - 1, by omega⟩ + 1)

/-- The first side left by, from the last side entered by. -/
theorem exit_zero_eq (hc : c.IsClosed) (hd : 0 < d) :
    c.exit ⟨0, hd⟩ = c.entry ⟨d - 1, by omega⟩ + (bif c.closingTurn hd then 2 else 1) := by
  have h := hc.2.2 ⟨d - 1, by omega⟩ ⟨0, hd⟩ (show d - 1 + 1 = d by omega) rfl
  unfold closingTurn
  generalize c.exit ⟨0, hd⟩ = a at h ⊢
  generalize c.entry ⟨d - 1, by omega⟩ = b at h ⊢
  revert a b
  decide

/-- A matching of an allowed vector is good if the vector is allowed round the band. -/
theorem good_iff (hc : c.IsClosed) (hd : 0 < d) (h : ℕ → Bool) :
    (∃ e ∈ c.heightMatching h, c.IsCutEdge e) ↔
      h 0 = !c.closingTurn hd ∨ h (d - 1) = c.closingTurn hd := by
  have he := c.exit_zero_eq hc hd
  have k0 : (if c.entry ⟨d - 1, by omega⟩ = c.exit ⟨0, hd⟩ + 1 then (1 : Fin 4) else 0) =
      bif c.closingTurn hd then 1 else 0 := by
    cases t : c.closingTurn hd <;> simp only [t, cond_true, cond_false] at he <;>
      simp [he, add_assoc]
  have k1 : (if c.exit ⟨0, hd⟩ = c.entry ⟨d - 1, by omega⟩ + 1 then (3 : Fin 4) else 2) =
      bif c.closingTurn hd then 2 else 3 := by
    cases t : c.closingTurn hd <;> simp only [t, cond_true, cond_false] at he <;>
      simp [he]
  have hJ : ¬ Joins c.turn d h (d - 1) := fun hJ => by have := hJ.1; omega
  constructor
  · rintro ⟨e, he, j, j', hj, hj', hh⟩
    obtain rfl : j = ⟨0, hd⟩ := Fin.ext hj
    obtain ⟨j', hj''⟩ := j'
    obtain rfl : j' = d - 1 := by simp at hj'; omega
    rw [c.mem_iff_tileEdges, c.tileEdges_heightMatching] at he
    rw [k0, k1] at hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [h1, h2] at he
      cases t : c.closingTurn hd <;>
        simpa [t, ofHeight_first_zero, ofHeight_first_one, hd] using he
    · right
      rw [h1, h2] at he
      cases t : c.closingTurn hd <;>
        simpa [t, ofHeight_two, ofHeight_three, hJ, show d - 1 < d by omega] using he
  · intro hh
    have mk : ∀ j k, ofHeight c.turn d h j k →
        (j = 0 ∧ k = (bif c.closingTurn hd then (1 : Fin 4) else 0)) ∨
          (j = d - 1 ∧ k = (bif c.closingTurn hd then (2 : Fin 4) else 3)) →
        ∃ e ∈ c.heightMatching h, c.IsCutEdge e := fun j k e hjk => by
      rw [← c.tileEdges_heightMatching] at e
      obtain ⟨e, he, h1, h2⟩ := e
      refine ⟨e, he, ⟨0, hd⟩, ⟨d - 1, by omega⟩, rfl, show d - 1 + 1 = d by omega, ?_⟩
      rw [k0, k1]
      rcases hjk with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨Fin.ext (h1.trans a), h2.trans b⟩
      · exact Or.inr ⟨Fin.ext (h1.trans a), h2.trans b⟩
    rcases hh with hh | hh
    · refine mk 0 _ ?_ (Or.inl ⟨rfl, rfl⟩)
      cases t : c.closingTurn hd <;>
        simp [t, ofHeight_first_zero, ofHeight_first_one, hd] at hh ⊢ <;> exact hh
    · refine mk (d - 1) _ ?_ (Or.inr ⟨rfl, rfl⟩)
      cases t : c.closingTurn hd <;>
        simp [t, ofHeight_two, ofHeight_three, hJ, show d - 1 < d by omega] at hh ⊢ <;>
        exact hh

variable {A : Type*} [CommSemiring A] (w v : ι → A)

/-- The turns of the path lead to the last entry side. -/
theorem stripEnd_turnBits {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) :
    ∀ i j (hj : j < d), i + j + 1 = d →
      stripEnd nextSide glue (c.entryDart ⟨j, hj⟩) (c.turnBits.drop j) =
        c.entryDart ⟨d - 1, by omega⟩ := by
  intro i
  induction i with
  | zero =>
    intro j hj h
    rw [List.drop_eq_nil_of_le (as := c.turnBits) (by simp [turnBits]; omega)]
    simp [stripEnd, show j = d - 1 by omega]
  | succ i ih =>
    intro j hj h
    rw [c.turnBits_drop j (by omega), stripEnd, c.stripNext_entryDart hglue j (by omega)]
    exact ih (j + 1) (by omega) (by omega)

/-- **The sum over the good matchings is, times the cut edge, the sum of the band.** -/
theorem sum_goodMatchings_eq_bandSum (hc : c.IsClosed) (hd : 0 < d)
    {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∑ Q ∈ c.goodMatchings, (∏ j ∈ J Q, v (c.label j)) * c.matchingWeight w Q =
      Sum.elim w (fun _ => 1) (c.cutLabel hd) *
        bandSum (fun a => (a.1, a.2 + 1)) glue
          (fun a => Sum.elim w (fun _ => 1) (side a.1 a.2))
          (fun a => Sum.elim v (fun _ => 1) (side a.1 a.2))
          (glue (c.exitDart ⟨0, hd⟩)) (c.turnBits ++ [c.closingTurn hd]) := by
  change _ = _ * bandSum nextSide glue (sideWeight side w) (sideWeight side v) _ _
  set t := c.closingTurn hd with ht
  set e := c.entryDart ⟨d - 1, by omega⟩ with he
  set e₀ := glue (c.exitDart ⟨0, hd⟩) with he₀
  set X := sideWeight side w with hX
  set Y := sideWeight side v with hY
  clear_value t
  have hend : stripEnd nextSide glue e₀ c.turnBits = e := by
    rw [he₀, hglue]
    simpa using c.stripEnd_turnBits hglue (d - 1) 0 hd (by omega)
  have hside : c.exitDart ⟨0, hd⟩ = (e.1, e.2 + bif t then 2 else 1) := by
    refine Prod.ext ?_ (ht ▸ c.exit_zero_eq hc hd)
    have : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
    simp only [exitDart, he, entryDart, this]
    exact hc.2.1
  have hnext : stripNext nextSide glue e t = e₀ := by
    rw [he₀, hside, stripNext]
    cases t <;> simp [nextSide, add_assoc]
  have hcut : Sum.elim w (fun _ => (1 : A)) (c.cutLabel hd) = stripOuter nextSide X e t := by
    have h1 : c.face 0 = e.1 := congrArg Prod.fst hside
    have h2 : c.exit ⟨0, hd⟩ = e.2 + bif t then 2 else 1 := congrArg Prod.snd hside
    have h3 : c.entry ⟨d - 1, by omega⟩ = e.2 := rfl
    have : ∀ a : Fin 3, -(a + 1 + a) = a + 2 ∧ -(a + 2 + a) = a + 1 := by decide
    cases t <;> simp only [cond_true, cond_false] at h2 <;>
      rw [cutLabel, h1, h2, h3] <;> simp only [this] <;>
      simp [hX, sideWeight, stripOuter, add_assoc]
  -- the coefficient of a height at the last tile in a height at the first
  let K : Bool → Bool → A := fun g l =>
    if g = l ∨ l = t then
      (if g = l ∧ l = t then X e else stripOuter nextSide X e l) * (bif g then Y e₀ else 1)
    else 0
  have hband : bandSum nextSide glue X Y e₀ (c.turnBits ++ [t]) =
      ((stripPaths c.turnBits false).map fun h =>
        innerWeight nextSide glue X Y e₀ c.turnBits false h * K false (h.getLastD false)).sum +
      ((stripPaths c.turnBits true).map fun h =>
        innerWeight nextSide glue X Y e₀ c.turnBits true h * K true (h.getLastD true)).sum := by
    have h0 := stripState_eq_sum_paths nextSide glue X Y (K false) e₀ c.turnBits (1, 0)
    have h1 := stripState_eq_sum_paths nextSide glue X Y (K true) e₀ c.turnBits (0, 1)
    simp only [one_mul, zero_mul, add_zero, zero_add] at h0 h1
    rw [← h0, ← h1, bandSum, stripState_concat, stripState_concat, hend, stripStep, stripStep,
      hnext]
    cases t <;> simp [K, stripOuter] <;> ring
  rw [hband, hcut, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    goodMatchings_eq_filter, Finset.sum_filter, c.sum_perfectMatchings hd, heightLists,
    List.map_append, List.sum_append, List.map_map, List.map_map]
  have key : ∀ g, ∀ l ∈ stripPaths c.turnBits g,
      (if ∃ a ∈ c.heightMatching ((g :: l).getD · false), c.IsCutEdge a then
        (∏ j ∈ J (c.heightMatching ((g :: l).getD · false)), v (c.label j)) *
          c.matchingWeight w (c.heightMatching ((g :: l).getD · false)) else 0) =
      stripOuter nextSide X e t *
        (innerWeight nextSide glue X Y e₀ c.turnBits g l * K g (l.getLastD g)) := by
    intro g l hl
    obtain ⟨hlen, hA⟩ := (c.mem_heightLists hd (g :: l)).1 (by cases g <;> simp [heightLists, hl])
    have hl' : l.length = c.turnBits.length := by simp [turnBits] at hlen ⊢; omega
    have hlast : (g :: l).getD (d - 1) false = l.getLastD g := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      cases l with
      | nil => simp at hlen; simp [← hlen]
      | cons a l' => simp at hlen; simp [← hlen, List.getD_eq_getElem?_getD]
    by_cases hgood : ∃ a ∈ c.heightMatching ((g :: l).getD · false), c.IsCutEdge a
    · have hP : c.heightMatching ((g :: l).getD · false) ∈ c.goodMatchings :=
        c.mem_goodMatchings.2 ⟨by
          simpa [perfectMatchings] using c.isPerfectMatching_heightMatching hA, hgood⟩
      rw [if_pos hgood, c.coeff_mul_matchingWeight w v hd hglue hmin hl (hJ _ hP),
        stripWeight_eq _ _ _ _ _ _ _ _ hl', hend]
      rw [c.good_iff hc hd, hlast, List.getD_cons_zero] at hgood
      rw [← ht] at hgood
      have f : ∀ a : Fin 3, a + 1 + 1 = a + 2 ∧ a + 2 + 1 = a := by decide
      have g0 : glue (e.1, e.2 + bif t then 2 else 1) = e₀ := by rw [he₀, hside]
      simp only [K, stripStart, hside, ← hX, ← hY]
      generalize l.getLastD g = m at hgood ⊢
      cases g <;> cases m <;> cases t <;>
        simp only [cond_true, cond_false] at g0 hgood ⊢ <;>
        simp [g0, f, nextSide, stripOuter] at hgood ⊢ <;> ring
    · rw [if_neg hgood]
      rw [c.good_iff hc hd, hlast, List.getD_cons_zero] at hgood
      rw [← ht] at hgood
      simp only [K]
      generalize l.getLastD g = m at hgood ⊢
      cases g <;> cases m <;> cases t <;> simp at hgood ⊢
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun l hl => ?_))
    (congrArg List.sum (List.map_congr_left fun l hl => ?_)) <;>
    exact key _ l hl

end MarkedSurface.CrossingPath
