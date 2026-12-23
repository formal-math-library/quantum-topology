import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Lemmas.Tangle.EndWord

/-!
# Closed-up tangle diagram codes and the directions of the ends of a tangle code

## The arcs and the loops of a closed-up tangle diagram code

`TangleB.RawPD.closeCups` joins the bottom end points `2 j` and `2 j + 1` of a tangle diagram code
by running `TemperleyLiebB.joinStep` along the list of these pairs.  This file reads off the result
in the cases that occur when the code comes from a diagram in which every pair of end points is
either joined by an arc or joined to two ends at crossings.

### Main results

* `TemperleyLiebB.foldl_joinStep_of_notMem`: an arc neither of whose ends is a point of the list
  is not changed by a run of joins.
* `TemperleyLiebB.foldl_joinStep_of_mem`: two arcs ending at the two points of a pair of the list
  are merged into one arc.
* `TemperleyLiebB.foldl_joinStep_snd`: the number of loops counted by a run of joins, when every
  pair of the list is an arc or has its first point joined to a point off the list.
* `TangleB.RawPD.closeCups_edge_of_edge_inl`, `TangleB.RawPD.closeCups_edge_of_cup`,
  `TangleB.RawPD.closeCups_loops`: the arcs and the number of loops of the closed-up code.

## The directions of the end points of a code of a tangle

The end points of a code of a tangle are the end points of the arcs of the tangle on the bottom
and on the top face, listed from left to right, and the direction bit of an end dart tells
whether the arc starts or ends there.  So the direction bits of the end darts are determined by
the end points of the tangle: two codes of two tangles of the same height with the same end
points, arc by arc and end by end, have the same direction bits at their end darts
(`TangleB.RawPD.Presents.out_inr_eq`).
-/

section ClosedUp

namespace TemperleyLiebB

variable {W : Type*} [DecidableEq W]

/-- The points of two pairs are four different points. -/
def PairsDisjoint (y y' : W × W) : Prop :=
  y.1 ≠ y'.1 ∧ y.1 ≠ y'.2 ∧ y.2 ≠ y'.1 ∧ y.2 ≠ y'.2

omit [DecidableEq W] in
/-- The points of a list of pairs: the two points of the first pair and the points of the other
pairs. -/
theorem mem_pairPoints_cons {y : W × W} {L : List (W × W)} {w : W} :
    w ∈ pairPoints (y :: L) ↔ w = y.1 ∨ w = y.2 ∨ w ∈ pairPoints L := by
  simp only [pairPoints, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, or_assoc]

/-- A run of joins does not change an arc neither of whose ends is a point of the list. -/
theorem foldl_joinStep_of_notMem (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) {a : W}, a ∉ pairPoints L → σ a ∉ pairPoints L →
      (L.foldl joinStep (σ, n)).1 a = σ a := by
  induction L with
  | nil => intro σ n a _ _; rfl
  | cons y L ih =>
    intro σ n a ha hb
    rw [mem_pairPoints_cons, not_or, not_or] at ha hb
    have e : splice σ y.1 y.2 a = σ a := splice_of_ne ha.1 ha.2.1 hb.1 hb.2.1
    rw [List.foldl_cons, ih (joinStep (σ, n) y).1 (joinStep (σ, n) y).2 ha.2.2
      (by rw [joinStep_fst, e]; exact hb.2.2), joinStep_fst, e]

/-- A run of joins merges the two arcs that end at the two points of a pair of the list, when
their other ends are not points of the list. -/
theorem foldl_joinStep_of_mem (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ), L.Pairwise PairsDisjoint → ∀ {y : W × W}, y ∈ L → ∀ {a b : W},
      a ∉ pairPoints L → b ∉ pairPoints L → σ a = y.1 → σ y.2 = b →
      (L.foldl joinStep (σ, n)).1 a = b := by
  induction L with
  | nil => intro σ n _ y hy; cases hy
  | cons z L ih =>
    intro σ n hL y hy a b ha hb h1 h2
    rw [mem_pairPoints_cons, not_or, not_or] at ha hb
    rw [List.pairwise_cons] at hL
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · have e : splice σ y.1 y.2 a = b := by
        simp [splice, ha.1, ha.2.1, h1, h2]
      rw [foldl_joinStep_of_notMem L _ _ ha.2.2 (by rw [joinStep_fst, e]; exact hb.2.2),
        joinStep_fst, e]
    · obtain ⟨d1, d2, d3, d4⟩ := hL.1 y hy
      refine ih _ _ hL.2 hy ha.2.2 hb.2.2 ?_ ?_
      · show splice σ z.1 z.2 a = y.1
        rw [splice_of_ne ha.1 ha.2.1 (h1 ▸ d1.symm) (h1 ▸ d3.symm), h1]
      · show splice σ z.1 z.2 y.2 = b
        rw [splice_of_ne d2.symm d4.symm (h2 ▸ hb.1) (h2 ▸ hb.2.1), h2]

/-- A run of joins counts one loop for every pair of the list that is an arc, when the first
point of every other pair is joined to a point off the list. -/
theorem foldl_joinStep_snd (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ), L.Pairwise PairsDisjoint →
      (∀ y ∈ L, σ y.1 = y.2 ∨ σ y.1 ∉ pairPoints L) →
      (L.foldl joinStep (σ, n)).2 = n + L.countP (fun y => σ y.1 = y.2) := by
  induction L with
  | nil => intro σ n _ _; rfl
  | cons z L ih =>
    intro σ n hL hs
    rw [List.pairwise_cons] at hL
    have key : ∀ y ∈ L, splice σ z.1 z.2 y.1 = σ y.1 := by
      intro y hy
      obtain ⟨d1, d2, d3, d4⟩ := hL.1 y hy
      refine splice_of_ne d1.symm d3.symm ?_ ?_
      · rcases hs y (List.mem_cons_of_mem _ hy) with h | h
        · rw [h]; exact d2.symm
        · exact fun e => h (mem_pairPoints_cons.2 (Or.inl e))
      · rcases hs y (List.mem_cons_of_mem _ hy) with h | h
        · rw [h]; exact d4.symm
        · exact fun e => h (mem_pairPoints_cons.2 (Or.inr (Or.inl e)))
    rw [List.foldl_cons, ih _ _ hL.2, joinStep_snd, List.countP_cons]
    · have hc : L.countP (fun y => (joinStep (σ, n) z).1 y.1 = y.2) =
          L.countP (fun y => σ y.1 = y.2) := by
        refine List.countP_congr fun y hy => ?_
        rw [joinStep_fst, key y hy]
      rw [hc]
      by_cases h : σ z.1 = z.2
      · simp [h]; omega
      · simp [h]
    · intro y hy
      rw [joinStep_fst, key y hy]
      rcases hs y (List.mem_cons_of_mem _ hy) with h | h
      · exact Or.inl h
      · exact Or.inr fun e => h (mem_pairPoints_cons.2 (Or.inr (Or.inr e)))

end TemperleyLiebB

namespace TangleB

namespace RawPD

variable {N : ℕ}

/-- The pairs of consecutive bottom end points consist of different points. -/
theorem pairwise_cupPairs (n N : ℕ) :
    (cupPairs n N).Pairwise TemperleyLiebB.PairsDisjoint := by
  unfold cupPairs
  rw [List.pairwise_map]
  exact (List.nodup_finRange N).imp fun h => cupPair_ne_of_ne n h

/-- An end at a crossing is not a point of the pairs of bottom end points. -/
theorem inl_notMem_pairPoints_cupPairs (n N : ℕ) (x : Fin n × ZMod 4) :
    (Sum.inl x : (Fin n × ZMod 4) ⊕ (Fin (2 * N) ⊕ Fin 0)) ∉
      TemperleyLiebB.pairPoints (cupPairs n N) := by
  rw [pairPoints_cupPairs]
  rintro ⟨p, hp⟩
  cases hp

/-- An arc of a tangle diagram code between two ends at crossings is an arc of the closed-up
code. -/
theorem closeCups_edge_of_edge_inl (D : RawPD (2 * N) 0) {x y : D.Crossing × ZMod 4}
    (h : D.edge (Sum.inl x) = Sum.inl y) :
    (D.closeCups.edge (Sum.inl x) : D.closeCups.Dart) = Sum.inl y := by
  have e : (cupRun D).1 (Sum.inl x) = Sum.inl y := by
    unfold cupRun
    rw [TemperleyLiebB.foldl_joinStep_of_notMem _ _ _
      (inl_notMem_pairPoints_cupPairs _ _ x) (h ▸ inl_notMem_pairPoints_cupPairs _ _ y), h]
  rw [(inl_closeCups_edge D x).2, e]
  rfl

/-- Two arcs of a tangle diagram code that join two ends at crossings to the bottom end points
`2 j` and `2 j + 1` give one arc of the closed-up code. -/
theorem closeCups_edge_of_cup (D : RawPD (2 * N) 0) {x y : D.Crossing × ZMod 4} (j : Fin N)
    (h1 : D.edge (Sum.inl x) = (cupPair D.numCrossings j).1)
    (h2 : D.edge (cupPair D.numCrossings j).2 = Sum.inl y) :
    (D.closeCups.edge (Sum.inl x) : D.closeCups.Dart) = Sum.inl y ∧
      (D.closeCups.edge (Sum.inl y) : D.closeCups.Dart) = Sum.inl x := by
  have e : (cupRun D).1 (Sum.inl x) = Sum.inl y := by
    unfold cupRun
    exact TemperleyLiebB.foldl_joinStep_of_mem _ _ _ (pairwise_cupPairs _ _)
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
      (inl_notMem_pairPoints_cupPairs _ _ x) (inl_notMem_pairPoints_cupPairs _ _ y) h1 h2
  have e' : (D.closeCups.edge (Sum.inl x) : D.closeCups.Dart) = Sum.inl y := by
    rw [(inl_closeCups_edge D x).2, e]
    rfl
  refine ⟨e', ?_⟩
  have := D.closeCups.edge_edge (Sum.inl x)
  rwa [e'] at this

/-- The number of closed components without crossings of the closed-up code, when every pair of
bottom end points `2 j`, `2 j + 1` is either joined by an arc or joined to two ends at crossings:
every pair joined by an arc closes up to one more such component. -/
theorem closeCups_loops (D : RawPD (2 * N) 0)
    (hs : ∀ j : Fin N, D.edge (cupPair D.numCrossings j).1 = (cupPair D.numCrossings j).2 ∨
      ((∃ x : D.Crossing × ZMod 4, D.edge (cupPair D.numCrossings j).1 = Sum.inl x) ∧
        ∃ y : D.Crossing × ZMod 4, D.edge (cupPair D.numCrossings j).2 = Sum.inl y)) :
    D.closeCups.loops = D.loops + (Finset.univ.filter fun j : Fin N =>
      D.edge (cupPair D.numCrossings j).1 = (cupPair D.numCrossings j).2).card := by
  have e : D.closeCups.loops = (cupRun D).2 := rfl
  rw [e]
  unfold cupRun
  rw [TemperleyLiebB.foldl_joinStep_snd _ _ _ (pairwise_cupPairs _ _)]
  · congr 1
    unfold cupPairs
    rw [List.countP_map]
    simp [Fin.univ_def, Finset.filter, Finset.card, List.countP_eq_length_filter]
    rfl
  · intro y hy
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    rcases hs j with h | ⟨⟨x, hx⟩, -⟩
    · exact Or.inl h
    · exact Or.inr (hx ▸ inl_notMem_pairPoints_cupPairs _ _ x)

end RawPD

end TangleB

end ClosedUp

section EndDirections

open Set

namespace TangleB

variable {a b k l : ℕ}

/-- Two listings from left to right of the end points of two tangles on one face have the same
direction bits, when the two tangles have the same end points: if `pt i` is an end point
`T.endPoint e` at the height `h`, with `out i = !e.2`, the `x`-coordinate of `pt` increases
strictly and every end point of `T` at the height `h` is listed, and likewise for `pt'`, `out'`
and `T'`, then `out = out'`. -/
theorem out_eq_of_endPoint_eq {n : ℕ} {T T' : TangleB k l} (he : ∀ e, T.endPoint e = T'.endPoint e)
    {h : ℝ} {pt pt' : Fin n → ℝ × ℝ × ℝ} {out out' : Fin n → Bool}
    (h1 : ∀ i, ∃ e : Fin k × Bool, pt i = T.endPoint e ∧ out i = !e.2 ∧ (T.endPoint e).2.2 = h)
    (h2 : StrictMono fun i => (pt i).1)
    (h3 : ∀ e, (T.endPoint e).2.2 = h → ∃ i, pt i = T.endPoint e)
    (h1' : ∀ i, ∃ e : Fin k × Bool, pt' i = T'.endPoint e ∧ out' i = !e.2 ∧
      (T'.endPoint e).2.2 = h)
    (h2' : StrictMono fun i => (pt' i).1)
    (h3' : ∀ e, (T'.endPoint e).2.2 = h → ∃ i, pt' i = T'.endPoint e) (i : Fin n) :
    out i = out' i := by
  have hr : range (fun i => (pt i).1) = range fun i => (pt' i).1 := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨e, hj, -, hz⟩ := h1 j
      obtain ⟨j', hj'⟩ := h3' e (he e ▸ hz)
      exact ⟨j', by simp only [hj', hj, he e]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨e, hj, -, hz⟩ := h1' j
      obtain ⟨j', hj'⟩ := h3 e ((he e).symm ▸ hz)
      exact ⟨j', by simp only [hj', hj, he e]⟩
  have hx : (pt i).1 = (pt' i).1 := congrFun ((h2.range_inj h2').1 hr) i
  obtain ⟨e, hi, ho, hz⟩ := h1 i
  obtain ⟨e', hi', ho', hz'⟩ := h1' i
  have hee : e = e' := by
    apply T.endPoint_injective
    obtain ⟨-, -, hy, -⟩ := T.endPoint_mem_endLines e
    obtain ⟨-, -, hy', -⟩ := T.endPoint_mem_endLines e'
    rw [hi, hi', ← he e'] at hx
    rw [← he e'] at hz'
    exact Prod.ext hx (Prod.ext (hy.trans hy'.symm) (hz.trans hz'.symm))
  rw [ho, ho', hee]

namespace RawPD

/-- **The directions of the end points.**  Two codes of two tangles of the same height with the
same end points, arc by arc and end by end, have the same direction bits at their end darts. -/
theorem Presents.out_inr_eq {P P' : RawPD a b} {o : P.Orientation} {o' : P'.Orientation}
    {T T' : TangleB k l} (hP : P.Presents o T) (hP' : P'.Presents o' T')
    (hh : T.height = T'.height) (he : ∀ e, T.endPoint e = T'.endPoint e) (p : Fin a ⊕ Fin b) :
    o.out (Sum.inr p) = o'.out (Sum.inr p) := by
  obtain ⟨-, comp, par, -, -, -, -, -, -, b1, b2, b3, t1, t2, t3, -, -⟩ := hP
  obtain ⟨-, comp', par', -, -, -, -, -, -, b1', b2', b3', t1', t2', t3', -, -⟩ := hP'
  rcases p with i | i
  · refine out_eq_of_endPoint_eq he (h := 0)
      (pt := fun i => T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))))
      (pt' := fun i => T'.curve (comp' (Sum.inr (Sum.inl i))) (par' (Sum.inr (Sum.inl i))))
      (out := fun i => o.out (Sum.inr (Sum.inl i))) (out' := fun i => o'.out (Sum.inr (Sum.inl i)))
      (fun j => ?_) b2 b3 (fun j => ?_) b2' b3' i
    · obtain ⟨e, hc, hp, ho, hz⟩ := b1 j
      exact ⟨e, by simp only [hc, hp]; rfl, ho, hz⟩
    · obtain ⟨e, hc, hp, ho, hz⟩ := b1' j
      exact ⟨e, by simp only [hc, hp]; rfl, ho, hz⟩
  · refine out_eq_of_endPoint_eq he (h := T.height)
      (pt := fun i => T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))))
      (pt' := fun i => T'.curve (comp' (Sum.inr (Sum.inr i))) (par' (Sum.inr (Sum.inr i))))
      (out := fun i => o.out (Sum.inr (Sum.inr i))) (out' := fun i => o'.out (Sum.inr (Sum.inr i)))
      (fun j => ?_) t2 t3 (fun j => ?_) t2' (fun e hz => t3' e (hz.trans hh)) i
    · obtain ⟨e, hc, hp, ho, hz⟩ := t1 j
      exact ⟨e, by simp only [hc, hp]; rfl, ho, hz⟩
    · obtain ⟨e, hc, hp, ho, hz⟩ := t1' j
      exact ⟨e, by simp only [hc, hp]; rfl, ho, hz.trans hh.symm⟩

end RawPD

end TangleB

end EndDirections
