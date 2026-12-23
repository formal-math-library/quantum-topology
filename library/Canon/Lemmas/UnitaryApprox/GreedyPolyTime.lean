import Canon.Lemmas.UnitaryApprox.Greedy
import Canon.Lemmas.Complexity.PolyTime.List

/-!
# The greedy step is computed in polynomial time

The greedy step `UnitaryApprox.greedyStep` and the choice of the best word of a net
(`List.argmin`) are computed by a machine in polynomial time, when the numeric functions that
they compare are given by cost values computed in polynomial time.

The index list, the net and the numbers of rounds are constants of the greedy scheme, so every
list that the scheme runs through has a fixed length; only the words grow. The lemmas of the
first part (`Complexity.polyTime_iterate_const`, `Complexity.polyTime_constList_map`,
`Complexity.polyTime_constList_foldl`, `Complexity.polyTime_getD_const`) treat such loops of
fixed length. The greedy step is a fold over the moves (`greedyStep_eq_foldl`), which gives
`polyTime_greedyStep` and `polyTime_iterate_greedyStep`; the best word of a net is a fold as
well (`argmin_cons_getD_eq_foldl`, `polyTime_argmin_getD`).

The levels of the scheme are computed with these machines in
`Canon.Lemmas.UnitaryApprox.HalvingPolyTime`.
-/

namespace Complexity

open PCode

variable {σ τ : Type} [PCode σ] [PCode τ]

/-- A fixed number of rounds of a function computed in polynomial time. -/
theorem polyTime_iterate_const {f : σ → τ → τ} {init : σ → τ}
    (hf : PolyTime fun p : σ × τ => f p.1 p.2) (hinit : PolyTime init) (K : ℕ) :
    PolyTime fun s => (f s)^[K] (init s) := by
  induction K with
  | zero => exact hinit
  | succ K ih =>
    have h : PolyTime fun s => f s ((f s)^[K] (init s)) := hf.comp (polyTime_id.prodMk ih)
    exact h.congr fun s => (Function.iterate_succ_apply' _ _ _).symm

/-- The list of the values of finitely many functions computed in polynomial time, taken along a
fixed list of indices. -/
theorem polyTime_constList_map {ι : Type*} (L : List ι) {f : ι → σ → τ}
    (hf : ∀ i ∈ L, PolyTime (f i)) : PolyTime fun s => L.map fun i => f i s := by
  induction L with
  | nil => exact polyTime_const []
  | cons a L ih =>
    exact (hf a List.mem_cons_self).cons (ih fun i hi => hf i (List.mem_cons_of_mem a hi))

/-- A fold along a fixed list of indices, each step computed in polynomial time. -/
theorem polyTime_constList_foldl {ι : Type*} (L : List ι) {g : ι → σ → τ → τ}
    (hg : ∀ i ∈ L, PolyTime fun p : σ × τ => g i p.1 p.2) {init : σ → τ}
    (hinit : PolyTime init) : PolyTime fun s => L.foldl (fun b i => g i s b) (init s) := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a L ih =>
    exact ih (fun i hi => hg i (List.mem_cons_of_mem a hi))
      ((hg a List.mem_cons_self).comp (polyTime_id.prodMk hinit))

/-- The member of a list at a fixed place, with a default value. -/
theorem polyTime_getD_const (k : ℕ) (d : τ) : PolyTime fun l : List τ => l.getD k d := by
  induction k with
  | zero =>
    have h : PolyTime fun l : List τ => l.head?.getD d :=
      polyTime_getD.comp (polyTime_head?.prodMk (polyTime_const d))
    exact h.congr fun l => by cases l <;> rfl
  | succ k ih =>
    exact (ih.comp polyTime_tail).congr fun l => by cases l <;> rfl

/-- A list whose members have size at most `B` has size at most `B + 1` times its length. -/
theorem size_le_length_mul (l : List τ) {B : ℕ} (h : ∀ a ∈ l, size a ≤ B) :
    size l ≤ l.length * (B + 1) := by
  induction l with
  | nil => rw [size_nil]; exact Nat.zero_le _
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [size_cons, List.length_cons, Nat.succ_mul]
    omega

end Complexity

namespace UnitaryApprox

open Complexity Complexity.PCode

section Step

variable {α : Type*} {β : Type*} [LinearOrder β]

/-- The greedy step as a fold over the moves: the best word so far is replaced by an extension
exactly when the numeric function is smaller there. -/
theorem greedyStep_eq_foldl (nd : List α → β) (moves : List (List α)) (W : List α) :
    greedyStep nd moves W =
      moves.foldl (fun best g => if nd (W ++ g) < nd best then W ++ g else best) W := by
  have key : ∀ (moves : List (List α)) (best : List α),
      ((moves.map fun g => W ++ g).foldl (List.argAux fun b c => nd b < nd c)
        (some best)).getD W =
        moves.foldl (fun best g => if nd (W ++ g) < nd best then W ++ g else best) best := by
    intro moves
    induction moves with
    | nil => intro best; rfl
    | cons g moves ih =>
      intro best
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      by_cases h : nd (W ++ g) < nd best
      · have h1 : List.argAux (fun b c => nd b < nd c) (some best) (W ++ g) = some (W ++ g) :=
          if_pos h
        rw [h1, ih, if_pos h]
      · have h1 : List.argAux (fun b c => nd b < nd c) (some best) (W ++ g) = some best :=
          if_neg h
        rw [h1, ih, if_neg h]
  exact key moves W

/-- The first member of a nonempty list at which the numeric function is least, as a fold. -/
theorem argmin_cons_getD_eq_foldl (nd : List α → β) (w : List α) (net : List (List α))
    (d : List α) :
    ((w :: net).argmin nd).getD d =
      net.foldl (fun best g => if nd g < nd best then g else best) w := by
  have key : ∀ (net : List (List α)) (best : List α),
      (net.foldl (List.argAux fun b c => nd b < nd c) (some best)).getD d =
        net.foldl (fun best g => if nd g < nd best then g else best) best := by
    intro net
    induction net with
    | nil => intro best; rfl
    | cons g net ih =>
      intro best
      rw [List.foldl_cons, List.foldl_cons]
      by_cases h : nd g < nd best
      · have h1 : List.argAux (fun b c => nd b < nd c) (some best) g = some g := if_pos h
        rw [h1, ih, if_pos h]
      · have h1 : List.argAux (fun b c => nd b < nd c) (some best) g = some best := if_neg h
        rw [h1, ih, if_neg h]
  exact key net w

end Step

section PolyTime

variable {α σ C : Type} [PCode α] [PCode σ] [PCode C] {β : Type*} [LinearOrder β]

/-- One greedy step is computed in polynomial time: the moves are the values of finitely many
functions computed in polynomial time, and the numeric function `nd` is compared through cost
values `cost` computed in polynomial time, by a test `le` computed in polynomial time. -/
theorem polyTime_greedyStep {ι : Type*} (L : List ι) {cost : σ → List α → C}
    {le : C → C → Bool} {nd : σ → List α → β}
    (hcost : PolyTime fun p : σ × List α => cost p.1 p.2)
    (hle : PolyTime fun p : C × C => le p.1 p.2)
    (hnd : ∀ s w w', nd s w ≤ nd s w' ↔ le (cost s w) (cost s w') = true)
    {mv : ι → σ → List α} (hmv : ∀ i ∈ L, PolyTime (mv i)) {W : σ → List α}
    (hW : PolyTime W) : PolyTime fun s => greedyStep (nd s) (L.map fun i => mv i s) (W s) := by
  have hstep : ∀ i ∈ L, PolyTime fun p : σ × List α =>
      bif le (cost p.1 p.2) (cost p.1 (W p.1 ++ mv i p.1)) then p.2 else W p.1 ++ mv i p.1 := by
    intro i hi
    have hmi : PolyTime (mv i) := hmv i hi
    have hext : PolyTime fun p : σ × List α => W p.1 ++ mv i p.1 :=
      (hW.comp PolyTime.fst').append (hmi.comp PolyTime.fst')
    have hc1 : PolyTime fun p : σ × List α => cost p.1 p.2 := hcost
    have hc2 : PolyTime fun p : σ × List α => cost p.1 (W p.1 ++ mv i p.1) :=
      hcost.comp (PolyTime.fst'.prodMk hext)
    have hb : PolyTime fun p : σ × List α =>
        le (cost p.1 p.2) (cost p.1 (W p.1 ++ mv i p.1)) := hle.comp (hc1.prodMk hc2)
    exact PolyTime.bif hb PolyTime.snd' hext
  refine (polyTime_constList_foldl L (g := fun i s best =>
    bif le (cost s best) (cost s (W s ++ mv i s)) then best else W s ++ mv i s)
    hstep hW).congr fun s => ?_
  rw [greedyStep_eq_foldl, List.foldl_map]
  refine List.foldl_ext _ _ _ fun best i _ => ?_
  by_cases h : le (cost s best) (cost s (W s ++ mv i s)) = true
  · rw [h, cond_true, if_neg (not_lt.2 ((hnd s _ _).2 h))]
  · rw [Bool.not_eq_true] at h
    have h' : ¬ nd s best ≤ nd s (W s ++ mv i s) := fun hle' => by
      rw [(hnd s _ _).1 hle'] at h
      exact Bool.noConfusion h
    rw [h, cond_false, if_pos (not_le.1 h')]

/-- A fixed number of greedy steps is computed in polynomial time. -/
theorem polyTime_iterate_greedyStep {ι : Type*} (L : List ι) {cost : σ → List α → C}
    {le : C → C → Bool} {nd : σ → List α → β}
    (hcost : PolyTime fun p : σ × List α => cost p.1 p.2)
    (hle : PolyTime fun p : C × C => le p.1 p.2)
    (hnd : ∀ s w w', nd s w ≤ nd s w' ↔ le (cost s w) (cost s w') = true)
    {mv : ι → σ → List α} (hmv : ∀ i ∈ L, PolyTime (mv i)) (K : ℕ) {W₀ : σ → List α}
    (hW₀ : PolyTime W₀) :
    PolyTime fun s => (greedyStep (nd s) (L.map fun i => mv i s))^[K] (W₀ s) := by
  refine polyTime_iterate_const (f := fun s W => greedyStep (nd s) (L.map fun i => mv i s) W)
    ?_ hW₀ K
  exact polyTime_greedyStep (σ := σ × List α) L (cost := fun p w => cost p.1 w)
    (nd := fun p w => nd p.1 w) (mv := fun i p => mv i p.1) (W := fun p => p.2)
    (hcost.comp ((PolyTime.fst'.comp PolyTime.fst').prodMk PolyTime.snd')) hle
    (fun p w w' => hnd p.1 w w') (fun i hi => (hmv i hi).comp PolyTime.fst') PolyTime.snd'

/-- The first member of a fixed list of words at which the numeric function is least is computed
in polynomial time. -/
theorem polyTime_argmin_getD (net : List (List α)) (d : List α) {cost : σ → List α → C}
    {le : C → C → Bool} {nd : σ → List α → β}
    (hcost : PolyTime fun p : σ × List α => cost p.1 p.2)
    (hle : PolyTime fun p : C × C => le p.1 p.2)
    (hnd : ∀ s w w', nd s w ≤ nd s w' ↔ le (cost s w) (cost s w') = true) :
    PolyTime fun s => (net.argmin (nd s)).getD d := by
  cases net with
  | nil => exact polyTime_const d
  | cons w net =>
    have hstep : ∀ g ∈ net, PolyTime fun p : σ × List α =>
        bif le (cost p.1 p.2) (cost p.1 g) then p.2 else g := by
      intro g _
      have hc2 : PolyTime fun p : σ × List α => cost p.1 g :=
        hcost.comp (PolyTime.fst'.prodMk (polyTime_const g))
      exact PolyTime.bif (hle.comp (hcost.prodMk hc2)) PolyTime.snd' (polyTime_const g)
    refine (polyTime_constList_foldl net (g := fun g s best =>
      bif le (cost s best) (cost s g) then best else g) hstep (polyTime_const w)).congr
      fun s => ?_
    rw [argmin_cons_getD_eq_foldl]
    refine List.foldl_ext _ _ _ fun best g _ => ?_
    by_cases h : le (cost s best) (cost s g) = true
    · rw [h, cond_true, if_neg (not_lt.2 ((hnd s _ _).2 h))]
    · rw [Bool.not_eq_true] at h
      have h' : ¬ nd s best ≤ nd s g := fun hle' => by
        rw [(hnd s _ _).1 hle'] at h
        exact Bool.noConfusion h
      rw [h, cond_false, if_pos (not_le.1 h')]

end PolyTime

section Levels

variable {α : Type*} {I : Type*} [DecidableEq I]

/-- The member at the place of `c` of the list of the values of a function along a list that
contains `c`. -/
theorem getD_map_idxOf (idx : List I) (f : I → List α) {c : I} (hc : c ∈ idx) :
    (idx.map f).getD (idx.idxOf c) [] = f c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hc]
  rfl

end Levels

end UnitaryApprox
