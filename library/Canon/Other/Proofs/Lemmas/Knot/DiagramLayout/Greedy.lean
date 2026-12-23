import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Existence

/-!
# The greedy layout of a planar code

A state holds the line of open slots, the slots in the order of their columns, the births and the
closings with their rows, and the next row. A step joins the crossing at the far end of the first
open slot with a partner outside the line; failing that it closes two open neighbours with one
edge; failing that it starts with a new crossing. On a planar code this gives a valid layout. The
steps use only equality of slots, so that they commute with injective renamings.

## Main definitions

* `Canon.UnorientedDiagram.Layout.Greedy.step`: a step.
* `Canon.UnorientedDiagram.greedyLayout`: the layout.

## Main results

* `Canon.UnorientedDiagram.Layout.Greedy.step_map`: steps commute with injective renamings.
* `Canon.UnorientedDiagram.IsPlanar.isValid_greedyLayout`.
-/

namespace Canon.UnorientedDiagram

namespace Layout.Greedy

/-- The open line, the slots in the order of columns, the births, the closings and the next
row. -/
abbrev State (α : Type*) : Type _ := List α × List α × List (α × ℕ) × List (α × ℕ) × ℕ

section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A new crossing, with slots `q y`, is put at the left. -/
def birthStep (q : α → List α) (s : State α) (y : α) : State α :=
  (q y ++ s.1, q y ++ s.2.1, (y, s.2.2.2.2) :: s.2.2.1, s.2.2.2.1, s.2.2.2.2 + 1)

/-- The crossing of the partner of an open slot is put to the right of it and the edge closed. -/
def joinStep (p : α → α) (q : α → List α) (s : State α) (x : α) : State α :=
  (s.1.take (s.1.idxOf x) ++ (q (p x)).tail ++ s.1.drop (s.1.idxOf x + 1),
    s.2.1.take (s.2.1.idxOf x + 1) ++ q (p x) ++ s.2.1.drop (s.2.1.idxOf x + 1),
    (p x, s.2.2.2.2) :: s.2.2.1,
    (x, s.2.2.2.2 + 1) :: (p x, s.2.2.2.2 + 1) :: s.2.2.2.1,
    s.2.2.2.2 + 2)

/-- An open slot and the next one are closed. -/
def closeStep (p : α → α) (s : State α) (x : α) : State α :=
  (s.1.take (s.1.idxOf x) ++ s.1.drop (s.1.idxOf x + 2), s.2.1, s.2.2.1,
    (x, s.2.2.2.2) :: (p x, s.2.2.2.2) :: s.2.2.2.1, s.2.2.2.2 + 1)

/-- The slot after `x` in the line is its partner. -/
def isFollowed (p : α → α) (L : List α) (x : α) : Bool :=
  decide (L[L.idxOf x + 1]? = some (p x))

/-- The partner of `x` is not in the line. -/
def leavesLine (p : α → α) (L : List α) (x : α) : Bool :=
  !L.contains (p x)

/-- The slot is not placed in a column. -/
def isUnplaced (G : List α) (y : α) : Bool :=
  !G.contains y

/-- One step, for the partners `p`, the slots `q y` of the crossing of `y` clockwise from `y`, and
one slot of each crossing in `starts`. -/
def step (p : α → α) (q : α → List α) (starts : List α) (s : State α) : State α :=
  ((s.1.find? (leavesLine p s.1)).map (joinStep p q s)).getD <|
    ((s.1.find? (isFollowed p s.1)).map (closeStep p s)).getD <|
      ((starts.find? (isUnplaced s.2.1)).map (birthStep q s)).getD s

/-- A state with its slots renamed. -/
def mapState (f : α → β) (s : State α) : State β :=
  (s.1.map f, s.2.1.map f, s.2.2.1.map (Prod.map f id), s.2.2.2.1.map (Prod.map f id), s.2.2.2.2)

/-- Steps commute with injective renamings. -/
theorem step_map {f : α → β} (hf : Function.Injective f) {p : α → α} {p' : β → β}
    (hp : ∀ x, p' (f x) = f (p x)) {q : α → List α} {q' : β → List β}
    (hq : ∀ x, q' (f x) = (q x).map f) (starts : List α) (s : State α) :
    step p' q' (starts.map f) (mapState f s) = mapState f (step p q starts s) := by
  have hc : ∀ (l : List α) (x : α), (l.map f).contains (f x) = l.contains x := fun l x => by
    simp [hf.eq_iff]
  have hidx : ∀ (l : List α) (x : α), (l.map f).idxOf (f x) = l.idxOf x := fun l x => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.idxOf_cons, hf.eq_iff, ih, beq_eq_decide]
  have e₁ : ((s.1.map f).find? (leavesLine p' (s.1.map f))) =
      (s.1.find? (leavesLine p s.1)).map f := by
    rw [List.find?_map]
    refine congrArg _ (List.find?_congr fun x _ => ?_)
    simp only [Function.comp_apply, leavesLine, hp, hc]
  have e₂ : ((s.1.map f).find? (isFollowed p' (s.1.map f))) =
      (s.1.find? (isFollowed p s.1)).map f := by
    rw [List.find?_map]
    refine congrArg _ (List.find?_congr fun x _ => ?_)
    simp only [Function.comp_apply, isFollowed, hp, hidx, List.getElem?_map, decide_eq_decide]
    cases s.1[s.1.idxOf x + 1]? <;> simp [hf.eq_iff]
  have e₃ : ((starts.map f).find? (isUnplaced (s.2.1.map f))) =
      (starts.find? (isUnplaced s.2.1)).map f := by
    rw [List.find?_map]
    refine congrArg _ (List.find?_congr fun x _ => ?_)
    simp only [Function.comp_apply, isUnplaced, hc]
  simp only [step, mapState] at e₁ e₂ e₃ ⊢
  rw [e₁, e₂, e₃]
  rcases s.1.find? (leavesLine p s.1) with _ | x
  · rcases s.1.find? (isFollowed p s.1) with _ | x
    · rcases starts.find? (isUnplaced s.2.1) with _ | y <;>
        simp [birthStep, hq]
    · simp [closeStep, hp, hidx, List.map_take, List.map_drop]
  · simp [joinStep, hp, hq, hidx, List.map_take, List.map_drop, List.map_tail]

/-- Partners outside the line. -/
theorem leavesLine_iff {p : α → α} {L : List α} {x : α} : leavesLine p L x = true ↔ p x ∉ L := by
  simp [leavesLine]

/-- Slots not placed. -/
theorem isUnplaced_iff {G : List α} {y : α} : isUnplaced G y = true ↔ y ∉ G := by
  simp [isUnplaced]

/-- Followed slots, by the rest of the line. -/
theorem isFollowed_append {p : α → α} {A B : List α} {x : α} (h : x ∉ A) :
    isFollowed p (A ++ x :: B) x = true ↔ B.head? = some (p x) := by
  simp [isFollowed, List.idxOf_append_of_notMem h, List.getElem?_append_right,
    List.head?_eq_getElem?]

/-- A closing, by the parts of the line. -/
theorem closeStep_append (p : α → α) {A B : List α} {x y : α} (h : x ∉ A) (G : List α)
    (r : List (α × ℕ) × List (α × ℕ) × ℕ) :
    closeStep p (A ++ x :: y :: B, G, r) x =
      (A ++ B, G, r.1, (x, r.2.2) :: (p x, r.2.2) :: r.2.1, r.2.2 + 1) := by
  simp [closeStep, List.idxOf_append_of_notMem h, List.drop_append]

/-- A join, by the parts of the line. -/
theorem joinStep_append (p : α → α) (q : α → List α) {A B : List α} {x : α} (h : x ∉ A)
    (G : List α) (r : List (α × ℕ) × List (α × ℕ) × ℕ) :
    joinStep p q (A ++ x :: B, G, r) x =
      (A ++ (q (p x)).tail ++ B,
        G.take (G.idxOf x + 1) ++ q (p x) ++ G.drop (G.idxOf x + 1),
        (p x, r.2.2) :: r.1, (x, r.2.2 + 1) :: (p x, r.2.2 + 1) :: r.2.1, r.2.2 + 2) := by
  simp [joinStep, List.idxOf_append_of_notMem h, List.drop_append]

/-- A list in the order of a longer list without repetition splits with it at a member. -/
theorem sublist_split {A B G : List α} {x : α} (h : (A ++ x :: B).Sublist G) (hG : G.Nodup) :
    ∃ u v, G = u ++ x :: v ∧ A.Sublist u ∧ B.Sublist v ∧
      G.take (G.idxOf x + 1) = u ++ [x] ∧ G.drop (G.idxOf x + 1) = v := by
  obtain ⟨r₁, r₂, rfl, hA, hr⟩ := List.append_sublist_iff.1 h
  obtain ⟨u, v, rfl, hxu, hB⟩ := List.cons_sublist_iff.1 hr
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hxu
  have e : r₁ ++ (u₁ ++ x :: u₂ ++ v) = (r₁ ++ u₁) ++ x :: (u₂ ++ v) := by simp
  rw [e] at hG ⊢
  have hx : x ∉ r₁ ++ u₁ := fun hm =>
    (List.nodup_append.1 hG).2.2 x hm x List.mem_cons_self rfl
  refine ⟨r₁ ++ u₁, u₂ ++ v, rfl, hA.trans (List.sublist_append_left _ _),
    hB.trans (List.sublist_append_right _ _), ?_⟩
  rw [List.idxOf_append_of_notMem hx, List.idxOf_cons_self, Nat.add_zero]
  generalize r₁ ++ u₁ = u
  simp [List.take_append, List.drop_append]

end

variable (D : UnorientedDiagram)

/-- The first place at each crossing, by the births. -/
def firstOf (l : List ((Fin D.numCrossings × Fin 4) × ℕ)) (c : Fin D.numCrossings) : Fin 4 :=
  ((l.find? fun e => decide (e.1.1 = c)).map fun e => e.1.2).getD 0

/-- The row of birth of each crossing, by the births. -/
def birthOf (l : List ((Fin D.numCrossings × Fin 4) × ℕ)) (c : Fin D.numCrossings) : ℕ :=
  ((l.find? fun e => decide (e.1.1 = c)).map Prod.snd).getD 0

/-- The row at which each slot is closed, by the closings. -/
def capOf (l : List ((Fin D.numCrossings × Fin 4) × ℕ)) (x : Fin D.numCrossings × Fin 4) : ℕ :=
  ((l.find? fun e => decide (e.1 = x)).map Prod.snd).getD 0

/-- One slot of each crossing. -/
def startSlots : List (Fin D.numCrossings × Fin 4) :=
  (List.finRange D.numCrossings).map fun c => (c, 0)

/-- The state after `i` steps on the code. -/
def stateAt (i : ℕ) : State (Fin D.numCrossings × Fin 4) :=
  (step D.edge (fun y => D.clockwiseSlots y.1 y.2) (startSlots D))^[i] ([], [], [], [], 0)

variable {D}

/-- A birth updates the two tables of crossings. -/
private theorem update_births (y : Fin D.numCrossings × Fin 4) (t : ℕ)
    (l : List ((Fin D.numCrossings × Fin 4) × ℕ)) :
    firstOf D ((y, t) :: l) = Function.update (firstOf D l) y.1 y.2 ∧
      birthOf D ((y, t) :: l) = Function.update (birthOf D l) y.1 t := by
  refine ⟨funext fun c => ?_, funext fun c => ?_⟩ <;> by_cases h : y.1 = c
  · subst h; simp [firstOf]
  · simp [firstOf, h, Function.update_of_ne (Ne.symm h)]
  · subst h; simp [birthOf]
  · simp [birthOf, h, Function.update_of_ne (Ne.symm h)]

/-- A closing updates the table of slots at the two ends of the edge. -/
private theorem capOf_cons (x : Fin D.numCrossings × Fin 4) (t : ℕ)
    (l : List ((Fin D.numCrossings × Fin 4) × ℕ)) :
    capOf D ((x, t) :: (D.edge x, t) :: l) =
      fun z => if z = x ∨ z = D.edge x then t else capOf D l z := by
  funext z
  by_cases h₁ : x = z
  · simp [capOf, h₁]
  by_cases h₂ : D.edge x = z
  · simp [capOf, h₁, h₂]
  · simp [capOf, h₁, h₂, Ne.symm h₁, Ne.symm h₂]

/-- The facts kept along the steps, with `k` steps to go. -/
private def IsGood (s : State (Fin D.numCrossings × Fin 4)) (k : ℕ) : Prop :=
  ∃ S, IsPartial S s.1 s.2.1 (firstOf D s.2.2.1) (birthOf D s.2.2.1) (capOf D s.2.2.2.1)
      s.2.2.2.2 ∧
    D.PeelInvariant S s.1 ∧ 5 * (D.numCrossings - S.card) + s.1.length ≤ k

/-- A step keeps these facts and uses up one. -/
private theorem IsGood.step (hD : D.IsPlanar) {s : State (Fin D.numCrossings × Fin 4)} {k : ℕ}
    (h : IsGood s (k + 1)) :
    IsGood (Greedy.step D.edge (fun y => D.clockwiseSlots y.1 y.2) (startSlots D) s) k := by
  obtain ⟨S, hG, hI, hk⟩ := h
  obtain ⟨L, G, bs, cs, t⟩ := s
  dsimp only at hG hI hk
  have hlt : ∀ c ∉ S, (insert c S).card = S.card + 1 ∧ S.card < D.numCrossings := by
    intro c hc
    refine ⟨Finset.card_insert_of_notMem hc, ?_⟩
    simpa using Finset.card_lt_card (S.ssubset_univ_iff.2 fun e => hc (e ▸ Finset.mem_univ c))
  rcases h₁ : L.find? (leavesLine D.edge L) with _ | x
  · have hall : ∀ x ∈ L, D.edge x ∈ L := fun x hx =>
      by_contra fun e => List.find?_eq_none.1 h₁ x hx (leavesLine_iff.2 e)
    rcases h₂ : L.find? (isFollowed D.edge L) with _ | x
    · obtain rfl : L = [] := by
        rcases L with _ | ⟨a, L⟩
        · rfl
        exfalso
        obtain ⟨I, R, e⟩ := List.append_of_mem
          ((List.mem_cons.1 (hall a List.mem_cons_self)).resolve_left (D.edge_ne a))
        obtain ⟨A, B, y, e', -⟩ := hI.exists_adjacent hD (P := []) (I := I) (R := R) (x := a)
          (by simp [e]) fun b hb => hall b (by
            rcases List.mem_cons.1 hb with rfl | hb <;> simp [e, *])
        have hy : y ∉ A := fun hm => by
          have hn := hI.nodup
          rw [e'] at hn
          exact (List.nodup_append.1 hn).2.2 y hm y List.mem_cons_self rfl
        refine List.find?_eq_none.1 h₂ y (by simp [e']) ?_
        rw [e', isFollowed_append hy]
        rfl
      rcases h₃ : (startSlots D).find? (isUnplaced G) with _ | y
      · refine ⟨S, ?_⟩
        simp only [Greedy.step, List.find?_nil, h₃, Option.map_none, Option.getD_none]
        refine ⟨hG, hI, ?_⟩
        have : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun c => (hG.mem_iff (c, 0)).1 <|
          by_contra fun e =>
            List.find?_eq_none.1 h₃ (c, 0) (by simp [startSlots]) (isUnplaced_iff.2 e)
        simp [this]
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h₃)
        have hc : c ∉ S := fun hc => by
          exact isUnplaced_iff.1 (List.find?_some h₃) ((hG.mem_iff (c, 0)).2 hc)
        refine ⟨insert c S, ?_⟩
        simp only [Greedy.step, List.find?_nil, h₃, Option.map_none, Option.getD_none,
          Option.map_some,
          Option.getD_some, birthStep, (update_births (c, 0) t bs).1,
          (update_births (c, 0) t bs).2, List.append_nil]
        refine ⟨?_, hI.born hc 0, ?_⟩
        · simpa using IsPartial.born (A := []) (B := []) (G₁ := []) (G₂ := G) hG .slnil
            (List.nil_sublist _) 0 hc
        · have := hlt c hc
          simp [clockwiseSlots] at hk ⊢
          omega
    · have hx := List.mem_of_find?_eq_some h₂
      obtain ⟨A, B, rfl, hA⟩ := List.eq_append_cons_of_mem hx
      have hy := (isFollowed_append hA).1 (List.find?_some h₂)
      obtain ⟨B', rfl⟩ := List.head?_eq_some_iff.1 hy
      refine ⟨S, ?_⟩
      simp only [Greedy.step, h₁, h₂, Option.map_none, Option.getD_none, Option.map_some,
        Option.getD_some, closeStep_append _ hA, capOf_cons]
      refine ⟨hG.close, hI.cap, ?_⟩
      simp at hk ⊢
      omega
  · have hx := List.mem_of_find?_eq_some h₁
    have hout : D.edge x ∉ L := leavesLine_iff.1 (List.find?_some h₁)
    obtain ⟨A, B, rfl, hA⟩ := List.eq_append_cons_of_mem hx
    have hc : (D.edge x).1 ∉ S := fun h => by
      have := (hI.closed _ h hout).2
      rw [D.edge_edge] at this
      simp at this
    obtain ⟨u, v, hGe, hs₁, hs₂, htake, hdrop⟩ := sublist_split hG.sublist hG.nodup
    refine ⟨insert (D.edge x).1 S, ?_⟩
    simp only [Greedy.step, h₁, Option.map_some, Option.getD_some, joinStep_append _ _ hA,
      htake, hdrop, capOf_cons, (update_births (D.edge x) t bs).1,
      (update_births (D.edge x) t bs).2]
    refine ⟨?_, ?_, ?_⟩
    · have h := IsPartial.born (A := A ++ [x]) (B := B) (G₁ := u ++ [x])
        (G₂ := v) (first := firstOf D bs) (birth := birthOf D bs)
        (cap := capOf D cs) (t := t) (by simpa [hGe] using hG)
        (hs₁.append (List.Sublist.refl _)) hs₂ (D.edge x).2 hc
      rw [List.append_assoc A [x], List.singleton_append, clockwiseSlots, List.cons_append] at h
      simpa [clockwiseSlots] using h.close
    · simpa [clockwiseSlots] using hI.join hc
    · have := hlt _ hc
      simp [clockwiseSlots] at hk ⊢
      omega

/-- After `5 * n` steps all is drawn. -/
private theorem isGood_stateAt (hD : D.IsPlanar) :
    IsGood (stateAt D (5 * D.numCrossings)) 0 := by
  have key : ∀ i k, i + k = 5 * D.numCrossings → IsGood (stateAt D i) k := by
    intro i
    induction i with
    | zero =>
      intro k hk
      exact ⟨∅, ⟨by simp [stateAt], by simp [stateAt], by simp [stateAt], by simp [stateAt],
        by simp, by simp [stateAt], by simp, by simp [stateAt], by simp⟩,
        ⟨by simp [stateAt], by simp [stateAt], by simp, fun w _ => ⟨0, by simp, by simp [stateAt],
          by simp, by simp⟩, fun _ _ _ _ => Cycle.Chain.nil _⟩, by simp [stateAt]; omega⟩
    | succ i ih =>
      intro k hk
      rw [stateAt, Function.iterate_succ_apply']
      exact (ih (k + 1) (by omega)).step hD
  exact key _ 0 rfl

end Layout.Greedy

open Layout.Greedy in
/-- The layout found by the greedy steps. -/
def greedyLayout (D : UnorientedDiagram) : D.Layout :=
  let s := stateAt D (5 * D.numCrossings)
  ⟨s.2.1.idxOf, firstOf D s.2.2.1, birthOf D s.2.2.1, capOf D s.2.2.2.1⟩

/-- **The greedy layout of a planar code is valid.** -/
theorem IsPlanar.isValid_greedyLayout {D : UnorientedDiagram} (hD : D.IsPlanar) :
    D.greedyLayout.IsValid := by
  obtain ⟨S, hG, -, hk⟩ := Layout.Greedy.isGood_stateAt hD
  have hL : (Layout.Greedy.stateAt D (5 * D.numCrossings)).1 = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have hS : S = Finset.univ := S.card_eq_iff_eq_univ.1 (by
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this ⊢
    omega)
  rw [hL, hS] at hG
  exact hG.isValid

end Canon.UnorientedDiagram
