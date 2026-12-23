import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridLetters
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Turning

/-!
# The turning of the closed-up diagram of an ascending word

The crossings of an ascending word are contracted from the top along the strands of the word. The
region contracted so far has on its boundary the tops of the positions touched so far and, under
them, the lowest ends reached. Each next crossing is joined to it along one or two edges, and at
last the ends are joined round the axis. So the edges round the axis turn once against the letters
and the other edges not at all.

## Main result

* `Canon.MelvinMorton.exists_hasTurning_closureDiagram`
-/

noncomputable section

namespace Canon.MelvinMorton

open BraidWord BraidGroup QHolonomicity

variable {n : ℕ} {w : BraidWord n}

/-- The position `p` of a word is entered by the visit at the top slot of that position. -/
theorem visitOfSlot_slotOf (c : Fin w.length) (p : Fin n) :
    w.closureDiagram.visitOfSlot (slotOf w c false p) = visitAt w c p := by
  refine Prod.ext rfl ?_
  show ![false, true, false, true] (slotAt (w.get c).2 false
    (decide (p = right (w.get c).1))) = if p = right (w.get c).1 then (w.get c).2
      else !(w.get c).2
  generalize (w.get c).2 = b
  by_cases hr : p = right (w.get c).1
  · rw [decide_eq_true hr, if_pos hr]; cases b <;> rfl
  · rw [decide_eq_false hr, if_neg hr]; cases b <;> rfl

/-- A slot of a position is outgoing exactly when it is a bottom one. -/
theorem isOutgoing_slotOf (c : Fin w.length) (o : Bool) (p : Fin n) :
    w.closureDiagram.isOutgoing (slotOf w c o p) = o :=
  w.slotIsOut_mk c o _

/-- Round a crossing come clockwise the top right, bottom right, bottom left and top left slots. -/
def crossingRing (c : Fin w.length) : List (Fin w.length × Fin 4) :=
  [slotOf w c false (right (w.get c).1), slotOf w c true (right (w.get c).1),
    slotOf w c true (left (w.get c).1), slotOf w c false (left (w.get c).1)]

/-- The ring is the list of slots of the crossing in the closed-up diagram. -/
theorem crossingRing_eq (c : Fin w.length) :
    crossingRing c = w.closureDiagram.crossingSlots c := by
  refine Eq.symm ?_
  unfold crossingRing
  have hl : ∀ o, slotOf w c o (left (w.get c).1) = (c, slotAt (w.get c).2 o false) := fun o => by
    simp [slotOf, left_ne_right]
  have hr : ∀ o, slotOf w c o (right (w.get c).1) = (c, slotAt (w.get c).2 o true) := fun o => by
    simp [slotOf]
  rw [hl, hl, hr, hr]
  show (if (w.get c).2 then _ else _) = _
  cases (w.get c).2 <;> rfl

variable (hw : ∀ p, IsTouched w p)

/-- The top slot at which the strand crossing the level `k` in a position enters. -/
def inAt (k : ℕ) (p : Fin n) : Fin w.length × Fin 4 := slotOf w (crossingFrom hw k p) false p

/-- The bottom slot from which the strand crossing the level `k` in a position comes. -/
def outAt (k : ℕ) (p : Fin n) : Fin w.length × Fin 4 := w.closureEdge (inAt hw k p)

/-- Below a crossing the choice at a position of it is the next crossing there. -/
theorem crossingFrom_succ_of_touches {c : Fin w.length} {p : Fin n} (ht : w.Touches c p) :
    crossingFrom hw ((c : ℕ) + 1) p = w.nextCrossing p c := by
  rcases nextCrossing_spec ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact crossingFrom_eq hw h₁ (w.touches_nextCrossing ht) fun j e₁ e₂ => h₂ j e₁ e₂
  · rw [crossingFrom_of_none hw fun j e => h₁ j e]
    exact crossingFrom_eq hw (Nat.zero_le _) (w.touches_nextCrossing ht) fun j _ e => h₂ j e

/-- Just below a crossing its bottom slots are the ends reached. -/
theorem outAt_succ {c : Fin w.length} {p : Fin n} (ht : w.Touches c p) :
    outAt hw ((c : ℕ) + 1) p = slotOf w c true p := by
  rw [outAt, inAt, crossingFrom_succ_of_touches hw ht]
  exact (congrArg (fun x => w.closureEdge x) (edge_slotOf_out ht).symm).trans
    (w.closureEdge_closureEdge _)

/-- A crossing does not move the ends at the other positions. -/
theorem outAt_succ_of_not_touches {c : Fin w.length} {p : Fin n} (ht : ¬ w.Touches c p) :
    outAt hw ((c : ℕ) + 1) p = outAt hw c p := by
  rw [outAt, inAt, crossingFrom_succ hw ht]
  rfl

/-- At the level of a crossing its top slots are the ends. -/
theorem inAt_of_touches {c : Fin w.length} {p : Fin n} (ht : w.Touches c p) :
    inAt hw c p = slotOf w c false p := by
  rw [inAt, crossingFrom_eq hw le_rfl ht fun j h₁ h₂ => absurd h₂ (not_lt.2 h₁)]

variable {R : Type*} [CommRing R] (A : Rˣ)

variable (w) in
/-- The exponent of the edge that ends at a visit, before the last turn at the top left. -/
def closeExp (u : Fin w.length × Bool) : ℤ :=
  open Classical in
  if visitPos w u = left (w.get u.1).1 ∨ IsFirst w u.1 (visitPos w u) then 1 else 0

variable (w) in
/-- The vertices `ls` are closed under the edges and turn by `closeExp`. -/
def Turns (ls : List (List (Fin w.length × Fin 4))) : Prop :=
  (∀ z ∈ ls.flatten, w.closureEdge z ∈ ls.flatten) ∧
    ∃ e, HasTurning w.closureDiagram A ls e ∧
      ∀ v : Fin w.length × Bool, (v.1, w.closureDiagram.outSlot v.1 v.2) ∈ ls.flatten →
        e v = closeExp w (w.closureDiagram.nextVisit v)

variable {A}

/-- The empty vertex turns. -/
theorem turns_nil : Turns w A [[]] := by
  refine ⟨by simp, fun _ => 0, fun j blk p _ => ?_, by simp⟩
  have h : bundlePoints w.closureDiagram j [[]] = ∅ := by
    ext a
    simp [mem_bundlePoints]
  refine (congrArg (fun s => Loops.IsLoopWeight A bundleEdge s blk p _) h).mpr
    (Loops.isLoopWeight_empty A (Finset.prod_eq_one fun q hq => ?_))
  exact (List.not_mem_nil (Finset.mem_filter.1 hq).2).elim

/-- An edge may be closed up within a vertex when it turns as `closeExp` says. -/
theorem Turns.insert {A' B' : List (Fin w.length × Fin 4)}
    {ls : List (List (Fin w.length × Fin 4))} {x : Fin w.length × Fin 4}
    (hnd : ((A' ++ x :: w.closureEdge x :: B') :: ls).flatten.Nodup)
    (h : Turns w A ((A' ++ B') :: ls))
    (hin : w.closureDiagram.isOutgoing x = false →
      closeExp w (w.closureDiagram.visitOfSlot x) = 1)
    (hout : w.closureDiagram.isOutgoing x = true →
      closeExp w (w.closureDiagram.visitOfSlot (w.closureEdge x)) = 0) :
    Turns w A ((A' ++ x :: w.closureEdge x :: B') :: ls) := by
  obtain ⟨hcl, e, he, hval⟩ := h
  set y := w.closureEdge x with hy
  have hmem : ∀ z, z ∈ ((A' ++ x :: y :: B') :: ls).flatten ↔
      z = x ∨ z = y ∨ z ∈ ((A' ++ B') :: ls).flatten := fun z => by
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    tauto
  refine ⟨fun z hz => ?_, _, HasTurning.close (D := w.closureDiagram) A hnd hcl he, fun v hv => ?_⟩
  · rcases (hmem z).1 hz with rfl | rfl | hz
    · exact (hmem _).2 (.inr (.inl rfl))
    · exact (hmem _).2 (.inl (w.closureEdge_closureEdge x))
    · exact (hmem _).2 (.inr (.inr (hcl z hz)))
  · have ho : w.closureDiagram.isOutgoing (v.1, w.closureDiagram.outSlot v.1 v.2) = true :=
      w.closureDiagram.isOutgoing_outSlot _ _
    have hn : w.closureDiagram.nextVisit v = w.closureDiagram.visitOfSlot
        (w.closureEdge (v.1, w.closureDiagram.outSlot v.1 v.2)) := rfl
    rw [hn]
    split_ifs with h₁ h₂
    · refine ((congrArg (fun z => closeExp w (w.closureDiagram.visitOfSlot (w.closureEdge z)))
        h₁).trans (hout ?_)).symm
      exact (congrArg (fun z => w.closureDiagram.isOutgoing z) h₁).symm.trans ho
    · refine ((congrArg (fun z => closeExp w (w.closureDiagram.visitOfSlot (w.closureEdge z)))
        h₂).trans ((congrArg (fun z => closeExp w (w.closureDiagram.visitOfSlot z))
        (w.closureEdge_closureEdge x)).trans (hin ?_))).symm
      have h := (congrArg (fun z => w.closureDiagram.isOutgoing z) h₂).symm.trans ho
      have h' : (!w.closureDiagram.isOutgoing x) = true :=
        (w.slotIsOut_closureEdge x).symm.trans h
      simpa using h'
    · rw [← hn]
      exact hval v (((hmem _).1 hv).resolve_left h₁ |>.resolve_left h₂)

/-- A vertex that stands, after some others, within a bigger one may be split off. -/
theorem Turns.split {A' B' C' : List (Fin w.length × Fin 4)}
    {ls : List (List (Fin w.length × Fin 4))} (hA : A' ≠ []) {y : Fin w.length × Fin 4}
    (hnd : ((A' ++ y :: (C' ++ B')) :: ls).flatten.Nodup)
    (h : Turns w A ((A' ++ y :: (C' ++ B')) :: ls)) :
    Turns w A ((A' ++ B') :: (y :: C') :: ls) := by
  obtain ⟨A'', x, rfl⟩ : ∃ A'' x, A' = A'' ++ [x] :=
    ⟨_, _, (List.dropLast_append_getLast hA).symm⟩
  obtain ⟨hcl, e, he, hval⟩ := h
  simp only [List.append_assoc, List.singleton_append] at hnd hcl he hval ⊢
  have hmem : ∀ z, z ∈ ((A'' ++ x :: B') :: (y :: C') :: ls).flatten ↔
      z ∈ ((A'' ++ x :: y :: (C' ++ B')) :: ls).flatten := fun z => by
    simp only [List.flatten_cons, List.mem_append, List.mem_cons]
    tauto
  exact ⟨fun z hz => (hmem _).2 (hcl z ((hmem z).1 hz)), e,
    HasTurning.split (D := w.closureDiagram) A hnd he, fun v hv => hval v ((hmem _).1 hv)⟩

/-- Splitting a vertex permutes the slots. -/
theorem perm_split {X : Type*} (A' B' C' : List X) (y : X) (ls : List (List X)) :
    ((A' ++ B') :: (y :: C') :: ls).flatten.Perm ((A' ++ y :: (C' ++ B')) :: ls).flatten := by
  simp only [List.flatten_cons, List.append_assoc, List.cons_append]
  refine List.Perm.append_left A' (List.perm_middle.trans (List.Perm.cons y ?_))
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- The edge that ends at a top left slot has exponent one. -/
theorem closeExp_left (c : Fin w.length) :
    closeExp w (w.closureDiagram.visitOfSlot (slotOf w c false (left (w.get c).1))) = 1 := by
  rw [visitOfSlot_slotOf, closeExp]
  exact if_pos (.inl (visitPos_visitAt w (.inl rfl)))

variable (A)

/-- The region contracted from the crossings above the level `k` in the first `J` positions: their
tops, then backwards their ends at the level. -/
def region (k J : ℕ) : List (Fin w.length × Fin 4) :=
  ((List.finRange n).take J).map (inAt hw 0) ++
    (((List.finRange n).take J).map (outAt hw k)).reverse

/-- When all crossings are contracted, the ends are joined round the axis from the inside. -/
theorem turns_region_length (hnd : (region hw w.length n).Nodup) :
    Turns w A [region hw w.length n] := by
  have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  have hout : outAt hw w.length = fun p => w.closureEdge (inAt hw 0 p) := funext fun p => by
    rw [outAt, inAt, crossingFrom_of_none hw fun j hj => absurd j.isLt (not_lt.2 hj)]
    rfl
  rw [region, htake, hout] at hnd ⊢
  generalize List.finRange n = P at hnd ⊢
  induction P using List.reverseRecOn with
  | nil => exact turns_nil
  | append_singleton P p ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append] at hnd ⊢
    have hsub : (P.map (inAt hw 0) ++ (P.map fun p => w.closureEdge (inAt hw 0 p)).reverse).Sublist
        (P.map (inAt hw 0) ++ inAt hw 0 p :: w.closureEdge (inAt hw 0 p) ::
          (P.map fun p => w.closureEdge (inAt hw 0 p)).reverse) :=
      List.Sublist.append_left ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) _
    refine Turns.insert (x := inAt hw 0 p) ?_ (ih (hnd.sublist hsub)) (fun _ => ?_) fun ho => ?_
    · rw [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact hnd
    · rw [inAt, visitOfSlot_slotOf, closeExp]
      have ht := crossingFrom_touches hw 0 p
      refine if_pos (.inr ?_)
      rw [visitPos_visitAt w ht]
      have h := (isFirst_iff hw (edgeAt hw 0 p)).2 (by rw [visitPos_edgeAt])
      rwa [visitPos_edgeAt] at h
    · rw [inAt, isOutgoing_slotOf] at ho
      cases ho

/-- Two neighbouring positions below a bound split the list of positions before it. -/
theorem take_eq_pair {J : ℕ} {i : Fin (n - 1)} (hi : (i : ℕ) + 1 < J) :
    ∃ P₁ P₂, (List.finRange n).take J = P₁ ++ left i :: right i :: P₂ := by
  have hlt := i.isLt
  set L := (List.finRange n).take J with hL
  have hlen : (i : ℕ) + 1 < L.length := by simp [hL]; omega
  refine ⟨L.take i, L.drop (i + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop i L]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlen]
  congr 2
  · simp [hL, left]
  · simp [hL, right]

/-- The last position before a bound and the next one end the two lists of positions. -/
theorem take_eq_last {J : ℕ} {i : Fin (n - 1)} (hi : (i : ℕ) + 1 = J) :
    ∃ P₁, (List.finRange n).take J = P₁ ++ [left i] ∧
      (List.finRange n).take (J + 1) = P₁ ++ [left i, right i] := by
  have hlt := i.isLt
  refine ⟨(List.finRange n).take i, ?_, ?_⟩
  · subst hi
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    simp [left]
  · subst hi
    rw [List.take_succ_eq_append_getElem (by simp; omega),
      List.take_succ_eq_append_getElem (by simp; omega)]
    simp [left, right]

variable {A}

/-- Joining one crossing within the positions touched so far. -/
theorem turns_region_of_inner {c : Fin w.length} {J : ℕ} {ls : List (List (Fin w.length × Fin 4))}
    (hi : ((w.get c).1 : ℕ) + 1 < J) (hr : ∃ j : Fin w.length, j < c ∧
      w.Touches j (right (w.get c).1))
    (hnd : (region hw c J :: crossingRing c :: ls).flatten.Nodup)
    (h : (region hw ((c : ℕ) + 1) J :: ls).flatten.Nodup →
      Turns w A (region hw ((c : ℕ) + 1) J :: ls)) :
    Turns w A (region hw c J :: crossingRing c :: ls) := by
  obtain ⟨P₁, P₂, hP⟩ := take_eq_pair (n := n) hi
  set l := left (w.get c).1 with hldef
  set r := right (w.get c).1 with hrdef
  have hnP : (P₁ ++ l :: r :: P₂).Nodup :=
    hP ▸ (List.nodup_finRange n).sublist (List.take_sublist _ _)
  have hne : ∀ p, p ∈ P₁ ∨ p ∈ P₂ → ¬ w.Touches c p := by
    intro p hp ht
    simp only [List.nodup_append', List.nodup_cons, List.disjoint_cons_right, List.mem_cons,
      not_or] at hnP
    obtain ⟨-, ⟨⟨-, hl⟩, hr', -⟩, hl₁, hr₁, -⟩ := hnP
    rcases ht with rfl | rfl <;> rcases hp with hp | hp <;> contradiction
  have hmap : ∀ P : List (Fin n), (∀ p ∈ P, p ∈ P₁ ∨ p ∈ P₂) →
      P.map (outAt hw ((c : ℕ) + 1)) = P.map (outAt hw c) := fun P hP' =>
    List.map_congr_left fun p hp => outAt_succ_of_not_touches hw (hne p (hP' p hp))
  have hl : outAt hw c l = w.closureEdge (slotOf w c false l) := by
    rw [outAt, inAt_of_touches hw (.inl rfl)]
  have hr' : outAt hw c r = w.closureEdge (slotOf w c false r) := by
    rw [outAt, inAt_of_touches hw (.inr rfl)]
  set X := ((List.finRange n).take J).map (inAt hw 0)
  set Y₁ := (P₁.map (outAt hw c)).reverse
  set Y₂ := (P₂.map (outAt hw c)).reverse
  set a := w.closureEdge (slotOf w c false r) with ha
  set b := w.closureEdge (slotOf w c false l) with hb
  have e₀ : region hw c J = (X ++ Y₂ ++ [a]) ++ b :: Y₁ := by
    simp only [region, X, hP, List.map_append, List.map_cons, hl, hr', List.reverse_append,
      List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Y₁, Y₂]
  have e₁ : region hw ((c : ℕ) + 1) J =
      (X ++ Y₂ ++ [slotOf w c true r, slotOf w c true l]) ++ Y₁ := by
    simp only [region, X, hP, List.map_append, List.map_cons,
      outAt_succ hw (.inl rfl : w.Touches c l), outAt_succ hw (.inr rfl : w.Touches c r),
          hmap P₁ fun p hp => .inl hp,
      hmap P₂ fun p hp => .inr hp, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append, Y₁, Y₂]
  rw [crossingRing, ← hldef, ← hrdef, e₀] at hnd ⊢
  -- the vertex before it is split
  have hnd₂ : ((X ++ Y₂ ++ [a] ++ slotOf w c false r :: ([slotOf w c true r, slotOf w c true l,
      slotOf w c false l] ++ b :: Y₁)) :: ls).flatten.Nodup :=
    (perm_split _ _ _ _ ls).nodup_iff.1 hnd
  have hnd₁ : ((X ++ Y₂ ++ [slotOf w c true r, slotOf w c true l] ++ slotOf w c false l :: b :: Y₁)
      :: ls).flatten.Nodup := by
    refine hnd₂.sublist ?_
    simp only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact List.Sublist.append_left (List.Sublist.append_left
      ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) _) _
  have hnd₀ : ((X ++ Y₂ ++ [slotOf w c true r, slotOf w c true l] ++ Y₁) :: ls).flatten.Nodup := by
    refine hnd₁.sublist ?_
    simp only [List.flatten_cons]
    exact (List.Sublist.append_left
      ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) _).append_right _
  rw [e₁] at h
  have t₁ := Turns.insert (x := slotOf w c false l) hnd₁ (h hnd₀) (fun _ => closeExp_left c)
    fun ho => by rw [isOutgoing_slotOf] at ho; cases ho
  refine Turns.split (by simp) hnd₂ ?_
  have hea : w.closureEdge a = slotOf w c false r := w.closureEdge_closureEdge _
  have t₂ := Turns.insert (A := A) (x := a) (A' := X ++ Y₂)
    (B' := [slotOf w c true r, slotOf w c true l] ++ slotOf w c false l :: b :: Y₁) (ls := ls) ?_
    (by simp only [List.append_assoc, List.cons_append, List.nil_append] at t₁ ⊢; exact t₁)
    (fun ho => ?_) fun _ => ?_
  · simp only [hea, List.append_assoc, List.cons_append, List.nil_append] at t₂ ⊢
    exact t₂
  · simp only [hea, List.append_assoc, List.cons_append, List.nil_append] at hnd₂ ⊢
    exact hnd₂
  · have h' : w.slotIsOut a = true := by rw [ha, slotIsOut_closureEdge, slotIsOut_slotOf]; rfl
    cases h'.symm.trans ho
  · rw [hea, visitOfSlot_slotOf, closeExp, visitPos_visitAt w (.inr rfl)]
    refine if_neg ?_
    rintro (h' | h')
    · exact left_ne_right _ h'.symm
    · obtain ⟨j, hj, hjt⟩ := hr
      exact h'.2 j hj hjt

/-- Joining one crossing that reaches a new position. -/
theorem turns_region_of_new {c : Fin w.length} {J : ℕ} {ls : List (List (Fin w.length × Fin 4))}
    (hi : ((w.get c).1 : ℕ) + 1 = J) (hr : ∀ j : Fin w.length, j < c →
      ¬ w.Touches j (right (w.get c).1))
    (hnd : (region hw c J :: crossingRing c :: ls).flatten.Nodup)
    (h : (region hw ((c : ℕ) + 1) (J + 1) :: ls).flatten.Nodup →
      Turns w A (region hw ((c : ℕ) + 1) (J + 1) :: ls)) :
    Turns w A (region hw c J :: crossingRing c :: ls) := by
  obtain ⟨P₁, hP, hP'⟩ := take_eq_last (n := n) hi
  set l := left (w.get c).1 with hldef
  set r := right (w.get c).1 with hrdef
  have hnP : (P₁ ++ [l, r]).Nodup := hP' ▸ (List.nodup_finRange n).sublist (List.take_sublist _ _)
  have hmap : P₁.map (outAt hw ((c : ℕ) + 1)) = P₁.map (outAt hw c) := by
    refine List.map_congr_left fun p hp => outAt_succ_of_not_touches hw fun ht => ?_
    obtain ⟨-, -, hd⟩ := List.nodup_append'.1 hnP
    rcases ht with rfl | rfl <;> exact hd hp (by simp [l, r])
  have hl : outAt hw c l = w.closureEdge (slotOf w c false l) := by
    rw [outAt, inAt_of_touches hw (.inl rfl)]
  have hr' : inAt hw 0 r = slotOf w c false r := by
    rw [inAt, crossingFrom_eq hw (Nat.zero_le _) (.inr rfl) fun j _ hj => hr j hj]
  set X := ((List.finRange n).take J).map (inAt hw 0)
  set Y₁ := (P₁.map (outAt hw c)).reverse
  set b := w.closureEdge (slotOf w c false l) with hb
  have e₀ : region hw c J = X ++ b :: Y₁ := by
    simp only [region, X, hP, List.map_append, List.map_cons, List.map_nil, hl,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
      List.singleton_append, List.nil_append, Y₁]
  have e₁ : region hw ((c : ℕ) + 1) (J + 1) =
      X ++ [slotOf w c false r, slotOf w c true r, slotOf w c true l] ++ Y₁ := by
    simp only [region, X, hP, hP', List.map_append, List.map_cons, List.map_nil, hr',
      outAt_succ hw (.inl rfl : w.Touches c l), outAt_succ hw (.inr rfl : w.Touches c r), hmap,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.append_assoc,
      List.cons_append, List.nil_append, Y₁]
  rw [crossingRing, ← hldef, ← hrdef, e₀] at hnd ⊢
  have hnd₂ : ((X ++ slotOf w c false r :: ([slotOf w c true r, slotOf w c true l,
      slotOf w c false l] ++ b :: Y₁)) :: ls).flatten.Nodup :=
    (perm_split _ _ _ _ ls).nodup_iff.1 hnd
  have hnd₁ : ((X ++ [slotOf w c false r, slotOf w c true r, slotOf w c true l] ++
      slotOf w c false l :: b :: Y₁) :: ls).flatten.Nodup := by
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hnd₂ ⊢
    exact hnd₂
  have hnd₀ : ((X ++ [slotOf w c false r, slotOf w c true r, slotOf w c true l] ++ Y₁) ::
      ls).flatten.Nodup := by
    refine hnd₁.sublist ?_
    simp only [List.flatten_cons]
    exact (List.Sublist.append_left
      ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) _).append_right _
  rw [e₁] at h
  have t₁ := Turns.insert (x := slotOf w c false l) hnd₁ (h hnd₀) (fun _ => closeExp_left c)
    fun ho => by rw [isOutgoing_slotOf] at ho; cases ho
  refine Turns.split ?_ hnd₂
    (by simp only [List.append_assoc, List.cons_append, List.nil_append] at t₁ ⊢; exact t₁)
  have := (w.get c).1.isLt
  simp [X]; omega

variable (A) in
/-- The crossings from the level `k` on, with the region above it. -/
theorem turns_region (hasc : IsAscending w) :
    ∀ d k, d + k = w.length → 1 ≤ k → ∀ J, J ≤ n →
      (∀ p : Fin n, (p : ℕ) < J ↔ ∃ j : Fin w.length, (j : ℕ) < k ∧ w.Touches j p) →
      (region hw k J :: ((List.finRange w.length).drop k).map crossingRing).flatten.Nodup →
      Turns w A (region hw k J :: ((List.finRange w.length).drop k).map crossingRing) := by
  intro d
  induction d with
  | zero =>
    intro k hk _ J hJn hJ hnd
    obtain rfl : k = w.length := by omega
    obtain rfl : J = n := by
      refine le_antisymm hJn (not_lt.1 fun hlt => ?_)
      obtain ⟨j, hj⟩ := hw ⟨J, hlt⟩
      exact absurd ((hJ ⟨J, hlt⟩).2 ⟨j, j.isLt, hj⟩) (lt_irrefl J)
    have hdrop : (List.finRange w.length).drop w.length = [] :=
      List.drop_of_length_le (by simp)
    rw [hdrop] at hnd ⊢
    exact turns_region_length hw A (by simpa using hnd)
  | succ d ih =>
    intro k hk hk1 J hJn hJ hnd
    have hkm : k < w.length := by omega
    set c : Fin w.length := ⟨k, hkm⟩ with hc
    have hdrop : (List.finRange w.length).drop k = c :: (List.finRange w.length).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hkm)]
      simp [hc]
    rw [hdrop, List.map_cons] at hnd ⊢
    have hi : ((w.get c).1 : ℕ) < J := by
      have hsplit : (w : List _) = w.take k ++ w.get c :: w.drop (k + 1) := by
        conv_lhs => rw [← List.take_append_drop k w, List.drop_eq_getElem_cons hkm]
        rfl
      rcases hasc _ _ _ hsplit with h | ⟨y, hy, hy'⟩
      · have := (hJ (left (w.get ⟨0, by omega⟩).1)).2 ⟨⟨0, by omega⟩, hk1, .inl rfl⟩
        omega
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        rw [List.getElem_take] at hy'
        have hjk : j < k := by simp at hj; omega
        have hjw : j < w.length := by omega
        have := (hJ (right (w.get ⟨j, hjw⟩).1)).2 ⟨⟨j, hjw⟩, hjk, .inr rfl⟩
        simp only [right, List.get_eq_getElem, hc] at hy' this ⊢
        omega
    have hlt := (w.get c).1.isLt
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hin | hnew
    · obtain ⟨j, hj, hjt⟩ := (hJ (right (w.get c).1)).1 (by simpa [right] using hin)
      refine turns_region_of_inner hw (c := c) hin ⟨j, hj, hjt⟩ hnd fun h =>
        ih (k + 1) (by omega) (by omega) J hJn (fun p => ?_) h
      rw [hJ p]
      constructor
      · rintro ⟨j, hj, hjt⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hjt⟩
      · rintro ⟨j', hj', hjt'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · exact ⟨j', h, hjt'⟩
        · obtain rfl : j' = c := Fin.ext h
          refine (hJ p).1 ?_
          rcases hjt' with rfl | rfl <;> simp only [left, right] <;> omega
    · have hr : ∀ j : Fin w.length, j < c → ¬ w.Touches j (right (w.get c).1) := fun j hj hjt => by
        have := (hJ (right (w.get c).1)).2 ⟨j, hj, hjt⟩
        simp only [right] at this
        omega
      refine turns_region_of_new hw (c := c) hnew hr hnd fun h =>
        ih (k + 1) (by omega) (by omega) (J + 1) (by omega) (fun p => ?_) h
      constructor
      · intro hp
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
        · obtain ⟨j, hj, hjt⟩ := (hJ p).1 h
          exact ⟨j, Nat.lt_succ_of_lt hj, hjt⟩
        · exact ⟨c, Nat.lt_succ_self k, .inr (Fin.ext (by simp only [right]; omega))⟩
      · rintro ⟨j', hj', hjt'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · exact Nat.lt_succ_of_lt ((hJ p).2 ⟨j', h, hjt'⟩)
        · obtain rfl : j' = c := Fin.ext h
          rcases hjt' with rfl | rfl <;> simp only [left, right] <;> omega

/-- Below the right strand of each crossing every position is moved no later. -/
theorem exists_touches_of_le (hasc : IsAscending w) :
    ∀ (k : ℕ) (hk : k < w.length) (p : Fin n), (p : ℕ) ≤ (w.get ⟨k, hk⟩).1 + 1 →
      ∃ j : Fin w.length, (j : ℕ) ≤ k ∧ w.Touches j p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk p hp
    by_cases hp' : ((w.get ⟨k, hk⟩).1 : ℕ) ≤ p
    · refine ⟨⟨k, hk⟩, le_rfl, ?_⟩
      rcases eq_or_lt_of_le hp' with h | h
      · exact .inl (Fin.ext h.symm)
      · exact .inr (Fin.ext (by simp only [right]; omega))
    have hsplit : (w : List _) = w.take k ++ w.get ⟨k, hk⟩ :: w.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k w, List.drop_eq_getElem_cons hk]
      rfl
    rcases hasc _ _ _ hsplit with h | ⟨y, hy, hy'⟩
    · omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hjk : j < k := by simp at hj; omega
      rw [List.getElem_take] at hy'
      obtain ⟨j', hj', hjt⟩ := ih j hjk (by omega) p
        (by simp only [List.get_eq_getElem] at hp' hy' ⊢; omega)
      exact ⟨j', by omega, hjt⟩

/-- The top slot at the position of a visit is its entering slot. -/
theorem slotPos_inSlot (v : Fin w.length × Bool) :
    slotOf w v.1 false (visitPos w v) = (v.1, w.closureDiagram.inSlot v.1 v.2) := by
  obtain ⟨c, o⟩ := v
  refine Prod.ext rfl ?_
  show slotAt (w.get c).2 false (decide (visitPos w (c, o) = right (w.get c).1)) =
    if o then (if (w.get c).2 then 3 else 1) else 0
  unfold visitPos
  cases o <;> cases hb : (w.get c).2 <;> simp_all [slotAt, left_ne_right]

include hw in
/-- The closed-up diagram of an ascending word has the turning of the edges round the axis. -/
theorem exists_hasTurning_closureDiagram (hasc : IsAscending w) (hn : 0 < n) :
    ∃ e, HasTurning w.closureDiagram A
        ((List.finRange w.length).map w.closureDiagram.crossingSlots) e ∧
      portTurning w.closureDiagram e = axisTurning w := by
  suffices h : ∃ e, HasTurning w.closureDiagram A ((List.finRange w.length).map crossingRing) e ∧
      portTurning w.closureDiagram e = axisTurning w by
    rwa [show (crossingRing : Fin w.length → _) = w.closureDiagram.crossingSlots from
      funext crossingRing_eq] at h
  obtain ⟨d, hd⟩ : ∃ d, w.length = d + 1 :=
    ⟨w.length - 1, by obtain ⟨c, -⟩ := hw ⟨0, hn⟩; have := c.isLt; omega⟩
  set c₀ : Fin w.length := ⟨0, by omega⟩ with hc₀
  set l := left (w.get c₀).1
  set r := right (w.get c₀).1
  have hsplit : (w : List _) = [] ++ w.get c₀ :: w.drop 1 := by
    conv_lhs => rw [← List.take_append_drop 0 w,
      List.drop_eq_getElem_cons (by omega : 0 < w.length)]
    rfl
  have h0 : ((w.get c₀).1 : ℕ) = 0 := by
    rcases hasc _ _ _ hsplit with h | ⟨y, hy, -⟩
    · exact h
    · simp at hy
  have hlt := (w.get c₀).1.isLt
  have htake : (List.finRange n).take 2 = [l, r] := by
    obtain ⟨P₁, -, h⟩ := take_eq_last (n := n) (i := (w.get c₀).1) (J := 1) (by omega)
    have hlen := congrArg List.length h
    simp at hlen
    obtain rfl : P₁ = [] := List.length_eq_zero_iff.1 (by omega)
    simp only [List.nil_append] at h
    exact h
  have hreg : region hw 1 2 = [slotOf w c₀ false l] ++
      [slotOf w c₀ false r, slotOf w c₀ true r, slotOf w c₀ true l] := by
    have e : ∀ p, w.Touches c₀ p → inAt hw 0 p = slotOf w c₀ false p := fun p hp =>
      inAt_of_touches hw (c := c₀) hp
    have e' : ∀ p, w.Touches c₀ p → outAt hw 1 p = slotOf w c₀ true p := fun p hp =>
      outAt_succ hw (c := c₀) hp
    simp [region, htake, e l (.inl rfl), e r (.inr rfl), e' l (.inl rfl), e' r (.inr rfl)]
  set rest := ((List.finRange w.length).drop 1).map crossingRing
  have hall : (List.finRange w.length).map crossingRing =
      ([slotOf w c₀ false r, slotOf w c₀ true r, slotOf w c₀ true l] ++
        [slotOf w c₀ false l]) :: rest := by
    conv_lhs => rw [← List.drop_zero (l := List.finRange w.length),
      List.drop_eq_getElem_cons (by simp; omega : 0 < (List.finRange w.length).length)]
    rw [List.map_cons]
    refine congrArg₂ List.cons ?_ rfl
    simp [crossingRing, hc₀, l, r] -- [hc₀, l, r]
  have hslots : (crossingRing : Fin w.length → _) = w.closureDiagram.crossingSlots :=
    funext crossingRing_eq
  have hnd0 : ((List.finRange w.length).map crossingRing).flatten.Nodup := by
    have h := w.closureDiagram.nodup_stateSlots_codeState
    rw [LinkDiagram.stateSlots_codeState, Multiset.coe_nodup, List.flatMap_def] at h
    rw [hslots]
    exact h
  have hperm : (region hw 1 2 :: rest).flatten.Perm
      ((List.finRange w.length).map crossingRing).flatten := by
    rw [hall, hreg]
    simp only [List.flatten_cons]
    exact List.perm_append_comm.append_right _
  have hJ : ∀ p : Fin n, (p : ℕ) < 2 ↔ ∃ j : Fin w.length, (j : ℕ) < 1 ∧ w.Touches j p := by
    refine fun p => ⟨fun hp => ⟨c₀, Nat.one_pos, ?_⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
      · exact .inl (Fin.ext (by simp only [left]; omega))
      · exact .inr (Fin.ext (by simp only [right]; omega))
    · rintro ⟨j, hj, hjt⟩
      obtain rfl : j = c₀ := Fin.ext (Nat.lt_one_iff.1 hj)
      rcases hjt with rfl | rfl <;> simp only [left, right] <;> omega
  obtain ⟨hcl, e, he, hval⟩ := turns_region hw A hasc d 1 (by omega) le_rfl 2 (by omega) hJ
    (hperm.nodup_iff.2 hnd0)
  have hnd1 := hperm.nodup_iff.2 hnd0
  rw [hreg] at hcl he hval hnd1
  have he' := he.rotate A hnd1 hcl
  refine ⟨_, hall ▸ he', funext fun (u : Fin w.length × Bool) => ?_⟩
  set v := w.closureDiagram.nextVisit.symm u
  have hvu : w.closureDiagram.nextVisit v = u := Equiv.apply_symm_apply _ _
  have hedge : w.closureEdge (v.1, w.closureDiagram.outSlot v.1 v.2) =
      slotOf w u.1 false (visitPos w u) := by
    refine Eq.trans ?_ (slotPos_inSlot u).symm
    refine ((w.closureDiagram.inSlot_visitOfSlot ?_).symm.trans ?_)
    · refine (w.slotIsOut_closureEdge _).trans ?_
      rw [show w.slotIsOut (v.1, w.closureDiagram.outSlot v.1 v.2) = true from
        w.closureDiagram.isOutgoing_outSlot _ _]
      rfl
    · exact congrArg (fun u : Fin w.length × Bool => (u.1, w.closureDiagram.inSlot u.1 u.2)) hvu
  have hvmem : (v.1, w.closureDiagram.outSlot v.1 v.2) ∈
      (([slotOf w c₀ false l] ++ [slotOf w c₀ false r, slotOf w c₀ true r,
        slotOf w c₀ true l]) :: rest).flatten := by
    rw [← hreg]
    exact hperm.mem_iff.2 (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨v.1, List.mem_finRange _, rfl⟩,
      crossingRing_eq (w := w) v.1 ▸ (w.closureDiagram.perm_crossingSlots v.1).mem_iff.2
        (List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩)⟩)
  have hne : (v.1, w.closureDiagram.outSlot v.1 v.2) ∉ [slotOf w c₀ false l] := fun h => by
    have h' := congrArg (fun x => w.closureDiagram.isOutgoing x) (List.mem_singleton.1 h)
    simp only [LinkDiagram.isOutgoing_outSlot, isOutgoing_slotOf] at h'
    cases h'
  show (if isLeftVisit w.closureDiagram u then (0 : ℤ) else 1) -
    ((e v - if (v.1, w.closureDiagram.outSlot v.1 v.2) ∈
        ([slotOf w c₀ false l] : List (Fin w.closureDiagram.numCrossings × Fin 4)) then 1 else 0) +
      if w.closureDiagram.edge (v.1, w.closureDiagram.outSlot v.1 v.2) ∈
        ([slotOf w c₀ false l] : List (Fin w.closureDiagram.numCrossings × Fin 4)) then 1
        else 0) = _
  have hleft : isLeftVisit w.closureDiagram u = decide (visitPos w u = right (w.get u.1).1) := by
    obtain ⟨c, o⟩ := u
    show ((w.get c).2 == o) = _
    unfold visitPos
    cases o <;> cases (w.get c).2 <;> simp [left_ne_right]
  have hlast : slotOf w u.1 false (visitPos w u) ∈ [slotOf w c₀ false l] ↔
      u.1 = c₀ ∧ visitPos w u = l := by
    rw [List.mem_singleton]
    refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    have h₁ : u.1 = c₀ := congrArg Prod.fst h
    exact ⟨h₁, by rw [← slotPos_slotOf (touches_visitPos w u) false, h,
      slotPos_slotOf (.inl rfl)]⟩
  refine (congrArg₂ (fun x y : ℤ => _ - (x + y))
    ((congrArg (e v - ·) (if_neg hne)).trans ((sub_zero _).trans
      ((hval v hvmem).trans (congrArg (closeExp w) hvu))))
    (if_congr (Q := (u.1 : ℕ) = 0 ∧ visitPos w u = l)
      (((iff_of_eq (congrArg (· ∈ [slotOf w c₀ false l]) hedge)).trans hlast).trans
        ⟨fun h => ⟨congrArg Fin.val h.1, h.2⟩, fun h => ⟨Fin.ext h.1, h.2⟩⟩)
      rfl rfl)).trans ?_
  simp only [hleft, closeExp, axisTurning]
  by_cases hu : visitPos w u = right (w.get u.1).1
  · have hl : visitPos w u ≠ left (w.get u.1).1 := hu ▸ (left_ne_right _).symm
    have hnot : ¬ (slotOf w u.1 false (visitPos w u) ∈ [slotOf w c₀ false l]) := fun h => by
      obtain ⟨h₁, h₂⟩ := hlast.1 h
      exact hl (by rw [h₁, h₂])
    have hno : ¬ ((u.1 : ℕ) = 0 ∧ visitPos w u = l) := fun h =>
      hnot (hlast.2 ⟨Fin.ext h.1, h.2⟩)
    simp only [decide_eq_true hu, if_true, hno, if_false, hl, false_or, add_zero]
    split_ifs <;> first | ring1 | tauto
  · have hl : visitPos w u = left (w.get u.1).1 :=
      (touches_visitPos w u).resolve_right hu
    rw [decide_eq_false hu, if_neg Bool.false_ne_true, if_pos (.inl hl)]
    by_cases hfirst : IsFirst w u.1 (visitPos w u)
    · rw [if_pos hfirst, if_pos]
      · ring
      have hu0 : u.1 = c₀ := by
        by_contra hne'
        have hpos : (0 : ℕ) < u.1 := Nat.pos_of_ne_zero fun h => hne' (Fin.ext h)
        obtain ⟨j, hj, hjt⟩ : ∃ j : Fin w.length, j < u.1 ∧ w.Touches j (visitPos w u) := by
          rw [hl]
          have hsplit' : (w : List _) = w.take u.1 ++ w.get u.1 :: w.drop ((u.1 : ℕ) + 1) := by
            conv_lhs => rw [← List.take_append_drop u.1 w, List.drop_eq_getElem_cons u.1.isLt]
            rfl
          rcases hasc _ _ _ hsplit' with h | ⟨y, hy, hy'⟩
          · exact ⟨c₀, hpos, .inl (Fin.ext (by simp only [left]; omega))⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
            have hjk : j < u.1 := by simp at hj; omega
            rw [List.getElem_take] at hy'
            obtain ⟨j', hj', hjt⟩ := exists_touches_of_le hasc j (by omega) (left (w.get u.1).1)
              (by simp only [left, List.get_eq_getElem] at hy' ⊢; omega)
            exact ⟨j', Fin.lt_def.2 (by omega), hjt⟩
        exact hfirst.2 j hj hjt
      exact ⟨congrArg Fin.val hu0, hl.trans (by rw [hu0])⟩
    · rw [if_neg hfirst, if_neg]
      · ring
      rintro ⟨h₁, h₂⟩
      have h₁ : u.1 = c₀ := Fin.ext h₁
      exact hfirst ⟨touches_visitPos w u, fun j hj => absurd (h₁ ▸ hj) (Nat.not_lt_zero _)⟩

end Canon.MelvinMorton

end
