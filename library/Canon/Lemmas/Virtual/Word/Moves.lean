/-
Moves of the words of virtual braids.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Braid.ClosureDiagram.Stabilise
import Canon.Lemmas.Braid.ClosureDiagram.Triangle
import Canon.Lemmas.Virtual.Word.Basic

/-!
# Moves of closed virtual braids

The arcs of a closed braid do not depend on the kinds of its letters.  So rotations of a word and
exchanges of far letters are isotopies of the closures, the relations with virtual letters are
virtual or mixed moves, and a virtual letter on one further strand is a virtual curl.

## Main results

* `Virtual.BraidWord.detourEquivalent_rotate`, `Virtual.BraidWord.detourEquivalent_swap`: the first
  letter moves to the end; far letters commute.
* `Virtual.BraidWord.detourEquivalent_cancel`: two equal virtual letters cancel.
* `Virtual.BraidWord.detourEquivalent_slide`, `Virtual.BraidWord.detourEquivalent_slide_last`: a
  letter slides past two virtual letters.
* `Virtual.BraidWord.detourEquivalent_append_append`: these changes may be made anywhere in a word.
* `Virtual.BraidWord.detourEquivalent_stabilise`: virtual stabilisation.
-/

open Diagram Braid

namespace Virtual.BraidWord

variable {n n' : ℕ}

/-- The closure of a braid word, directed down the braid, with the kind of every crossing given by
`K`: virtual for `none`, positive for `some true` and negative for `some false`.  The signs of the
letters of the word are not used. -/
def picture (w : List (Fin (n - 1) × Bool)) (K : Fin w.length → Option Bool) :
    OrientedDiagram where
  code := { closureDiagram w with
    isOver := fun d => decide (d.2 = 1 ∨ d.2 = 3) == (K d.1).getD false
    isOver_rot := fun c i => overBit_rot ((K c).getD false) i }
  isVirtual j := (K j).isNone
  oddOver_of_isVirtual j h := by
    show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (K j).getD false) = false
    rw [Option.isNone_iff_eq_none.1 h]
    rfl
  orientation :=
    { out := (closureOrientation w).out
      out_edge := (closureOrientation w).out_edge
      out_opp := (closureOrientation w).out_opp
      loopDir := (closureOrientation w).loopDir }

/-- A bijection of the letters that keeps the kinds and carries arcs to arcs is an isotopy of the
pictures. -/
theorem isPlanarIsotopic_picture {w w' : List (Fin (n - 1) × Bool)}
    {K : Fin w.length → Option Bool} {K' : Fin w'.length → Option Bool}
    {e : Fin w.length ≃ Fin w'.length} (hl : (closureDiagram w).loops = (closureDiagram w').loops)
    (he : ∀ (x : Fin w.length) (i : ZMod 4), closureEdge w' (e x, i + 0) =
      (e (closureEdge w (x, i)).1, (closureEdge w (x, i)).2 + 0))
    (hK : ∀ j, K' (e j) = K j) : (picture w K).IsPlanarIsotopic (picture w' K') := by
  have hover : ∀ (x : Fin w.length) (i : ZMod 4),
      (decide (i + 0 = 1 ∨ i + 0 = 3) == (K' (e x)).getD false) =
        (decide (i = 1 ∨ i = 3) == (K x).getD false) := fun x i => by
    rw [add_zero, hK]
  have hout : ∀ i : ZMod 4, decide (i + 0 = 0 ∨ i + 0 = 3) = decide (i = 0 ∨ i = 3) := fun i => by
    rw [add_zero]
  exact ⟨hl, e, fun _ => 0, he,
    fun x => congrArg Option.isNone (hK x), fun x i _ => hover x i, fun _ i => hout i⟩

/-- The kinds of the letters of a virtual braid word, listed by the letters of a word of the same
length. -/
def kind (u : BraidWord n) {N : ℕ} (h : N = u.length) (j : Fin N) : Option Bool :=
  (u.get (j.cast h)).2

/-- The closure of a virtual braid may be drawn with any braid word on its letters. -/
theorem isPlanarIsotopic_closure {w : List (Fin (n - 1) × Bool)} {u : BraidWord n}
    (h : w.map Prod.fst = u.map Prod.fst) (hlen : w.length = u.length) :
    (picture w (kind u hlen)).IsPlanarIsotopic u.closure := by
  have hw : w.length = u.toBraid.length := hlen.trans u.length_toBraid.symm
  have hget : ∀ j : Fin w.length, (u.toBraid.get (j.cast hw)).1 = (w.get j).1 := fun j => by
    have h1 : (w.map Prod.fst)[j.val]'(by simp) = (u.map Prod.fst)[j.val]'(by simp [← hlen]) := by
      simp only [h]
    rw [List.getElem_map, List.getElem_map] at h1
    rw [get_toBraid]
    exact h1.symm
  have hval : ∀ j : Fin w.length, (u.toBraid.get (finCongr hw j)).1.val = (w.get j).1.val :=
    fun j => congrArg Fin.val (hget j)
  have hnext : ∀ (p : ℕ) (j k : Fin w.length), Touches w p j → IsCyclicNext (Touches w p) j k →
      IsCyclicNext (Touches u.toBraid p) (finCongr hw j) (finCongr hw k) := fun p j k hj hjk =>
    hjk.map_of_strictMonoOn _ (fun m => by rw [Touches, hval]) (fun a b _ _ hab => hab) hj
  have hover : ∀ (x : Fin w.length) (i : ZMod 4),
      (decide (i + 0 = 1 ∨ i + 0 = 3) == (u.toBraid.get (finCongr hw x)).2) =
        (decide (i = 1 ∨ i = 3) == (kind u hlen x).getD false) := fun x i => by
    rw [add_zero, get_toBraid]
    rfl
  have hout : ∀ i : ZMod 4, decide (i + 0 = 0 ∨ i + 0 = 3) = decide (i = 0 ∨ i = 3) := fun i => by
    rw [add_zero]
  refine ⟨loops_closureDiagram_relabel (finCongr hw) hval, finCongr hw, fun _ => 0,
    fun x i => ?_, fun x => rfl, fun x i _ => hover x i, fun _ i => hout i⟩
  rw [add_zero, add_zero]
  exact closureEdge_relabel (finCongr hw) hval hnext x i

/-- The letters of a virtual braid word and of its braid word are at the same positions. -/
theorem map_fst_toBraid (u : BraidWord n) :
    u.toBraid.map Prod.fst = u.map Prod.fst := by
  simp [toBraid]

/-- A relabelling of closed braid diagrams that carries the letters of one virtual braid word to
those of another is an isotopy of their closures. -/
theorem closure_of_isIsoVia {u u' : BraidWord n} {w w' : List (Fin (n - 1) × Bool)}
    (hw : w.map Prod.fst = u.map Prod.fst) (hw' : w'.map Prod.fst = u'.map Prod.fst)
    (hlen : w.length = u.length) (hlen' : w'.length = u'.length)
    {e : Fin w.length ≃ Fin w'.length}
    (h : (closureDiagram w).IsIsoVia (closureDiagram w') e fun _ => 0)
    (hu : ∀ j, u'.get ((e j).cast hlen') = u.get (j.cast hlen)) :
    OrientedDiagram.DetourEquivalent (closure u) (closure u') :=
  .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure hw hlen))))
    (.trans _ _ _ (.rel _ _ (.inl (isPlanarIsotopic_picture h.1 h.2.1
      fun j => congrArg Prod.snd (hu j))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure hw' hlen'))))

/-- The letters of a virtual braid word after its first letter is moved to its end. -/
theorem get_append_rotateLetters (a : Fin (n - 1) × Option Bool) (u : BraidWord n)
    (j : Fin ((a.1, true) :: u.toBraid).length) :
    (u ++ [a]).get ((rotateLetters (a.1, true) u.toBraid j).cast
        (by simp [length_toBraid])) =
      (a :: u).get (j.cast (by simp [length_toBraid])) := by
  have hlt := j.isLt
  have hlen := u.length_toBraid
  simp only [List.length_cons] at hlt
  simp only [List.get_eq_getElem, Fin.val_cast]
  by_cases hj : j.val = 0
  · simp [rotateLetters_val_zero (a.1, true) u.toBraid j hj, hj, hlen]
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have h : (rotateLetters (a.1, true) u.toBraid j).val = i := by
      rw [rotateLetters_val_succ (a.1, true) u.toBraid j hj, hi]
      rfl
    simp [h, hi, List.getElem_append_left (show i < u.length by omega)]

/-- The first letter of a virtual braid word may be moved to its end. -/
theorem detourEquivalent_rotate (a : Fin (n - 1) × Option Bool) (u : BraidWord n) :
    OrientedDiagram.DetourEquivalent (closure (a :: u)) (closure (u ++ [a])) :=
  closure_of_isIsoVia (by simp [map_fst_toBraid]) (by simp [map_fst_toBraid]) _ _
    (closureDiagram_cons_isIsoVia (a.1, true) u.toBraid) (get_append_rotateLetters a u)

/-- Conjugate virtual braid words have equivalent closures. -/
theorem detourEquivalent_append_comm (u v : BraidWord n) :
    OrientedDiagram.DetourEquivalent (closure (u ++ v)) (closure (v ++ u)) := by
  induction u generalizing v with
  | nil => rw [List.nil_append, List.append_nil]; exact .refl _
  | cons a u ih =>
    have h := ih (v ++ [a])
    rw [← List.append_assoc, List.append_assoc v] at h
    exact .trans _ _ _ (detourEquivalent_rotate a (u ++ v)) h

/-- The letters of a virtual braid word after its last two letters are exchanged. -/
theorem get_append_swapLastTwo (u : BraidWord n) (a b : Fin (n - 1) × Option Bool)
    (j : Fin (u.toBraid ++ [(a.1, true), (b.1, true)]).length) :
    (u ++ [b, a]).get ((swapLastTwo u.toBraid (a.1, true) (b.1, true) j).cast
        (by simp [length_toBraid])) =
      (u ++ [a, b]).get (j.cast (by simp [length_toBraid])) := by
  have hlt := j.isLt
  have hlen := u.length_toBraid
  have hval := swapLastTwo_val u.toBraid (a.1, true) (b.1, true) j
  simp only [List.length_append, List.length_cons, List.length_nil] at hlt
  simp only [List.get_eq_getElem, Fin.val_cast]
  by_cases h : j.val = u.toBraid.length
  · rw [if_pos h] at hval
    simp [hval, h, hlen]
  by_cases h' : j.val = u.toBraid.length + 1
  · rw [if_neg h, if_pos h'] at hval
    simp [hval, h', hlen]
  · rw [if_neg h, if_neg h'] at hval
    simp [hval, List.getElem_append_left (show j.val < u.length by omega)]

/-- The last two letters of a virtual braid word may be exchanged when they are far apart. -/
theorem detourEquivalent_swap (u : BraidWord n) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val)
    (x y : Option Bool) :
    OrientedDiagram.DetourEquivalent (closure (u ++ [(i, x), (j, y)]))
      (closure (u ++ [(j, y), (i, x)])) :=
  closure_of_isIsoVia (by simp [map_fst_toBraid]) (by simp [map_fst_toBraid]) _ _
    (closureDiagram_swap_isIsoVia u.toBraid (i, true) (j, true) h)
    (get_append_swapLastTwo u (i, x) (j, y))

/-- Pulling strands straight does not depend on the kinds of the crossings. -/
theorem straightened_picture (w : List (Fin (n - 1) × Bool)) (K : Fin w.length → Option Bool)
    (cs : List (Fin w.length)) :
    (picture w K).code.straightened cs = (closureDiagram w).straightened cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show detach (detach ((picture w K).code.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) = _
    rw [ih]
    rfl

/-- The number of strands that close up does not depend on the kinds of the crossings. -/
theorem closedStrands_picture (w : List (Fin (n - 1) × Bool)) (K : Fin w.length → Option Bool)
    (cs : List (Fin w.length)) :
    (picture w K).code.closedStrands cs = (closureDiagram w).closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h := straightened_picture w K cs
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ih
      (if_congr (iff_of_eq (congrArg (fun g => g (c, 0) = (c, 2)) h)) rfl rfl))
      (if_congr (iff_of_eq (congrArg (fun g => detach g (c, 0) (c, 2) (c, 1) = (c, 3)) h)) rfl rfl)

/-- Crossings erased from a closed braid diagram are erased from the picture with any kinds that
the other crossings keep. -/
theorem erases_picture {w : List (Fin (n - 1) × Bool)} {W : List (Fin (n' - 1) × Bool)}
    {K : Fin w.length → Option Bool} {K' : Fin W.length → Option Bool} {cs : List (Fin W.length)}
    {f : Fin w.length → Fin W.length}
    (h : (closureDiagram W).ErasesVia cs (closureDiagram w) f fun _ => 0)
    (hK : ∀ j, K' (f j) = K j) : OrientedDiagram.Erases (picture W K') cs (picture w K) := by
  have hover : ∀ (x : Fin w.length) (i : ZMod 4),
      (decide (i + 0 = 1 ∨ i + 0 = 3) == (K' (f x)).getD false) =
        (decide (i = 1 ∨ i = 3) == (K x).getD false) := fun x i => by
    rw [add_zero, hK]
  have hout : ∀ i : ZMod 4, decide (i + 0 = 0 ∨ i + 0 = 3) = decide (i = 0 ∨ i = 3) := fun i => by
    rw [add_zero]
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨h1.trans (congrArg _ (closedStrands_picture W K' cs).symm), f, fun _ => 0, h2, h3, ?_,
    fun x => congrArg Option.isNone (hK x), fun x i _ => hover x i, fun _ i => hout i⟩
  intro x i
  exact (congrFun (straightened_picture W K' cs) _).trans (h4 x i)

/-- The letter of a longer word at the index of a letter of its beginning. -/
theorem kind_append {u t : BraidWord n} {N M : ℕ} (h : N = u.length) (h' : M = (u ++ t).length)
    (j : Fin N) (k : Fin M) (hjk : k.val = j.val) : kind (u ++ t) h' k = kind u h j := by
  have hj : j.val < u.length := h ▸ j.isLt
  unfold kind
  simp only [List.get_eq_getElem, Fin.val_cast, hjk]
  rw [List.getElem_append_left hj]

/-- Two equal virtual letters cancel. -/
theorem detourEquivalent_cancel (u : BraidWord n) (i : Fin (n - 1)) :
    OrientedDiagram.DetourEquivalent (closure (u ++ [(i, none), (i, none)])) (closure u) := by
  have hlen : (u.toBraid ++ [(i, true), (i, !true)]).length =
      (u ++ [(i, (none : Option Bool)), (i, none)]).length := by simp [length_toBraid]
  have hnone : ∀ j : Fin (u.toBraid ++ [(i, true), (i, !true)]).length,
      u.toBraid.length ≤ j.val → kind (u ++ [(i, none), (i, none)]) hlen j = none := by
    intro j hj
    have h := u.length_toBraid
    rcases Cancel.eq_upper_or_lower u.toBraid i true j hj with rfl | rfl <;>
      simp [kind, Cancel.upper, Cancel.lower, h]
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure
    (by simp [map_fst_toBraid]) hlen)))) (.trans _ (picture u.toBraid (kind u u.length_toBraid)) _
      (.symm _ _ (.rel _ _ (.inr (.inr (.inl (.inl
        ⟨(Cancel.upper u.toBraid i true, 3), (Cancel.lower u.toBraid i true, 1),
          ⟨Cancel.upper_ne_lower _ _ _, ?_, ?_⟩, ?_, ?_, ?_⟩))))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure (map_fst_toBraid u) _))))
  · exact Cancel.edge_upper_zero u.toBraid i true
  · exact Cancel.edge_lower_two u.toBraid i true
  · exact congrArg Option.isNone (hnone _ le_rfl)
  · exact congrArg Option.isNone (hnone _ (Nat.le_succ _))
  · exact erases_picture (Cancel.erasesVia_upper_lower u.toBraid i true)
      fun j => kind_append _ _ j _ rfl

/-- The matching of the letters in the braid relation carries the kinds of the letters, the first of
the last three letters becoming the last one. -/
theorem kind_flipCrossing (u : BraidWord n) (i j : Fin (n - 1)) (a b c : Option Bool)
    (hlen : (u.toBraid ++ [(i, true), (j, true), (i, true)]).length =
      (u ++ [(i, a), (j, b), (i, c)]).length)
    (hlen' : (u.toBraid ++ [(j, true), (i, true), (j, true)]).length =
      (u ++ [(j, c), (i, b), (j, a)]).length)
    (x : Fin (u.toBraid ++ [(i, true), (j, true), (i, true)]).length) :
    kind (u ++ [(j, c), (i, b), (j, a)]) hlen' (Triangle.flipCrossing u.toBraid i j x) =
      kind (u ++ [(i, a), (j, b), (i, c)]) hlen x := by
  have h := u.length_toBraid
  by_cases hx : x.val < u.toBraid.length
  · rw [(Triple.isWordPrefix u.toBraid i j i).eq_head_of_lt hx, Triangle.flipCrossing_head]
    exact (kind_append h hlen' ⟨x.val, hx⟩ _ rfl).trans (kind_append h hlen ⟨x.val, hx⟩ _ rfl).symm
  · rcases Triple.eq_of_le u.toBraid i j i x (not_lt.1 hx) with rfl | rfl | rfl
    · rw [Triangle.flipCrossing_first]
      simp [kind, Triple.first, Triple.third, h]
    · rw [Triangle.flipCrossing_second]
      simp [kind, Triple.second, h]
    · rw [Triangle.flipCrossing_third]
      simp [kind, Triple.first, Triple.third, h]

/-- The arcs after a triangle is flipped do not depend on the over strands. -/
theorem flipEdge_update (D : PD) (o : D.Dart → Bool) (ho : ∀ c i, o (c, i + 1) = !o (c, i))
    (a b c d : D.Dart) :
    ({ D with isOver := o, isOver_rot := ho } : PD).flipEdge a b c d = D.flipEdge a b c d :=
  rfl

/-- The arcs after a triangle is flipped do not depend on the kinds of the crossings. -/
theorem flipEdge_picture (w : List (Fin (n - 1) × Bool)) (K : Fin w.length → Option Bool)
    (a b c d : Fin w.length × ZMod 4) :
    (picture w K).code.flipEdge a b c d = (closureDiagram w).flipEdge a b c d :=
  flipEdge_update (closureDiagram w) _ _ a b c d

/-- The arcs of a closed braid diagram are given by its rule for the arcs. -/
theorem edge_closureDiagram (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    (closureDiagram w).edge d = closureEdge w d :=
  rfl

/-- The arcs after the triangle of the last three crossings is flipped. -/
theorem flipEdge_closureDiagram (w : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1))
    (d : (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).Dart) :
    (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).flipEdge (Triple.third w i j i, 1)
        (Triple.first w i j i, 3) (Triple.second w i j i, 2) d =
      Triangle.passPerm w i j ((closureDiagram _).edge ((Triangle.passPerm w i j).symm d)) :=
  rfl

/-- The braid relation carries the arcs after the triangle is flipped to arcs of the other word. -/
theorem closureEdge_flipCrossing (w : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (hij : i.val + 1 = j.val) {d q : Fin (w ++ [(i, true), (j, true), (i, true)]).length × ZMod 4}
    (hq : q = Triangle.passPerm w i j (closureEdge _ ((Triangle.passPerm w i j).symm d))) :
    closureEdge (w ++ [(j, true), (i, true), (j, true)])
      (Triangle.flipCrossing w i j d.1, d.2 + 0) =
        (Triangle.flipCrossing w i j q.1, q.2 + 0) := by
  have h1 := Triangle.closureEdge_flipDart w i j hij ((Triangle.passPerm w i j).symm d)
  unfold Triangle.flipDart at h1
  rw [Equiv.apply_symm_apply, ← hq] at h1
  rw [add_zero, add_zero]
  exact h1

/-- The braid relation flips the triangle of the last three crossings, whatever the kinds of the
crossings. -/
theorem flipsAt_picture (w : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (hij : i.val + 1 = j.val)
    {K : Fin (w ++ [(i, true), (j, true), (i, true)]).length → Option Bool}
    {K' : Fin (w ++ [(j, true), (i, true), (j, true)]).length → Option Bool}
    (hK : ∀ x, K' (Triangle.flipCrossing w i j x) = K x) :
    (picture _ K).FlipsAt (Triple.third w i j i, 1) (Triple.first w i j i, 3)
      (Triple.second w i j i, 2) (picture _ K') := by
  have hover : ∀ (x : Fin (w ++ [(i, true), (j, true), (i, true)]).length) (d : ZMod 4),
      (decide (d + 0 = 1 ∨ d + 0 = 3) == (K' (Triangle.flipCrossing w i j x)).getD false) =
        (decide (d = 1 ∨ d = 3) == (K x).getD false) := fun x d => by
    rw [add_zero, hK]
  have hout : ∀ d : ZMod 4, decide (d + 0 = 0 ∨ d + 0 = 3) = decide (d = 0 ∨ d = 3) := fun d => by
    rw [add_zero]
  refine ⟨Triangle.loops_eq w i j, Triangle.flipCrossing w i j, fun _ => 0, fun x d => ?_,
    fun x => congrArg Option.isNone (hK x), fun x d _ => hover x d, fun _ d => hout d⟩
  exact closureEdge_flipCrossing w hij ((flipEdge_picture _ K (Triple.third w i j i, 1)
    (Triple.first w i j i, 3) (Triple.second w i j i, 2) (x, d)).trans
      ((flipEdge_closureDiagram w i j (x, d)).trans
        (congrArg (Triangle.passPerm w i j) (edge_closureDiagram _ _))))

/-- **The mixed relation.**  A letter slides past two virtual letters. -/
theorem detourEquivalent_slide_last (u : BraidWord n) {i j : Fin (n - 1)} (hij : i.val + 1 = j.val)
    (k : Option Bool) :
    OrientedDiagram.DetourEquivalent (closure (u ++ [(i, none), (j, none), (i, k)]))
      (closure (u ++ [(j, k), (i, none), (j, none)])) := by
  set w := u.toBraid with hw
  have h := u.length_toBraid
  have hlen : (w ++ [(i, true), (j, true), (i, true)]).length =
      (u ++ [(i, none), (j, none), (i, k)]).length := by simp [hw, h]
  have hlen' : (w ++ [(j, true), (i, true), (j, true)]).length =
      (u ++ [(j, k), (i, none), (j, none)]).length := by simp [hw, h]
  set X := picture _ (kind (u ++ [(i, none), (j, none), (i, k)]) hlen) with hX
  set Y := picture _ (kind (u ++ [(j, k), (i, none), (j, none)]) hlen') with hY
  have hT : X.IsTriangle (Triple.third w i j i, 1) (Triple.first w i j i, 3)
      (Triple.second w i j i, 2) :=
    ⟨(Triple.first_ne_third w i j i).symm, Triple.first_ne_second w i j i,
      (Triple.second_ne_third w i j i).symm,
      closureEdge_symm (Triangle.iji_edge_first_three w i j hij),
      Triangle.iji_edge_first_zero w i j hij, Triangle.iji_edge_second_three w i j hij⟩
  have hF : X.FlipsAt (Triple.third w i j i, 1) (Triple.first w i j i, 3)
      (Triple.second w i j i, 2) Y :=
    flipsAt_picture w hij (kind_flipCrossing u i j none none k hlen hlen')
  have hfirst : X.isVirtual (Triple.first w i j i) = true := by
    show (kind _ hlen (Triple.first w i j i)).isNone = true
    simp [kind, Triple.first, hw, h]
  have hsecond : X.isVirtual (Triple.second w i j i) = true := by
    show (kind _ hlen (Triple.second w i j i)).isNone = true
    simp [kind, Triple.second, hw, h]
  have hthird : X.isVirtual (Triple.third w i j i) = k.isNone := by
    show (kind _ hlen (Triple.third w i j i)).isNone = _
    simp [kind, Triple.third, hw, h]
  have hmove : (X.FlipsVirtualTriangle Y ∨ Y.FlipsVirtualTriangle X) ∨
      (X.FlipsMixedTriangle Y ∨ Y.FlipsMixedTriangle X) := by
    cases k with
    | none => exact .inl (.inl ⟨(Triple.third w i j i, 1), (Triple.first w i j i, 3),
        (Triple.second w i j i, 2), hT, hthird, hfirst, hsecond, hF⟩)
    | some b => exact .inr (.inl ⟨(Triple.third w i j i, 1), (Triple.first w i j i, 3),
        (Triple.second w i j i, 2), hT, hthird, hfirst, hsecond, hF⟩)
  exact .trans _ X _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure
    (by simp [hw, map_fst_toBraid]) hlen)))) (.trans _ Y _ (.rel _ _ (.inr (.inr (.inr hmove))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure (by simp [hw, map_fst_toBraid]) hlen'))))

/-- A change at the end of all words may be made anywhere in a word. -/
theorem detourEquivalent_append_append {a b : BraidWord n}
    (h : ∀ w : BraidWord n, OrientedDiagram.DetourEquivalent (closure (w ++ a)) (closure (w ++ b)))
    (u v : BraidWord n) :
    OrientedDiagram.DetourEquivalent (closure (u ++ a ++ v)) (closure (u ++ b ++ v)) := by
  have h1 := h (v ++ u)
  rw [List.append_assoc, List.append_assoc] at h1
  exact .trans _ _ _ (detourEquivalent_append_comm _ _)
    (.trans _ _ _ h1 (detourEquivalent_append_comm _ _))

/-- **The mixed relation**, read the other way round: the first of the last three letters slides
past two virtual letters. -/
theorem detourEquivalent_slide (w : BraidWord n) (i j : Fin (n - 1)) (h : i.val + 1 = j.val)
    (x : Option Bool) :
    OrientedDiagram.DetourEquivalent (closure (w ++ [(i, x), (j, none), (i, none)]))
      (closure (w ++ [(j, none), (i, none), (j, x)])) := by
  have hc := fun k u v => detourEquivalent_append_append (n := n) (a := [(k, none), (k, none)])
    (b := []) (fun w => by rw [List.append_nil]; exact detourEquivalent_cancel w k) u v
  have hs := detourEquivalent_append_append
    (fun w : BraidWord n => detourEquivalent_slide_last w h x) (w ++ [(j, none), (i, none)])
      [(j, none), (i, none)]
  have h1 := hc j w [(i, x), (j, none), (i, none)]
  have h2 := hc i (w ++ [(j, none)]) [(j, none), (i, x), (j, none), (i, none)]
  have h3 := hc j (w ++ [(j, none), (i, none), (j, x), (i, none)]) [(i, none)]
  have h4 := hc i (w ++ [(j, none), (i, none), (j, x)]) []
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    at hs h1 h2 h3 h4
  exact .trans _ _ _ (.symm _ _ h1) (.trans _ _ _ (.symm _ _ h2)
    (.trans _ _ _ hs (.trans _ _ _ h3 h4)))

/-- **Virtual stabilisation.**  A virtual crossing with one further strand at the end of the word is
a virtual curl. -/
theorem detourEquivalent_stabilise (u : BraidWord n) (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) :
    OrientedDiagram.DetourEquivalent (closure (u.lift ++ [(i, none)])) (closure u) := by
  have h := u.length_toBraid
  have hlen : (succWord u.toBraid ++ [(i, true)]).length =
      (u.lift ++ [(i, (none : Option Bool))]).length := by
    rw [List.length_append, length_succWord, h]
    simp [lift]
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl (isPlanarIsotopic_closure
    (by simp [succWord, toBraid, lift]) hlen)))) (.trans _
      (picture u.toBraid (kind u u.length_toBraid)) _ (.symm _ _ (.rel _ _ (.inr (.inl (.inl
        ⟨(Stabilise.last u.toBraid i true, 0), Stabilise.edge_last_zero hi, ?_,
          erases_picture (Stabilise.erasesVia u.toBraid i true hi) fun j => ?_⟩)))))
      (.rel _ _ (.inl (isPlanarIsotopic_closure (map_fst_toBraid u) _))))
  · show (kind _ hlen (Stabilise.last u.toBraid i true)).isNone = true
    unfold kind
    simp only [List.get_eq_getElem, Fin.val_cast, Stabilise.last_val, h]
    simp [lift]
  · have hj : j.val < u.length := h ▸ j.isLt
    have h1 : ((Stabilise.isWordPrefix u.toBraid i true).head j).val = j.val := rfl
    unfold kind
    simp only [List.get_eq_getElem, Fin.val_cast, h1]
    simp [lift, hj, List.getElem_append_left]

end Virtual.BraidWord
