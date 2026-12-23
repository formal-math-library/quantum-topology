/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Plane.Corner
import Canon.Lemmas.WFoam.SKTG.Sliced.Crossings

/-!
# The heights of the regions of a sliced diagram

A flow along the pieces of a sliced diagram adds up to heights of the regions between them, on every
horizontal line. The heights on one line determine those on the next one.

## Main definitions

* `WFoamB.SKTG.Sliced.Climbs`: the heights on a horizontal line.
* `WFoamB.SKTG.Sliced.Fill`: the heights fit together at some simple tangles.

## Main result

* `WFoamB.SKTG.Sliced.exists_fill`: the heights above a horizontal line.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)}

/-- The heights `H` of the regions between the pieces with the lower ends `L`, which add up the flow
`G` upwards along the pieces, from `a` on the left to `b` on the right. -/
def Climbs (G : Port → ℚ) (H : Port → ℚ × ℚ) : ℚ → List Foot → ℚ → Prop
  | a, [], b => b = a
  | a, x :: L, b => H x.1 = (a + G x.1, a) ∧ Climbs G H (a + G x.1) L b

variable {G : Port → ℚ} {H H' : Port → ℚ × ℚ} {a b : ℚ}

theorem climbs_append {L' : List Foot} :
    Climbs G H a (L ++ L') b ↔ ∃ m, Climbs G H a L m ∧ Climbs G H m L' b := by
  induction L generalizing a with
  | nil => exact ⟨fun h => ⟨a, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  | cons x L ih => simp [Climbs, ih, and_assoc]

theorem Climbs.congr (h : Climbs G H a L b) (hH : ∀ x ∈ L, H' x.1 = H x.1) :
    Climbs G H' a L b := by
  induction L generalizing a with
  | nil => exact h
  | cons x L ih =>
    exact ⟨(hH x List.mem_cons_self).trans h.1, ih h.2 fun y hy => hH y (List.mem_cons_of_mem _ hy)⟩

/-- A place at one of the simple tangles. -/
def Made (W : List (SimpleTangle I ℕ × ℕ)) : Port → Prop
  | .inl (x, _) => x ∈ (W.flatMap coloured).map Prod.fst
  | .inr (.leg v _) => v ∈ nodes W
  | _ => False

/-- The heights `H` fit together at the simple tangles `W`. -/
structure Fill (G : Port → ℚ) (σ : ℕ → Bool) (H : Port → ℚ × ℚ)
    (L : List Foot) (W : List (SimpleTangle I ℕ × ℕ)) : Prop where
  link : ∀ l ∈ pieces L W, H l.2 = (H l.1).swap
  crossing : ∀ j ∈ crossings W, sideRule.crossing (σ j) (fun i => H (.inl (.over j, i)))
    fun i => H (.inl (.under j, i))
  vertex : ∀ v ∈ nodes W, sideRule.vertex (H (.inr (.leg v 0))) (H (.inr (.leg v 1)))
    (H (.inr (.leg v 2)))
  minimum : ∀ j ∈ minima W, H (.inl (.over j, true)) = (H (.inl (.over j, false))).swap
  sub : ∀ p, Made W p → (H p).1 - (H p).2 = G p

/-- The flow `G` fits together at the simple tangles `W`. -/
structure Flow (G : Port → ℚ) (σ : ℕ → Bool) (L : List Foot) (W : List (SimpleTangle I ℕ × ℕ)) :
    Prop where
  link : ∀ l ∈ pieces L W, G l.2 = -G l.1
  crossing : ∀ j ∈ crossings W, flowRule.crossing (σ j) (fun i => G (.inl (.over j, i)))
    fun i => G (.inl (.under j, i))
  vertex : ∀ v ∈ nodes W, flowRule.vertex (G (.inr (.leg v 0))) (G (.inr (.leg v 1)))
    (G (.inr (.leg v 2)))
  minimum : ∀ j ∈ minima W, G (.inl (.over j, true)) = -G (.inl (.over j, false))

/-- A condition on the two places that a piece joins does not depend on its direction. -/
theorem piece_iff {α : Type*} {ι : α → α} (hι : Function.Involutive ι) (G : Port → α) (x : Foot)
    (q : Port) : G (piece x q).2 = ι (G (piece x q).1) ↔ G q = ι (G x.1) := by
  obtain ⟨x, - | -⟩ := x
  · exact ⟨fun h => by rw [show G x = ι (G q) from h, hι], fun h => by
      show G x = ι (G q)
      rw [h, hι]⟩
  · rfl

section One

variable {σ : ℕ → Bool} {P Q : List Foot} {p q : List (TangleEnd I)} {j : ℕ}

/-- The heights above a vertex. -/
theorem exists_fill_node {x y z : Foot} {v : ℕ} (h : P.length = p.length)
    (hG : Flow G σ (P ++ x :: y :: z :: Q) [((p, .inl v, q), j)])
    (hL : ∀ a ∈ P ++ x :: y :: z :: Q, ¬ Made [((p, .inl v, q), j)] a.1)
    (h₀ : Climbs G H a (P ++ x :: y :: z :: Q) b) :
    ∃ H', (∀ r, ¬ Made [((p, .inl v, q), j)] r → H' r = H r) ∧ Climbs G H' a (P ++ Q) b ∧
      Fill G σ H' (P ++ x :: y :: z :: Q) [((p, .inl v, q), j)] := by
  obtain ⟨m, hP, hx, hy, hz, hQ⟩ := climbs_append.1 h₀
  have hl := hG.link
  rw [pieces_of_length h] at hl
  simp only [ending, List.cons_append, List.nil_append, List.forall_mem_cons,
    piece_iff neg_involutive] at hl
  have hv := hG.vertex v List.mem_cons_self
  rw [flowRule, hl.1, hl.2.1, hl.2.2.1] at hv
  simp only [List.forall_mem_append, List.forall_mem_cons] at hL
  set H' : Port → ℚ × ℚ := fun p => match p with
    | .inr (.leg v' k) => if v' = v then ![(H x.1).swap, (H y.1).swap, (H z.1).swap] k
        else H (.inr (.leg v' k))
    | p => H p
  have hne : ∀ r, ¬ Made [((p, .inl v, q), j)] r → H' r = H r := by
    rintro (r | i | ⟨v', k⟩ | i) hr
    · rfl
    · rfl
    · exact if_neg fun e => hr (show v' ∈ [v] from List.mem_singleton.2 e)
    · rfl
  have h0 : H' (.inr (.leg v 0)) = (H x.1).swap := if_pos rfl
  have h1 : H' (.inr (.leg v 1)) = (H y.1).swap := if_pos rfl
  have h2 : H' (.inr (.leg v 2)) = (H z.1).swap := if_pos rfl
  have e : m + G x.1 + G y.1 + G z.1 = m := by linarith
  refine ⟨H', hne, climbs_append.2 ⟨m, hP.congr fun r hr => hne _ (hL.1 r hr),
    (e ▸ hQ).congr fun r hr => hne _ (hL.2.2.2.2 r hr)⟩, ?_, List.forall_mem_nil _, ?_,
    List.forall_mem_nil _, ?_⟩
  · rw [pieces_of_length h]
    simp only [ending, List.cons_append, List.nil_append, List.forall_mem_cons,
      piece_iff (ι := Prod.swap) Prod.swap_swap, h0, h1, h2, hne _ hL.2.1, hne _ hL.2.2.1,
      hne _ hL.2.2.2.1, true_and]
    exact List.forall_mem_nil _
  · refine List.forall_mem_singleton.2 ?_
    rw [h0, h1, h2, hx, hy, hz, e]
    exact ⟨rfl, rfl, rfl⟩
  · have key : ∀ {k : Fin 3} {r : Foot} {m : ℚ}, H' (.inr (.leg v k)) = (H r.1).swap →
        H r.1 = (m + G r.1, m) → G (.inr (.leg v k)) = -G r.1 →
        (H' (.inr (.leg v k))).1 - (H' (.inr (.leg v k))).2 = G (.inr (.leg v k)) :=
      fun h h' h'' => by
        rw [h, h', h'']
        simp
    rintro (r | i | ⟨v', k⟩ | i) hr
    · cases hr
    · cases hr
    · obtain rfl : v' = v := List.mem_singleton.1 hr
      fin_cases k
      exacts [key h0 hx hl.1, key h1 hy hl.2.1, key h2 hz hl.2.2.1]
    · cases hr

/-- The heights above a maximum. -/
theorem exists_fill_cap {x y : Foot} {z : TangleEnd I} (h : P.length = p.length)
    (hG : Flow G σ (P ++ x :: y :: Q) [((p, .inr (.inl z), q), j)])
    (h₀ : Climbs G H a (P ++ x :: y :: Q) b) :
    Climbs G H a (P ++ Q) b ∧ Fill G σ H (P ++ x :: y :: Q) [((p, .inr (.inl z), q), j)] := by
  obtain ⟨m, hP, hx, hy, hQ⟩ := climbs_append.1 h₀
  have hl := hG.link
  rw [pieces_of_length h] at hl
  simp only [ending, List.cons_append, List.nil_append, List.forall_mem_cons,
    piece_iff neg_involutive] at hl
  have e : m + G x.1 + G y.1 = m := by rw [hl.1]; ring
  refine ⟨climbs_append.2 ⟨m, hP, e ▸ hQ⟩, ?_, List.forall_mem_nil _, List.forall_mem_nil _,
    List.forall_mem_nil _, ?_⟩
  · rw [pieces_of_length h]
    simp only [ending, List.cons_append, List.nil_append, List.forall_mem_cons,
      piece_iff (ι := Prod.swap) Prod.swap_swap, hx, hy, e]
    exact ⟨rfl, List.forall_mem_nil _⟩
  · rintro (r | i | ⟨v', k⟩ | i) hr <;> cases hr

/-- The heights above a minimum. -/
theorem exists_fill_cup {x : TangleEnd I} (h : P.length = p.length)
    (hG : Flow G σ (P ++ Q) [((p, .inr (.inr (.inl x)), q), j)])
    (hL : ∀ a ∈ P ++ Q, ¬ Made [((p, .inr (.inr (.inl x)), q), j)] a.1)
    (h₀ : Climbs G H a (P ++ Q) b) :
    ∃ H', (∀ r, ¬ Made [((p, .inr (.inr (.inl x)), q), j)] r → H' r = H r) ∧
      Climbs G H' a
        (P ++ (.inl (.over j, x.2), x.2) :: (.inl (.over j, !x.2), !x.2) :: Q) b ∧
      Fill G σ H' (P ++ Q) [((p, .inr (.inr (.inl x)), q), j)] := by
  obtain ⟨m, hP, hQ⟩ := climbs_append.1 h₀
  have hL := List.forall_mem_append.1 hL
  have hm := hG.minimum j List.mem_cons_self
  set g := G (.inl (.over j, x.2)) with hg
  have hg' : G (.inl (.over j, !x.2)) = -g := by
    rcases x with ⟨x, - | -⟩
    exacts [hm, neg_eq_iff_eq_neg.1 hm.symm]
  set H' : Port → ℚ × ℚ := fun p => match p with
    | .inl (r, i) => if r = .over j then (if i = x.2 then (m + g, m) else (m, m + g))
        else H (.inl (r, i))
    | p => H p with hH'
  have hne : ∀ r, ¬ Made [((p, .inr (.inr (.inl x)), q), j)] r → H' r = H r := by
    rintro (⟨r, i⟩ | r) hr
    · exact if_neg fun e => hr (show r ∈ [Mark.over j] from List.mem_singleton.2 e)
    · rfl
  have h0 : H' (.inl (.over j, x.2)) = (m + g, m) := by simp [hH']
  have h1 : H' (.inl (.over j, !x.2)) = (m, m + g) := by simp [hH']
  refine ⟨H', hne, ?_, ?_, List.forall_mem_nil _, List.forall_mem_nil _, ?_, ?_⟩
  · refine climbs_append.2 ⟨m, hP.congr fun r hr => hne _ (hL.1 r hr), h0, ?_, ?_⟩
    · rw [h1, ← hg, hg']
      simp
    · rw [← hg, hg', add_neg_cancel_right]
      exact hQ.congr fun r hr => hne _ (hL.2 r hr)
  · rw [pieces_of_length h]
    exact List.forall_mem_nil _
  · refine List.forall_mem_singleton.2 ?_
    rcases x with ⟨x, - | -⟩
    exacts [h1.trans (congrArg Prod.swap h0).symm, h0.trans (congrArg Prod.swap h1).symm]
  · rintro (⟨r, i⟩ | i | ⟨v', k⟩ | i) hr
    · obtain rfl : r = Mark.over j := List.mem_singleton.1 hr
      rcases Bool.eq_or_eq_not i x.2 with rfl | rfl
      · rw [h0, ← hg, add_sub_cancel_left]
      · rw [h1, hg', sub_add_cancel_left]
    · cases hr
    · cases hr
    · cases hr

/-- The heights above a crossing. -/
theorem exists_fill_cross {u w : Foot} {x y : TangleEnd I} {o : Bool} (h : P.length = p.length)
    (hu : u.2 = x.2) (hw : w.2 = y.2)
    (hG : Flow G σ (P ++ u :: w :: Q) [((p, .inr (.inr (.inr (x, y, o))), q), j)])
    (hσ : σ j = (o == (x.2 == y.2)))
    (hL : ∀ a ∈ P ++ u :: w :: Q, ¬ Made [((p, .inr (.inr (.inr (x, y, o))), q), j)] a.1)
    (h₀ : Climbs G H a (P ++ u :: w :: Q) b) :
    ∃ H', (∀ r, ¬ Made [((p, .inr (.inr (.inr (x, y, o))), q), j)] r → H' r = H r) ∧
      Climbs G H' a (P ++ (.inl (pieceMark (!o) j, w.2), w.2) ::
        (.inl (pieceMark o j, u.2), u.2) :: Q) b ∧
      Fill G σ H' (P ++ u :: w :: Q) [((p, .inr (.inr (.inr (x, y, o))), q), j)] := by
  obtain ⟨m, hP, hu', hw', hQ⟩ := climbs_append.1 h₀
  simp only [List.forall_mem_append, List.forall_mem_cons] at hL
  have hl := hG.link
  rw [pieces_of_length h] at hl
  simp only [ending, List.cons_append, List.nil_append, List.forall_mem_cons,
    piece_iff neg_involutive] at hl
  set A := pieceMark o j with hA
  set B := pieceMark (!o) j with hB
  have hAB : A ≠ B := fun e => by simpa using (pieceMark_eq_iff.1 e).1
  have e : G (.inl (B, w.2)) + G (.inl (A, u.2)) = G u.1 + G w.1 := by
    have hc := hG.crossing j List.mem_cons_self
    cases o
    · have := (flowRule_crossing_iff _ w.2 u.2 _ _).1 hc
      have h1 : G (.inl (.under j, !u.2)) = -G u.1 := hl.1
      have h2 : G (.inl (.over j, !w.2)) = -G w.1 := hl.2.1
      show G (.inl (.over j, w.2)) + G (.inl (.under j, u.2)) = _
      linarith
    · have := (flowRule_crossing_iff _ u.2 w.2 _ _).1 hc
      have h1 : G (.inl (.over j, !u.2)) = -G u.1 := hl.1
      have h2 : G (.inl (.under j, !w.2)) = -G w.1 := hl.2.1
      show G (.inl (.under j, w.2)) + G (.inl (.over j, u.2)) = _
      linarith
  set gA := G (.inl (A, u.2)) with hgA
  set gB := G (.inl (B, w.2)) with hgB
  set H' : Port → ℚ × ℚ := fun p => match p with
    | .inl (r, i) => if r = A then (if i = u.2 then (m + gB + gA, m + gB) else (H u.1).swap)
        else if r = B then (if i = w.2 then (m + gB, m) else (H w.1).swap) else H (.inl (r, i))
    | p => H p with hH'
  have hne : ∀ r, ¬ Made [((p, .inr (.inr (.inr (x, y, o))), q), j)] r → H' r = H r := by
    rintro (⟨r, i⟩ | r) hr
    · have h1 : r ≠ A := fun e => hr (show r ∈ [A, B] from e ▸ List.mem_cons_self)
      have h2 : r ≠ B := fun e => hr (show r ∈ [A, B] from e ▸ by simp)
      simp [hH', h1, h2]
    · rfl
  have h0 : H' (.inl (A, u.2)) = (m + gB + gA, m + gB) := by simp [hH']
  have h1 : H' (.inl (A, !u.2)) = (H u.1).swap := by simp [hH']
  have h2 : H' (.inl (B, w.2)) = (m + gB, m) := by simp [hH', hAB.symm]
  have h3 : H' (.inl (B, !w.2)) = (H w.1).swap := by simp [hH', hAB.symm]
  refine ⟨H', hne, ?_, ?_, ?_, List.forall_mem_nil _, List.forall_mem_nil _, ?_⟩
  · refine climbs_append.2 ⟨m, hP.congr fun r hr => hne _ (hL.1 r hr), h2, h0, ?_⟩
    rw [← hgA, ← hgB, add_assoc, e, ← add_assoc]
    exact hQ.congr fun r hr => hne _ (hL.2.2.2 r hr)
  · rw [pieces_of_length h]
    simp only [ending, List.cons_append, List.nil_append, List.forall_mem_cons,
      piece_iff (ι := Prod.swap) Prod.swap_swap, ← hA, ← hB, h1, h3, hne _ hL.2.1, hne _ hL.2.2.1,
      true_and]
    exact List.forall_mem_nil _
  · refine List.forall_mem_singleton.2 ?_
    rw [hu'] at h1
    rw [hw'] at h3
    have e' : m + gB + gA = m + G u.1 + G w.1 := by linarith
    rw [← hu, ← hw] at hσ
    cases o
    · refine (sideRule_crossing_iff (σ j) (!w.2) u.2 _ _).2 ((if_pos ?_).mpr ?_)
      · rw [hσ]
        cases u.2 <;> cases w.2 <;> rfl
      · rw [Bool.not_not]
        show Turns (H' (.inl (B, !w.2))) (H' (.inl (A, u.2))) (H' (.inl (B, w.2)))
          (H' (.inl (A, !u.2)))
        rw [h0, h1, h2, h3]
        exact ⟨e', rfl, rfl, rfl⟩
    · refine (sideRule_crossing_iff (σ j) (!u.2) (!w.2) _ _).2 ((if_pos ?_).mpr ?_)
      · rw [hσ]
        cases u.2 <;> cases w.2 <;> rfl
      · rw [Bool.not_not, Bool.not_not]
        show Turns (H' (.inl (A, !u.2))) (H' (.inl (B, !w.2))) (H' (.inl (A, u.2)))
          (H' (.inl (B, w.2)))
        rw [h0, h1, h2, h3]
        exact ⟨rfl, e', rfl, rfl⟩
  · rintro (⟨r, i⟩ | i | ⟨v', k⟩ | i) hr
    · rcases List.mem_pair.1 hr with rfl | rfl
      · rcases Bool.eq_or_eq_not i u.2 with rfl | rfl
        · rw [← hA, h0, ← hgA, add_sub_cancel_left]
        · rw [← hA, h1, hu', hl.1]
          simp
      · rcases Bool.eq_or_eq_not i w.2 with rfl | rfl
        · rw [← hB, h2, ← hgB, add_sub_cancel_left]
        · rw [← hB, h3, hw', hl.2.1]
          simp
    · cases hr
    · cases hr
    · cases hr

end One

/-- The heights above one simple tangle. -/
theorem exists_fill_one {σ : ℕ → Bool} {l : SimpleTangle I ℕ × ℕ} (h : Fits L [l])
    (hG : Flow G σ L [l]) (hσ : ∀ a ∈ signs [l], σ a.1 = a.2) (hL : ∀ a ∈ L, ¬ Made [l] a.1)
    (h₀ : Climbs G H a L b) :
    ∃ H', (∀ p, ¬ Made [l] p → H' p = H p) ∧ Climbs G H' a (next L l) b ∧ Fill G σ H' L [l] := by
  cases h with
  | node h _ =>
    rw [next_of_length h]
    exact exists_fill_node h hG hL h₀
  | cap h _ _ =>
    rw [next_of_length h]
    exact ⟨H, fun _ _ => rfl, exists_fill_cap h hG h₀⟩
  | cup h _ =>
    rw [next_of_length h]
    exact exists_fill_cup h hG hL h₀
  | cross h hu hw _ =>
    rw [next_of_length h]
    exact exists_fill_cross h hu hw hG (hσ _ List.mem_cons_self) hL h₀

theorem made_cons {l : SimpleTangle I ℕ × ℕ} {p : Port} :
    Made (l :: W) p ↔ Made [l] p ∨ Made W p := by
  rcases p with ⟨x, i⟩ | i | ⟨v, k⟩ | i
  · simp [Made]
  · exact (or_self_iff (a := False)).symm
  · show v ∈ nodes ([l] ++ W) ↔ _
    rw [nodes, List.filterMap_append, List.mem_append]
    rfl
  · exact (or_self_iff (a := False)).symm

/-- The places at different simple tangles are different. -/
theorem not_made_of_made {l : SimpleTangle I ℕ × ℕ} (hn : ((l :: W).map Prod.snd).Nodup)
    (hv : (nodes (l :: W)).Nodup) {p : Port} (hp : Made [l] p) : ¬ Made W p := by
  rcases p with ⟨x, i⟩ | i | ⟨v, k⟩ | i
  · have := nodup_coloured hn
    rw [List.flatMap_cons, List.map_append] at this
    intro h
    exact (List.nodup_append.1 this).2.2 x (by simpa [Made] using hp) x h rfl
  · exact id
  · have : (nodes ([l] ++ W)).Nodup := hv
    rw [nodes, List.filterMap_append] at this
    intro h
    exact (List.nodup_append.1 this).2.2 v hp v h rfl
  · exact id

/-- The places that the pieces at some simple tangles join lie below these tangles or at them. -/
theorem mem_or_made (h : Fits L W) {p : Port}
    (hp : p ∈ places (pieces L W) ∨ p ∈ (row L W).map Prod.fst) :
    p ∈ L.map Prod.fst ∨ Made W p := by
  have hc := count_places_pieces h p
  have h1 : 0 < (places (pieces L W)).count p + ((row L W).map Prod.fst).count p :=
    hp.elim (fun h => Nat.add_pos_left (List.count_pos_iff.2 h) _)
      fun h => Nat.add_pos_right _ (List.count_pos_iff.2 h)
  rw [hc] at h1
  by_contra hne
  rw [not_or] at hne
  rw [List.count_eq_zero.2 hne.1, List.count_eq_zero.2 fun h => hne.2 ?_,
    List.count_eq_zero.2 fun h => hne.2 ?_] at h1
  · exact absurd h1 (lt_irrefl 0)
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact hv
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_pair.1 h with rfl | rfl <;> exact List.mem_map_of_mem ha

/-- The sides of the marks at a crossing are places at it. -/
theorem made_of_mem_crossings {j : ℕ} (h : j ∈ crossings W) (i : Bool) :
    Made W (.inl (.over j, i)) ∧ Made W (.inl (.under j, i)) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 ha
  obtain ⟨⟨p, v | x | x | ⟨x, y, o⟩, q⟩, k⟩ := l <;> cases h
  have h1 : ∀ z ∈ [pieceMark o k, pieceMark (!o) k], z ∈ (W.flatMap coloured).map Prod.fst := by
    intro z hz
    rw [List.map_flatMap]
    exact List.mem_flatMap.2 ⟨_, hl, hz⟩
  cases o
  exacts [⟨h1 _ (by simp [pieceMark]), h1 _ (by simp [pieceMark])⟩,
    ⟨h1 _ (by simp [pieceMark]), h1 _ (by simp [pieceMark])⟩]

/-- The sides of the mark at a minimum are places at it. -/
theorem made_of_mem_minima {j : ℕ} (h : j ∈ minima W) (i : Bool) : Made W (.inl (.over j, i)) := by
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 h
  obtain ⟨⟨p, v | x | x | ⟨x, y, o⟩, q⟩, k⟩ := l <;> cases h
  show _ ∈ (W.flatMap coloured).map Prod.fst
  rw [List.map_flatMap]
  exact List.mem_flatMap.2 ⟨_, hl, List.mem_cons_self⟩

/-- **The heights above some simple tangles.** -/
theorem exists_fill {σ : ℕ → Bool} (h : Fits L W) (hG : Flow G σ L W)
    (hσ : ∀ a ∈ signs W, σ a.1 = a.2) (hn : (W.map Prod.snd).Nodup) (hv : (nodes W).Nodup)
    (hL : ∀ a ∈ L, ¬ Made W a.1) (h₀ : Climbs G H a L b) :
    ∃ H', (∀ p, ¬ Made W p → H' p = H p) ∧ Climbs G H' a (row L W) b ∧ Fill G σ H' L W := by
  induction W generalizing L H with
  | nil =>
    refine ⟨H, fun _ _ => rfl, h₀, List.forall_mem_nil _, List.forall_mem_nil _,
      List.forall_mem_nil _, List.forall_mem_nil _, ?_⟩
    rintro (r | i | ⟨v', k⟩ | i) hr <;> cases hr
  | cons l W ih =>
    have hL₁ := fun a ha h => hL a ha (made_cons.2 (Or.inl h))
    have hL₂ := fun a ha h => hL a ha (made_cons.2 (Or.inr h))
    have hd : ∀ p, Made [l] p → ¬ Made W p := fun p => not_made_of_made hn hv
    have hp : ∀ p, p ∈ places (pieces L [l]) ∨ p ∈ (next L l).map Prod.fst → ¬ Made W p :=
      fun p hp => (mem_or_made h.head hp).elim (fun h => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
        exact hL₂ a ha) (hd p)
    have hl : pieces L (l :: W) = pieces L [l] ++ pieces (next L l) W := by simp [pieces]
    have hs : signs (l :: W) = signs [l] ++ signs W := List.filterMap_append (l := [l])
    have hc : crossings (l :: W) = crossings [l] ++ crossings W :=
      (congrArg _ hs).trans List.map_append
    have hm : minima (l :: W) = minima [l] ++ minima W := List.filterMap_append (l := [l])
    have hk : nodes (l :: W) = nodes [l] ++ nodes W := List.filterMap_append (l := [l])
    obtain ⟨g1, g2, g3, g4⟩ := hG
    rw [hl, List.forall_mem_append] at g1
    rw [hc, List.forall_mem_append] at g2
    rw [hk, List.forall_mem_append] at g3
    rw [hm, List.forall_mem_append] at g4
    rw [hk, List.nodup_append] at hv
    rw [hs, List.forall_mem_append] at hσ
    obtain ⟨H₁, h1, h2, h3⟩ := exists_fill_one h.head ⟨g1.1, g2.1, g3.1, g4.1⟩
      hσ.1 hL₁ h₀
    obtain ⟨H₂, h4, h5, h6⟩ := ih h.tail ⟨g1.2, g2.2, g3.2, g4.2⟩
      hσ.2 (List.nodup_cons.1 hn).2 hv.2.1 (fun a ha => hp _ (Or.inr (List.mem_map_of_mem ha))) h2
    refine ⟨H₂, fun p hp => ?_, h5, ⟨?_, ?_, ?_, ?_, fun p hp => ?_⟩⟩
    · rw [made_cons, not_or] at hp
      rw [h4 p hp.2, h1 p hp.1]
    · rw [hl, List.forall_mem_append]
      refine ⟨fun e he => ?_, h6.link⟩
      rw [h4 _ (hp _ (Or.inl (mem_places.2 ⟨e, he, Or.inl rfl⟩))),
        h4 _ (hp _ (Or.inl (mem_places.2 ⟨e, he, Or.inr rfl⟩))), h3.link e he]
    · rw [hc, List.forall_mem_append]
      refine ⟨fun j hj => ?_, h6.crossing⟩
      have := made_of_mem_crossings hj
      simp only [fun i => h4 _ (hd _ (this i).1), fun i => h4 _ (hd _ (this i).2)]
      exact h3.crossing j hj
    · rw [hk, List.forall_mem_append]
      refine ⟨fun v hv => ?_, h6.vertex⟩
      have h7 : ∀ k, H₂ (.inr (.leg v k)) = H₁ (.inr (.leg v k)) := fun k =>
        h4 _ (hd _ (show Made [l] (.inr (.leg v k)) from hv))
      rw [h7, h7, h7]
      exact h3.vertex v hv
    · rw [hm, List.forall_mem_append]
      refine ⟨fun j hj => ?_, h6.minimum⟩
      rw [h4 _ (hd _ (made_of_mem_minima hj _)), h4 _ (hd _ (made_of_mem_minima hj _))]
      exact h3.minimum j hj
    · rcases made_cons.1 hp with hp | hp
      · rw [h4 _ (hd _ hp)]
        exact h3.sub p hp
      · exact h6.sub p hp

end WFoamB.SKTG.Sliced
