import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkRules

/-!
# Pushing marks out of a word

A mark inside a word is free when, whatever other marks are about, it may be traded for marks on
the bottom and the top line. If all marks are free, every marked word over the word is refined by
the bare word with marks below and above it, and so by any isotopic word with those marks.

## Main results

* `Canon.SlicedTangle.Marked.exists_refines_pushed`: all marks may be pushed out when all are free.
* `Canon.SlicedTangle.Marked.free_of_rule_above`, `Canon.SlicedTangle.Marked.free_of_rule_below`
-/

namespace Canon.SlicedTangle.Marked

open CodeValue (Word)

variable {s t u : List (TangleEnd Unit)}

/-- The items of a list of marks. -/
abbrev marks (M : List Mark) : List Item := M.map Item.mark

/-- The items of a word. -/
abbrev slices (w : Word) : List Item := w.map Item.slice

theorem erase_marks : ∀ M : List Mark, erase (marks M) = []
  | [] => rfl
  | _ :: M => erase_marks M

theorem erase_slices : ∀ w : Word, erase (slices w) = w
  | [] => rfl
  | x :: w => congrArg (x :: ·) (erase_slices w)

theorem park_slices : ∀ w : Word, park (slices w) = []
  | [] => rfl
  | _ :: w => park_slices w

theorem sweep_slices : ∀ w : Word, sweep (slices w) = w
  | [] => rfl
  | x :: w => congrArg (x :: ·) (sweep_slices w)

theorem isItemsPath_slices {w : Word} :
    ∀ {s : List (TangleEnd Unit)}, IsPath s w t → IsItemsPath s (slices w) t := by
  induction w with
  | nil => exact fun h => h
  | cons x w ih => exact fun h => ⟨h.1, ih h.2⟩

theorem IsItemsPath.split {A B : List Item} :
    ∀ {s : List (TangleEnd Unit)}, IsItemsPath s (A ++ B) t →
      ∃ u, IsItemsPath s A u ∧ IsItemsPath u B t := by
  induction A with
  | nil => exact fun h => ⟨_, rfl, h⟩
  | cons i A ih =>
    intro s h
    cases i <;>
    · obtain ⟨u, hA, hB⟩ := ih h.2
      exact ⟨u, ⟨h.1, hA⟩, hB⟩

theorem IsItemsPath.line_eq {M : List Mark} (h : IsItemsPath s (marks M) t) : s = t := by
  induction M with
  | nil => exact h
  | cons m M ih => exact ih h.2

/-- Words without marks that are isotopic refine one another. -/
theorem refines_slices {v w : Word} (e : PlainIsotopic s t w v) :
    Refines s t (slices v) (slices w) :=
  .of_plainIsotopic (isItemsPath_slices e.2.1) (isItemsPath_slices e.1)
    (by simp [park_slices]) (by simpa [park_slices, sweep_slices, pairEnds] using e)

/-- The items over two words cut where the words meet. -/
theorem exists_split_erase : ∀ (E : List Item) (v w : Word), erase E = v ++ w →
    ∃ A B : List Item, E = A ++ B ∧ erase A = v ∧ erase B = w
  | E, [], w, h => ⟨[], E, rfl, rfl, by simpa using h⟩
  | [], _ :: _, _, h => by simp [erase] at h
  | .slice x :: E, y :: v, w, h => by
    simp only [erase, List.cons_append, List.cons.injEq] at h
    obtain ⟨A, B, rfl, hA, hB⟩ := exists_split_erase E v w h.2
    exact ⟨.slice x :: A, B, rfl, by simp [erase, hA, h.1], hB⟩
  | .mark m :: E, y :: v, w, h => by
    obtain ⟨A, B, rfl, hA, hB⟩ := exists_split_erase E (y :: v) w h
    exact ⟨.mark m :: A, B, rfl, hA, hB⟩

/-- Before its first slice an item list has marks only. -/
theorem exists_leading_marks : ∀ (E : List Item) (x : Slice Unit (NoCoupon Unit)) (w : Word),
    erase E = x :: w → ∃ M E', E = marks M ++ .slice x :: E' ∧ erase E' = w
  | [], _, _, h => by simp [erase] at h
  | .slice y :: E, x, w, h => by
    simp only [erase, List.cons.injEq] at h
    exact ⟨[], E, by simp [h.1], h.2⟩
  | .mark n :: E, x, w, h => by
    obtain ⟨M, E', rfl, h'⟩ := exists_leading_marks E x w h
    exact ⟨n :: M, E', rfl, h'⟩

theorem isItemsPath_slice (x : Slice Unit (NoCoupon Unit)) :
    IsItemsPath x.src [.slice x] x.tgt :=
  ⟨rfl, rfl⟩

/-- Items without slices are marks. -/
theorem exists_marks : ∀ E : List Item, erase E = [] → ∃ M, E = marks M
  | [], _ => ⟨[], rfl⟩
  | .slice x :: E, h => by simp [erase] at h
  | .mark m :: E, h => by
    obtain ⟨M, rfl⟩ := exists_marks E h
    exact ⟨m :: M, rfl⟩

/-- Two marks on one line commute. -/
theorem refines_swap {m n : Mark} (hm : m.left ++ m.point :: m.right = s)
    (hn : n.left ++ n.point :: n.right = s) :
    Refines s s [.mark m, .mark n] [.mark n, .mark m] := by
  have key : ∀ (l mid r : List (TangleEnd Unit)) (a b : TangleEnd Unit),
      Refines (l ++ (a :: (mid ++ b :: r))) (l ++ (a :: (mid ++ b :: r)))
          [.mark ⟨l, a, mid ++ b :: r⟩, .mark ⟨l ++ a :: mid, b, r⟩]
          [.mark ⟨l ++ a :: mid, b, r⟩, .mark ⟨l, a, mid ++ b :: r⟩] ∧
        Refines (l ++ (a :: (mid ++ b :: r))) (l ++ (a :: (mid ++ b :: r)))
          [.mark ⟨l ++ a :: mid, b, r⟩, .mark ⟨l, a, mid ++ b :: r⟩]
          [.mark ⟨l, a, mid ++ b :: r⟩, .mark ⟨l ++ a :: mid, b, r⟩] := fun l mid r a b => by
    have h := refines_comm_left a (s := mid ++ b :: r) (t := mid ++ b :: r)
      (E := [.mark ⟨mid, b, r⟩]) ⟨rfl, rfl⟩
    constructor
    · simpa [Mark.whisker] using h.1.whisker l []
    · simpa [Mark.whisker] using h.2.whisker l []
  obtain ⟨l, a, r⟩ := m
  obtain ⟨l', b, r'⟩ := n
  subst hm
  rcases List.append_eq_append_iff.1 hn with ⟨mid, rfl, h⟩ | ⟨mid, rfl, h⟩
  · cases mid with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using Refines.refl (E := [Item.mark ⟨l', b, r'⟩, .mark ⟨l', b, r'⟩])
        (s := l' ++ b :: r') (t := l' ++ b :: r') ⟨rfl, rfl, rfl⟩
    | cons c mid =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using (key l' mid r b a).2
  · cases mid with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using Refines.refl (E := [Item.mark ⟨l, a, r⟩, .mark ⟨l, a, r⟩])
        (s := l ++ a :: r) (t := l ++ a :: r) ⟨rfl, rfl, rfl⟩
    | cons c mid =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using (key l mid r' a b).1

/-- A mark may go up or down through marks on its line. -/
theorem refines_through {m : Mark} (hm : m.left ++ m.point :: m.right = s) : ∀ {M : List Mark},
    IsItemsPath s (marks M) s →
      Refines s s (.mark m :: marks M) (marks M ++ [.mark m]) ∧
        Refines s s (marks M ++ [.mark m]) (.mark m :: marks M)
  | [], _ => ⟨.refl ⟨hm, rfl⟩, .refl ⟨hm, rfl⟩⟩
  | n :: M, h => by
    obtain ⟨h₁, h₂⟩ := refines_through hm (M := M) h.2
    have hn : IsItemsPath s [Item.mark n] s := ⟨h.1, rfl⟩
    exact ⟨((refines_swap hm h.1).append_right h.2).trans (h₁.append_left hn),
      (h₂.append_left hn).trans ((refines_swap h.1 hm).append_right h.2)⟩

/-- The mark `m` on the line `u` between the words `A` and `B` is free. -/
def IsFree (s u t : List (TangleEnd Unit)) (A B : Word) (m : Mark) : Prop :=
  m.left ++ m.point :: m.right = u ∧ ∀ A' B' : List Item,
    IsItemsPath s A' u → IsItemsPath u B' t → erase A' = A → erase B' = B →
      ∃ Mb Mt : List Mark, Refines s t (A' ++ .mark m :: B') (marks Mb ++ (A' ++ (B' ++ marks Mt)))

/-- Marks on the bottom line are free. -/
theorem isFree_bottom {m : Mark} (hm : m.left ++ m.point :: m.right = s) (B : Word) :
    IsFree s s t [] B m := by
  refine ⟨hm, fun A' B' hA hB eA _ => ?_⟩
  obtain ⟨M, rfl⟩ := exists_marks A' eA
  exact ⟨[m], [], by simpa using (refines_through hm hA).2.append_right hB⟩

/-- Marks on the top line are free. -/
theorem isFree_top {m : Mark} (hm : m.left ++ m.point :: m.right = t) (A : Word) :
    IsFree s t t A [] m := by
  refine ⟨hm, fun A' B' hA hB _ eB => ?_⟩
  obtain ⟨M, rfl⟩ := exists_marks B' eB
  exact ⟨[], [m], by simpa using (refines_through hm hB).1.append_left hA⟩

/-- Free marks may be traded one after the other. -/
theorem exists_refines_of_free {A B : Word} : ∀ (L : List Mark),
    (∀ m ∈ L, IsFree s u t A B m) → ∀ A' B' : List Item, IsItemsPath s A' u →
      IsItemsPath u B' t → erase A' = A → erase B' = B →
        ∃ Mb Mt : List Mark,
          Refines s t (A' ++ (marks L ++ B')) (marks Mb ++ (A' ++ (B' ++ marks Mt)))
  | [], _, A', B', hA, hB, _, _ => ⟨[], [], by simpa using Refines.refl (hA.append hB)⟩
  | m :: L, hf, A', B', hA, hB, eA, eB => by
    obtain ⟨hm, hfm⟩ := hf m (by simp)
    have hL : ∀ L' : List Mark, (∀ x ∈ L', IsFree s u t A B x) → IsItemsPath u (marks L') u := by
      intro L' h
      induction L' with
      | nil => rfl
      | cons x L' ih => exact ⟨(h x (by simp)).1, ih fun y hy => h y (by simp [hy])⟩
    have hL' := hL L fun x hx => hf x (by simp [hx])
    obtain ⟨Mb, Mt, h₁⟩ := hfm A' (marks L ++ B') hA (hL'.append hB) eA
      (by simp [erase_append, erase_marks, eB])
    obtain ⟨v, pb, ptail⟩ := h₁.2.1.split
    have e := pb.line_eq
    rw [← e] at pb ptail
    obtain ⟨pu, -, prest⟩ := (show IsItemsPath _ (A' ++ _) _ from ptail).split
    have pt : ∃ v, IsItemsPath v (marks Mt) t := by
      obtain ⟨v, -, hv⟩ := prest.split
      exact ⟨v, hv⟩
    obtain ⟨v, hv⟩ := pt
    have e' := hv.line_eq
    rw [e'] at hv
    obtain ⟨Mb', Mt', h₂⟩ := exists_refines_of_free L (fun x hx => hf x (by simp [hx]))
      (marks Mb ++ A') (B' ++ marks Mt) (pb.append hA) (hB.append hv)
      (by simp [erase_append, erase_marks, eA]) (by simp [erase_append, erase_marks, eB])
    refine ⟨Mb' ++ Mb, Mt ++ Mt', ?_⟩
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- A mark is free when the slice above it trades it for free marks. -/
theorem free_of_rule_above {A B : Word} {x : Slice Unit (NoCoupon Unit)} {m : Mark}
    {L U : List Mark} (h : Refines x.src x.tgt [.mark m, .slice x]
      (marks L ++ .slice x :: marks U))
    (hL : ∀ n ∈ L, IsFree s x.src t A (x :: B) n)
    (hU : ∀ n ∈ U, IsFree s x.tgt t (A ++ [x]) B n) : IsFree s x.src t A (x :: B) m := by
  have hm := h.1.1
  refine ⟨hm, fun A' B' hA hB eA eB => ?_⟩
  obtain ⟨M, B₂, rfl, eB₂⟩ := exists_leading_marks B' x B eB
  obtain ⟨v, hN, hB₁⟩ := hB.split
  obtain rfl := hN.line_eq
  obtain ⟨pL, pU⟩ : IsItemsPath x.src (marks L) x.src ∧ IsItemsPath x.tgt (marks U) x.tgt := by
    obtain ⟨v, h₁, h₂⟩ := h.2.1.split
    obtain rfl := h₁.line_eq
    exact ⟨h₁, h₂.2⟩
  have pre : IsItemsPath s (A' ++ marks M ++ marks L) x.src := (hA.append hN).append pL
  obtain ⟨Mb, Mt, h₁⟩ := exists_refines_of_free U hU (A' ++ marks M ++ marks L ++ [.slice x]) B₂
    (pre.append (isItemsPath_slice x)) hB₁.2
    (by simp [erase_append, erase_marks, eA, erase]) eB₂
  obtain ⟨v, pb, ptail⟩ := h₁.2.1.split
  obtain rfl := pb.line_eq
  obtain ⟨v, -, hv⟩ := ptail.split
  obtain ⟨v', -, hv'⟩ := hv.split
  obtain rfl := hv'.line_eq
  obtain ⟨Mb', Mt', h₂⟩ := exists_refines_of_free L hL (marks Mb ++ A' ++ marks M)
    (.slice x :: (B₂ ++ marks Mt)) ((pb.append hA).append hN) ⟨rfl, hB₁.2.append hv'⟩
    (by simp [erase_append, erase_marks, eA])
    (by simp [erase, erase_append, erase_marks, eB₂])
  refine ⟨Mb' ++ Mb, Mt ++ Mt', ?_⟩
  have h₃ := ((refines_through hm hN).1.append_right (F := .slice x :: B₂) (u := _)
    ⟨rfl, hB₁.2⟩).append_left hA
  have h₄ := h.replace (hA.append hN) hB₁.2
  simp only [List.map_append, List.append_assoc, List.cons_append,
    List.nil_append] at h₁ h₂ h₃ h₄ ⊢
  exact h₃.trans (h₄.trans (h₁.trans h₂))

/-- A mark is free when the slice below it trades it for free marks. -/
theorem free_of_rule_below {A B : Word} {x : Slice Unit (NoCoupon Unit)} {m : Mark}
    {L U : List Mark} (h : Refines x.src x.tgt [.slice x, .mark m]
      (marks L ++ .slice x :: marks U))
    (hL : ∀ n ∈ L, IsFree s x.src t A (x :: B) n)
    (hU : ∀ n ∈ U, IsFree s x.tgt t (A ++ [x]) B n) : IsFree s x.tgt t (A ++ [x]) B m := by
  have hm := h.1.2.1
  refine ⟨hm, fun A' B' hA hB eA eB => ?_⟩
  obtain ⟨A₀, A₁, rfl, eA₀, eA₁⟩ := exists_split_erase A' A [x] eA
  obtain ⟨v, hA₀, hA₁⟩ := hA.split
  obtain ⟨N, A₂, rfl, eA₂⟩ := exists_leading_marks A₁ x [] eA₁
  obtain ⟨M, rfl⟩ := exists_marks A₂ eA₂
  obtain ⟨w, hN, hxM⟩ := hA₁.split
  obtain rfl := hN.line_eq
  obtain ⟨hsrc, hM⟩ := hxM
  subst hsrc
  obtain ⟨pL, pU⟩ : IsItemsPath x.src (marks L) x.src ∧ IsItemsPath x.tgt (marks U) x.tgt := by
    obtain ⟨v, h₁, h₂⟩ := h.2.1.split
    obtain rfl := h₁.line_eq
    exact ⟨h₁, h₂.2⟩
  have pre : IsItemsPath s (A₀ ++ marks N ++ marks L) x.src := (hA₀.append hN).append pL
  obtain ⟨Mb, Mt, h₁⟩ := exists_refines_of_free U hU (A₀ ++ marks N ++ marks L ++ [.slice x])
    (marks M ++ B') (pre.append (isItemsPath_slice x)) (hM.append hB)
    (by simp [erase_append, erase_marks, eA₀, erase]) (by simp [erase_append, erase_marks, eB])
  obtain ⟨v, pb, ptail⟩ := h₁.2.1.split
  obtain rfl := pb.line_eq
  obtain ⟨v, -, hv⟩ := ptail.split
  obtain ⟨v', -, hv'⟩ := hv.split
  obtain rfl := hv'.line_eq
  obtain ⟨Mb', Mt', h₂⟩ := exists_refines_of_free L hL (marks Mb ++ A₀ ++ marks N)
    (.slice x :: (marks M ++ B' ++ marks Mt)) ((pb.append hA₀).append hN)
    ⟨rfl, (hM.append hB).append hv'⟩
    (by simp [erase_append, erase_marks, eA₀])
    (by simp [erase, erase_append, erase_marks, eB])
  refine ⟨Mb' ++ Mb, Mt ++ Mt', ?_⟩
  have h₃ := ((refines_through hm hM).2.replace ((hA₀.append hN).append (isItemsPath_slice x)) hB)
  have h₄ := h.replace (hA₀.append hN) (hM.append hB)
  simp only [List.map_append, List.append_assoc, List.cons_append,
    List.nil_append] at h₁ h₂ h₃ h₄ ⊢
  exact h₃.trans (h₄.trans (h₁.trans h₂))

/-- When all marks inside a word are free, all may be pushed out. -/
theorem exists_refines_pushed {w : Word}
    (hfree : ∀ (u : List (TangleEnd Unit)) (A B : Word) (m : Mark), w = A ++ B → IsPath s A u →
      IsPath u B t → m.left ++ m.point :: m.right = u → IsFree s u t A B m) :
    ∀ (E : List Item) (A : Word) {u : List (TangleEnd Unit)}, w = A ++ erase E → IsPath s A u →
      IsItemsPath u E t →
        ∃ Mb Mt : List Mark, Refines s t (slices A ++ E) (marks Mb ++ (slices w ++ marks Mt))
  | [], A, u, h, hA, hE => ⟨[], [], by
      obtain rfl : u = t := hE
      obtain rfl : w = A := by simpa [erase] using h
      simpa using Refines.refl (isItemsPath_slices hA)⟩
  | .slice x :: E, A, u, h, hA, hE => by
    obtain ⟨Mb, Mt, hr⟩ := exists_refines_pushed hfree E (A ++ [x]) (u := x.tgt)
      (by simpa [erase] using h) (hA.append ⟨hE.1, rfl⟩) hE.2
    exact ⟨Mb, Mt, by simpa using hr⟩
  | .mark m :: E, A, u, h, hA, hE => by
    obtain ⟨Mb, Mt, hr⟩ := (hfree u A (erase E) m h hA hE.2.isPath_erase hE.1).2 (slices A) E
      (isItemsPath_slices hA) hE.2 (erase_slices A) rfl
    obtain ⟨Mb', Mt', hr'⟩ := exists_refines_pushed hfree E A h hA hE.2
    obtain ⟨v, pb, ptail⟩ := hr.2.1.split
    have e := pb.line_eq
    rw [← e] at pb ptail
    obtain ⟨v, -, hv⟩ := ptail.split
    obtain ⟨v', -, hv'⟩ := hv.split
    have e' := hv'.line_eq
    rw [e'] at hv'
    refine ⟨Mb ++ Mb', Mt' ++ Mt, ?_⟩
    have hr₂ := hr'.replace pb hv'
    simp only [List.map_append, List.append_assoc] at hr hr₂ ⊢
    exact hr.trans hr₂

end Canon.SlicedTangle.Marked
