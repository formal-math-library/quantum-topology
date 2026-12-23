/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic

/-!
# Itineraries of pieces joined at their ends

Finitely many pieces, each with two ends, some of whose ends are mated in pairs, fall into chains:
walks, which begin and end at an end without a mate, and cycles.

A *directed piece* is a pair `(p, d)` of a piece and a direction; it stands for the piece `p` run
through from its first end (`d = false`) or from its second end (`d = true`), and also for the end
at which this run begins.  The end at which it stops is `Skein.EndGluing.flip (p, d) = (p, !d)`.

## Main result

* `Skein.EndGluing.exists_itinerary`: the walks and the cycles.

## Proof

By induction on the number of mated ends.  If a pair of mated ends is set free, the pieces fall
into walks and cycles by induction (`Skein.EndGluing.exists_isItinerary`, with the walks and cycles
as lists of directed pieces).  The two ends set free are outer ends of walks.  If these are two
walks, they are joined into one, after reversing them where needed
(`Skein.EndGluing.retrace`); if it is one walk, it closes up into a cycle.
-/

namespace Skein

namespace EndGluing

variable {P : Type*}

/-- The other end of a piece; the same piece run through the other way. -/
def flip (h : P × Bool) : P × Bool := (h.1, !h.2)

/-- Flipping a directed piece twice gives it back. -/
@[simp]
theorem flip_flip (h : P × Bool) : flip (flip h) = h := by
  simp [flip]

/-- A directed piece and its flip have the same piece. -/
@[simp]
theorem flip_fst (h : P × Bool) : (flip h).1 = h.1 := rfl

/-- The flip of a directed piece has the opposite direction. -/
@[simp]
theorem flip_snd (h : P × Bool) : (flip h).2 = !h.2 := rfl

/-- A directed piece differs from its flip. -/
theorem flip_ne (h : P × Bool) : flip h ≠ h := by
  intro e
  have := congrArg Prod.snd e
  simp [flip] at this

/-- Two directed pieces with the same piece are equal or each other's flip. -/
theorem eq_or_eq_flip_of_fst_eq {a b : P × Bool} (h : a.1 = b.1) : a = b ∨ a = flip b := by
  obtain ⟨p, d⟩ := a
  obtain ⟨q, e⟩ := b
  obtain rfl : p = q := h
  cases d <;> cases e <;> simp [flip]

/-! ### Lists of directed pieces -/

/-- A list of directed pieces run through the other way: in the reverse order, each piece
flipped. -/
def retrace (l : List (P × Bool)) : List (P × Bool) := l.reverse.map flip

/-- Retracing a list of directed pieces twice gives it back. -/
@[simp]
theorem retrace_retrace (l : List (P × Bool)) : retrace (retrace l) = l := by
  simp [retrace, List.map_reverse, Function.comp_def]

/-- A directed piece belongs to the retraced list exactly when its flip belongs to the list. -/
theorem mem_retrace {l : List (P × Bool)} {a : P × Bool} : a ∈ retrace l ↔ flip a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    simpa using hb
  · intro h
    exact List.mem_map.2 ⟨flip a, by simpa using h, by simp⟩

/-- Retracing a non-empty list gives a non-empty list. -/
theorem retrace_ne_nil {l : List (P × Bool)} (h : l ≠ []) : retrace l ≠ [] := by
  simpa [retrace] using h

/-- The pieces of the retraced list are the pieces of the list in the reverse order. -/
theorem map_fst_retrace (l : List (P × Bool)) :
    (retrace l).map Prod.fst = (l.map Prod.fst).reverse := by
  simp [retrace, List.map_reverse, Function.comp_def]

/-- The pieces of the retraced list are the pieces of the list, up to their order. -/
theorem map_fst_retrace_perm (l : List (P × Bool)) :
    ((retrace l).map Prod.fst).Perm (l.map Prod.fst) := by
  rw [map_fst_retrace]
  exact List.reverse_perm _

/-- The retraced list begins with the flip of the last directed piece of the list. -/
theorem head?_retrace (l : List (P × Bool)) : (retrace l).head? = l.getLast?.map flip := by
  simp [retrace]

/-- The retraced list ends with the flip of the first directed piece of the list. -/
theorem getLast?_retrace (l : List (P × Bool)) : (retrace l).getLast? = l.head?.map flip := by
  simp [retrace]

/-- In a chain, every entry but the first comes after some entry. -/
theorem exists_rel_of_mem_tail {α : Type*} {R : α → α → Prop} :
    ∀ {b : α} {t : List α}, List.IsChain R (b :: t) → ∀ {a : α}, a ∈ t → ∃ c, R c a
  | _, [], _, _, ha => absurd ha (List.not_mem_nil)
  | b, b' :: t', h, a, ha => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, h.1⟩
    · exact exists_rel_of_mem_tail h.2 ha

/-- In a list of directed pieces that runs through no piece twice, a directed piece with the
piece of the first entry is the first entry. -/
theorem eq_of_head?_eq_of_fst_eq {l : List (P × Bool)} (hnd : (l.map Prod.fst).Nodup)
    {h z : P × Bool} (hh : l.head? = some h) (hz : z ∈ l) (e : z.1 = h.1) : z = h := by
  cases l with
  | nil => simp at hz
  | cons b t =>
    obtain rfl : b = h := by simpa using hh
    rcases List.mem_cons.1 hz with rfl | hz
    · rfl
    · rw [List.map_cons, List.nodup_cons] at hnd
      exact absurd (List.mem_map.2 ⟨z, hz, e⟩) hnd.1

/-! ### Walks and cycles as lists -/

variable (mate : P × Bool → Option (P × Bool))

/-- A walk: a non-empty list of directed pieces, each stopping at the end that is mated with the
end at which the next one begins, whose two outer ends are free. -/
def IsWalk (l : List (P × Bool)) : Prop :=
  l ≠ [] ∧ l.IsChain (fun a b => mate (flip a) = some b) ∧ (∀ a ∈ l.head?, mate a = none) ∧
    ∀ a ∈ l.getLast?, mate (flip a) = none

/-- A cycle: a non-empty list of directed pieces, each stopping at the end that is mated with
the end at which the next one begins, the last one with the end at which the first one
begins. -/
def IsCycle (l : List (P × Bool)) : Prop :=
  l ≠ [] ∧ l.IsChain (fun a b => mate (flip a) = some b) ∧
    ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, mate (flip a) = some b

variable {mate}

/-- If the mating is symmetric and, in a list of directed pieces, the other end of each one is mated
with the next, then the same holds for the retraced list. -/
theorem isChain_retrace (hsymm : ∀ h h', mate h = some h' → mate h' = some h)
    {l : List (P × Bool)} (hc : l.IsChain (fun a b => mate (flip a) = some b)) :
    (retrace l).IsChain (fun a b => mate (flip a) = some b) := by
  unfold retrace
  rw [List.isChain_map, List.isChain_reverse]
  exact hc.imp fun a b hab => by simpa using hsymm _ _ hab

/-- A walk run through the other way is a walk. -/
theorem isWalk_retrace (hsymm : ∀ h h', mate h = some h' → mate h' = some h)
    {l : List (P × Bool)} (h : IsWalk mate l) : IsWalk mate (retrace l) := by
  obtain ⟨hne, hc, hh, hl⟩ := h
  refine ⟨retrace_ne_nil hne, isChain_retrace hsymm hc, ?_, ?_⟩
  · intro a ha
    rw [head?_retrace] at ha
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 ha
    exact hl b hb
  · intro a ha
    rw [getLast?_retrace] at ha
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.1 ha
    simpa using hh b hb

/-- A cycle run through the other way is a cycle. -/
theorem isCycle_retrace (hsymm : ∀ h h', mate h = some h' → mate h' = some h)
    {l : List (P × Bool)} (h : IsCycle mate l) : IsCycle mate (retrace l) := by
  obtain ⟨hne, hc, hcl⟩ := h
  refine ⟨retrace_ne_nil hne, isChain_retrace hsymm hc, ?_⟩
  intro a ha b hb
  rw [getLast?_retrace] at ha
  rw [head?_retrace] at hb
  obtain ⟨a', ha', rfl⟩ := Option.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Option.mem_map.1 hb
  simpa using hsymm _ _ (hcl b' hb' a' ha')

/-- A free end of a piece of a walk at which a directed piece of the walk begins is the end at
which the walk begins. -/
theorem IsWalk.head?_eq_of_mem (hsymm : ∀ h h', mate h = some h' → mate h' = some h)
    {l : List (P × Bool)} (h : IsWalk mate l) {a : P × Bool} (ha : a ∈ l)
    (hfree : mate a = none) : l.head? = some a := by
  obtain ⟨-, hc, -, -⟩ := h
  cases l with
  | nil => simp at ha
  | cons b t =>
    rcases List.mem_cons.1 ha with rfl | ha
    · rfl
    · obtain ⟨c, hca⟩ := exists_rel_of_mem_tail hc ha
      rw [hsymm _ _ hca] at hfree
      exact absurd hfree (by simp)

/-- A free end of a piece of a walk is the end at which the walk begins, or at which the walk
run through the other way begins. -/
theorem IsWalk.exists_head?_eq (hsymm : ∀ h h', mate h = some h' → mate h' = some h)
    {l : List (P × Bool)} (h : IsWalk mate l) {a : P × Bool} (ha : a.1 ∈ l.map Prod.fst)
    (hfree : mate a = none) :
    ∃ l', (l' = l ∨ l' = retrace l) ∧ IsWalk mate l' ∧ l'.head? = some a := by
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 ha
  rcases eq_or_eq_flip_of_fst_eq hba with rfl | rfl
  · exact ⟨l, Or.inl rfl, h, h.head?_eq_of_mem hsymm hb hfree⟩
  · exact ⟨retrace l, Or.inr rfl, isWalk_retrace hsymm h,
      (isWalk_retrace hsymm h).head?_eq_of_mem hsymm (mem_retrace.2 hb) hfree⟩

/-- Both ends of every piece of a cycle are mated. -/
theorem IsCycle.ne_none_of_mem (hsymm : ∀ h h', mate h = some h' → mate h' = some h)
    {l : List (P × Bool)} (h : IsCycle mate l) {a : P × Bool} (ha : a.1 ∈ l.map Prod.fst) :
    mate a ≠ none := by
  have key : ∀ {l : List (P × Bool)}, IsCycle mate l → ∀ {b : P × Bool}, b ∈ l →
      mate b ≠ none := by
    intro l h b hb
    obtain ⟨-, hc, hcl⟩ := h
    cases l with
    | nil => simp at hb
    | cons b₀ t =>
      rcases List.mem_cons.1 hb with rfl | hb
      · obtain ⟨z, hz⟩ : ∃ z, (b :: t).getLast? = some z :=
          ⟨(b :: t).getLast (by simp), List.getLast?_eq_some_getLast (by simp)⟩
        rw [hsymm _ _ (hcl z hz b rfl)]
        simp
      · obtain ⟨c, hcb⟩ := exists_rel_of_mem_tail hc hb
        rw [hsymm _ _ hcb]
        simp
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 ha
  rcases eq_or_eq_flip_of_fst_eq hba with rfl | rfl
  · exact key h hb
  · exact key (isCycle_retrace hsymm h) (mem_retrace.2 hb)

/-- A walk for one mating is a walk for every mating that agrees with it at the ends of the
pieces of the walk. -/
theorem IsWalk.congr {mate' : P × Bool → Option (P × Bool)} {l : List (P × Bool)}
    (h : IsWalk mate' l) (hag : ∀ x : P × Bool, x.1 ∈ l.map Prod.fst → mate x = mate' x) :
    IsWalk mate l := by
  obtain ⟨hne, hc, hh, hl⟩ := h
  have hmem : ∀ a ∈ l, mate (flip a) = mate' (flip a) ∧ mate a = mate' a := fun a ha =>
    ⟨hag _ (List.mem_map.2 ⟨a, ha, rfl⟩), hag _ (List.mem_map.2 ⟨a, ha, rfl⟩)⟩
  refine ⟨hne, hc.imp_of_mem_imp fun a b ha _ hab => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [(hmem a ha).1]; exact hab
  · rw [(hmem a (List.mem_of_mem_head? ha)).2]; exact hh a ha
  · rw [(hmem a (List.mem_of_mem_getLast? ha)).1]; exact hl a ha

/-- A cycle for one mating is a cycle for every mating that agrees with it at the ends of the
pieces of the cycle. -/
theorem IsCycle.congr {mate' : P × Bool → Option (P × Bool)} {l : List (P × Bool)}
    (h : IsCycle mate' l) (hag : ∀ x : P × Bool, x.1 ∈ l.map Prod.fst → mate x = mate' x) :
    IsCycle mate l := by
  obtain ⟨hne, hc, hcl⟩ := h
  have hmem : ∀ a ∈ l, mate (flip a) = mate' (flip a) := fun a ha =>
    hag _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨hne, hc.imp_of_mem_imp fun a b ha _ hab => ?_, fun a ha b hb => ?_⟩
  · rw [hmem a ha]; exact hab
  · rw [hmem a (List.mem_of_mem_getLast? ha)]; exact hcl a ha b hb

/-! ### Itineraries as lists of lists -/

/-- The pieces of the walks `W` and of the cycles `C`, in the order in which they are listed. -/
def pieces (W C : List (List (P × Bool))) : List P := (W.flatten ++ C.flatten).map Prod.fst

/-- A walk put in front of the walks puts its pieces in front of the pieces. -/
theorem pieces_cons_left (l : List (P × Bool)) (W C : List (List (P × Bool))) :
    pieces (l :: W) C = l.map Prod.fst ++ pieces W C := by
  simp [pieces]

/-- A cycle put in front of the cycles adds its pieces to the pieces, up to their order. -/
theorem pieces_cons_right_perm (l : List (P × Bool)) (W C : List (List (P × Bool))) :
    (pieces W (l :: C)).Perm (l.map Prod.fst ++ pieces W C) := by
  simp only [pieces, List.flatten_cons, List.map_append]
  exact List.perm_append_comm_assoc _ _ _

/-- Two lists of walks that agree up to order have, with the same cycles, the same pieces up to
order. -/
theorem pieces_perm {W W' : List (List (P × Bool))} (h : W.Perm W') (C : List (List (P × Bool))) :
    (pieces W C).Perm (pieces W' C) :=
  (h.flatten.append_right _).map _

/-- A piece of one of the walks is one of the pieces. -/
theorem mem_pieces_left {W C : List (List (P × Bool))} {l : List (P × Bool)} (hl : l ∈ W) {p : P}
    (hp : p ∈ l.map Prod.fst) : p ∈ pieces W C := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  exact List.mem_map.2 ⟨b, List.mem_append_left _ (List.mem_flatten.2 ⟨l, hl, hb⟩), rfl⟩

/-- A piece of one of the cycles is one of the pieces. -/
theorem mem_pieces_right {W C : List (List (P × Bool))} {l : List (P × Bool)} (hl : l ∈ C) {p : P}
    (hp : p ∈ l.map Prod.fst) : p ∈ pieces W C := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  exact List.mem_map.2 ⟨b, List.mem_append_right _ (List.mem_flatten.2 ⟨l, hl, hb⟩), rfl⟩

/-- The walks that consist each of one piece of the list `L`, with no cycles, have the list `L` as
their pieces. -/
theorem pieces_map_singleton (L : List P) : pieces (L.map fun p => [(p, false)]) [] = L := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.map_cons, pieces_cons_left, ih]; rfl

/-- A list that contains `a` is, up to order, `a` followed by some list. -/
theorem exists_perm_cons_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s ++ t, List.perm_middle⟩

variable (mate) in
/-- The walks `W` and the cycles `C` run through every piece exactly once. -/
def IsItinerary (W C : List (List (P × Bool))) : Prop :=
  (∀ l ∈ W, IsWalk mate l) ∧ (∀ l ∈ C, IsCycle mate l) ∧ (pieces W C).Nodup ∧
    ∀ p, p ∈ pieces W C

/-- **Walks and cycles, as lists.**  Finitely many pieces whose ends are mated in pairs by a
symmetric map without fixed points fall into walks and cycles. -/
theorem exists_isItinerary [Finite P] (mate : P × Bool → Option (P × Bool))
    (hsymm : ∀ h h', mate h = some h' → mate h' = some h) (hirr : ∀ h, mate h ≠ some h) :
    ∃ W C, IsItinerary mate W C := by
  classical
  induction hn : Set.ncard {h | mate h ≠ none} using Nat.strong_induction_on generalizing mate with
  | _ n ih =>
  by_cases hfree : ∀ h, mate h = none
  · -- no end is mated: every piece is a walk
    have := Fintype.ofFinite P
    refine ⟨(Finset.univ : Finset P).toList.map fun p => [(p, false)], [], ?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hl
      exact ⟨by simp, by simp, fun a _ => hfree a, fun a _ => hfree _⟩
    · intro l hl
      simp at hl
    · rw [pieces_map_singleton]
      exact Finset.nodup_toList _
    · intro p
      rw [pieces_map_singleton]
      simp
  · -- set one mated pair of ends free
    push Not at hfree
    obtain ⟨h, hh⟩ := hfree
    obtain ⟨h', hm⟩ := Option.ne_none_iff_exists'.1 hh
    have hm' := hsymm _ _ hm
    have hne : h ≠ h' := fun e => hirr h (by rw [hm, e])
    set mate' : P × Bool → Option (P × Bool) :=
      fun x => if x = h ∨ x = h' then none else mate x with hmate'
    have F1 : mate' h = none := by simp [hmate']
    have F1' : mate' h' = none := by simp [hmate']
    have F0 : ∀ x, x ≠ h → x ≠ h' → mate x = mate' x := by
      intro x hx hx'
      simp [hmate', hx, hx']
    have F2 : ∀ x : P × Bool, x.1 ≠ h.1 → x.1 ≠ h'.1 → mate x = mate' x := fun x hx hx' =>
      F0 x (fun e => hx (by rw [e])) (fun e => hx' (by rw [e]))
    have F3 : ∀ x y, mate' x = some y → mate x = some y := by
      intro x y hxy
      by_cases hx : x = h ∨ x = h'
      · simp [hmate', hx] at hxy
      · simpa [hmate', hx] using hxy
    have hsymm' : ∀ x y, mate' x = some y → mate' y = some x := by
      intro x y hxy
      have hx : ¬ (x = h ∨ x = h') := by
        intro hx
        simp [hmate', hx] at hxy
      have hyx := hsymm _ _ (F3 x y hxy)
      have hy : ¬ (y = h ∨ y = h') := by
        rintro (rfl | rfl)
        · rw [hm] at hyx
          exact hx (Or.inr (Option.some.inj hyx).symm)
        · rw [hm'] at hyx
          exact hx (Or.inl (Option.some.inj hyx).symm)
      simpa [hmate', hy] using hyx
    have hirr' : ∀ x, mate' x ≠ some x := fun x hx => hirr x (F3 x x hx)
    have hlt : Set.ncard {x | mate' x ≠ none} < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx
        simp only [Set.mem_ofPred_eq]
        rw [F3 x y hy]
        simp
      · exact hsub hh F1
    obtain ⟨W, C, hW, hC, hnd, hcov⟩ := ih _ hlt mate' hsymm' hirr' rfl
    -- the two ends set free are ends of pieces of walks
    have hwalk : ∀ a : P × Bool, mate' a = none → ∃ l ∈ W, a.1 ∈ l.map Prod.fst := by
      intro a ha
      have hp := hcov a.1
      rw [pieces, List.map_append, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨b, hb, hba⟩ := List.mem_map.1 hp
        obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
        exact ⟨l, hl, List.mem_map.2 ⟨b, hbl, hba⟩⟩
      · obtain ⟨b, hb, hba⟩ := List.mem_map.1 hp
        obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
        exact absurd ha ((hC l hl).ne_none_of_mem hsymm' (List.mem_map.2 ⟨b, hbl, hba⟩))
    obtain ⟨la, hla, hpa⟩ := hwalk h F1
    obtain ⟨lb, hlb, hpb⟩ := hwalk h' F1'
    obtain ⟨A, hA, hAw, hAh⟩ := (hW la hla).exists_head?_eq hsymm' hpa F1
    obtain ⟨B, hB, hBw, hBh⟩ := (hW lb hlb).exists_head?_eq hsymm' hpb F1'
    have hAp : (A.map Prod.fst).Perm (la.map Prod.fst) := by
      rcases hA with rfl | rfl
      · exact List.Perm.refl _
      · exact map_fst_retrace_perm _
    have hBp : (B.map Prod.fst).Perm (lb.map Prod.fst) := by
      rcases hB with rfl | rfl
      · exact List.Perm.refl _
      · exact map_fst_retrace_perm _
    obtain ⟨W₁, hW₁⟩ := exists_perm_cons_of_mem hla
    have hp₁ : (pieces W C).Perm (la.map Prod.fst ++ pieces W₁ C) := by
      rw [← pieces_cons_left]
      exact pieces_perm hW₁ C
    by_cases hab : la = lb
    · -- one walk: it closes up
      subst hab
      have hBA : B = A ∨ B = retrace A := by
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp
      have hlast : A.getLast? = some (flip h') := by
        rcases hBA with rfl | rfl
        · rw [hAh] at hBh
          exact absurd (Option.some.inj hBh) hne
        · rw [head?_retrace] at hBh
          obtain ⟨z, hz, hzh⟩ := Option.map_eq_some_iff.1 hBh
          rw [hz, ← hzh, flip_flip]
      have hAc : IsCycle mate A := by
        refine ⟨hAw.1, hAw.2.1.imp fun a b hab => F3 _ _ hab, ?_⟩
        intro a ha b hb
        rw [hlast] at ha
        rw [hAh] at hb
        obtain rfl : flip h' = a := by simpa using ha
        obtain rfl : h = b := by simpa using hb
        simpa using hm'
      have hnd' := hp₁.nodup_iff.1 hnd
      rw [List.nodup_append] at hnd'
      have hrest : ∀ x : P × Bool, x.1 ∈ pieces W₁ C → mate x = mate' x := fun x hx =>
        F2 x (fun e => hnd'.2.2 _ hpa _ hx e.symm) (fun e => hnd'.2.2 _ hpb _ hx e.symm)
      have hperm : (pieces W₁ (A :: C)).Perm (pieces W C) :=
        (pieces_cons_right_perm A W₁ C).trans ((hAp.append_right _).trans hp₁.symm)
      refine ⟨W₁, A :: C, fun l hl => ?_, fun l hl => ?_, hperm.nodup_iff.2 hnd,
        fun p => hperm.mem_iff.2 (hcov p)⟩
      · exact (hW l (hW₁.mem_iff.2 (List.mem_cons_of_mem _ hl))).congr fun x hx =>
          hrest x (mem_pieces_left hl hx)
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact hAc
        · exact (hC l hl).congr fun x hx => hrest x (mem_pieces_right hl hx)
    · -- two walks: they are joined
      have hlb₁ : lb ∈ W₁ := by
        rcases List.mem_cons.1 (hW₁.mem_iff.1 hlb) with e | h
        · exact absurd e.symm hab
        · exact h
      obtain ⟨W₂, hW₂⟩ := exists_perm_cons_of_mem hlb₁
      have hp₂ : (pieces W₁ C).Perm (lb.map Prod.fst ++ pieces W₂ C) := by
        rw [← pieces_cons_left]
        exact pieces_perm hW₂ C
      have hp : (pieces W C).Perm (la.map Prod.fst ++ (lb.map Prod.fst ++ pieces W₂ C)) :=
        hp₁.trans (hp₂.append_left _)
      have hnd' := hp.nodup_iff.1 hnd
      rw [List.nodup_append, List.nodup_append] at hnd'
      obtain ⟨hnda, ⟨hndb, -, hdb⟩, hda⟩ := hnd'
      have hrest : ∀ x : P × Bool, x.1 ∈ pieces W₂ C → mate x = mate' x := fun x hx =>
        F2 x (fun e => hda _ hpa _ (List.mem_append_right _ hx) e.symm)
          (fun e => hdb _ hpb _ hx e.symm)
      have hJ : IsWalk mate (retrace A ++ B) := by
        refine ⟨by simp [hBw.1], ?_, ?_, ?_⟩
        · rw [List.isChain_append]
          refine ⟨(isChain_retrace hsymm' hAw.2.1).imp fun a b hab => F3 _ _ hab,
            hBw.2.1.imp fun a b hab => F3 _ _ hab, ?_⟩
          intro x hx y hy
          rw [getLast?_retrace, hAh] at hx
          rw [hBh] at hy
          obtain rfl : flip h = x := by simpa using hx
          obtain rfl : h' = y := by simpa using hy
          simpa using hm
        · intro a ha
          rw [List.head?_append_of_ne_nil _ (retrace_ne_nil hAw.1), head?_retrace] at ha
          obtain ⟨z, hz, rfl⟩ := Option.mem_map.1 ha
          have hzA : z ∈ A := List.mem_of_mem_getLast? hz
          have hz1 : z.1 ∈ la.map Prod.fst := hAp.mem_iff.1 (List.mem_map.2 ⟨z, hzA, rfl⟩)
          have hne1 : flip z ≠ h := by
            intro e
            have hz' : z = h :=
              eq_of_head?_eq_of_fst_eq (hAp.nodup_iff.2 hnda) hAh hzA (by rw [← e]; rfl)
            rw [hz'] at e
            exact flip_ne h e
          have hne2 : flip z ≠ h' := fun e =>
            hda _ hz1 _ (List.mem_append_left _ hpb) (by rw [← e]; rfl)
          rw [F0 _ hne1 hne2]
          exact hAw.2.2.2 z hz
        · intro a ha
          rw [List.getLast?_append_of_ne_nil _ hBw.1] at ha
          have haB : a ∈ B := List.mem_of_mem_getLast? ha
          have ha1 : a.1 ∈ lb.map Prod.fst := hBp.mem_iff.1 (List.mem_map.2 ⟨a, haB, rfl⟩)
          have hne1 : flip a ≠ h := fun e =>
            hda _ hpa _ (List.mem_append_left _ ha1) (by rw [← e]; rfl)
          have hne2 : flip a ≠ h' := by
            intro e
            have ha' : a = h' :=
              eq_of_head?_eq_of_fst_eq (hBp.nodup_iff.2 hndb) hBh haB (by rw [← e]; rfl)
            rw [ha'] at e
            exact flip_ne h' e
          rw [F0 _ hne1 hne2]
          exact hBw.2.2.2 a ha
      have hperm : (pieces ((retrace A ++ B) :: W₂) C).Perm (pieces W C) := by
        rw [pieces_cons_left, List.map_append, List.append_assoc]
        exact (((map_fst_retrace_perm A).trans hAp).append
          (hBp.append_right _)).trans hp.symm
      refine ⟨(retrace A ++ B) :: W₂, C, fun l hl => ?_, fun l hl => ?_, hperm.nodup_iff.2 hnd,
        fun p => hperm.mem_iff.2 (hcov p)⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact hJ
        · exact (hW l (hW₁.mem_iff.2 (List.mem_cons_of_mem _
            (hW₂.mem_iff.2 (List.mem_cons_of_mem _ hl))))).congr fun x hx =>
              hrest x (mem_pieces_left hl hx)
      · exact (hC l hl).congr fun x hx => hrest x (mem_pieces_right hl hx)

/-! ### From lists to indexed families -/

/-- The head of a non-empty list is its entry at the index `0`. -/
theorem head?_eq_some_getD {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.head? = some (l.getD 0 d) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- The last entry of a non-empty list is its entry at the index `l.length - 1`. -/
theorem getLast?_eq_some_getD {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLast? = some (l.getD (l.length - 1) d) := by
  have hlt : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_iff.2 h) Nat.one_pos
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem _ _ hlt, List.getElem?_eq_getElem hlt]

/-- In a chain for the relation `R`, every entry is related to the next one. -/
theorem rel_getD_of_isChain {α : Type*} {R : α → α → Prop} {l : List α} (hc : l.IsChain R) (d : α)
    {k : ℕ} (hk : k + 1 < l.length) : R (l.getD k d) (l.getD (k + 1) d) := by
  rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk), List.getD_eq_getElem _ _ hk]
  exact hc.getElem k hk

/-- An entry of the concatenation of a list of lists is an entry of one of the lists. -/
theorem exists_getD_of_mem_flatten {α : Type*} {L : List (List α)} {a : α} (h : a ∈ L.flatten)
    (d : α) : ∃ (j : Fin L.length) (k : ℕ), k < (L.get j).length ∧ (L.get j).getD k d = a := by
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 h
  obtain ⟨j, rfl⟩ := List.get_of_mem hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hal
  exact ⟨j, k, hk, List.getD_eq_getElem _ _ hk⟩

/-- In a list of lists whose entries have distinct values under `f`, an entry is determined by
its value: both the list in which it stands and its place there. -/
theorem eq_of_nodup_flatten_map {α β : Type*} {f : α → β} {L : List (List α)}
    (hnd : (L.flatten.map f).Nodup) (d : α) {j j' : Fin L.length} {k k' : ℕ}
    (hk : k < (L.get j).length) (hk' : k' < (L.get j').length)
    (e : f ((L.get j).getD k d) = f ((L.get j').getD k' d)) : j = j' ∧ k = k' := by
  rw [List.map_flatten, List.nodup_flatten] at hnd
  obtain ⟨hnd₁, hpw⟩ := hnd
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at e
  have hmem : f (L.get j)[k] ∈ (L.get j).map f := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
  have hmem' : f (L.get j)[k] ∈ (L.get j').map f :=
    List.mem_map.2 ⟨_, List.getElem_mem hk', e.symm⟩
  have hj : j = j' := by
    by_contra hne
    have hdis : List.Disjoint ((L.get j).map f) ((L.get j').map f) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa using List.pairwise_iff_getElem.1 hpw j j' (by simp) (by simp) hlt
      · simpa using (List.pairwise_iff_getElem.1 hpw j' j (by simp) (by simp) hgt).symm
    exact hdis hmem hmem'
  subst hj
  refine ⟨rfl, ?_⟩
  have hndj : ((L.get j).map f).Nodup := hnd₁ _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)
  exact (hndj.getElem_inj_iff (hi := by simpa using hk) (hj := by simpa using hk')).1
    (by simpa using e)

/-- **Walks and cycles.**  Let the ends `(p, e)` of finitely many pieces be mated in pairs by a
symmetric map `mate` without fixed points (ends without a mate are free).  Then the pieces can be
listed, each exactly once and with a direction, in walks `w j 0, …, w j (K j - 1)` and cycles
`c i 0, …, c i (K' i - 1)`, such that the end at which each directed piece stops is mated with the
end at which the next one begins (cyclically in a cycle), and the two outer ends of a walk are
free. -/
theorem exists_itinerary [Finite P] (mate : P × Bool → Option (P × Bool))
    (hsymm : ∀ h h', mate h = some h' → mate h' = some h) (hirr : ∀ h, mate h ≠ some h) :
    ∃ (M : ℕ) (K : Fin M → ℕ) (w : Fin M → ℕ → P × Bool) (N : ℕ) (K' : Fin N → ℕ)
      (c : Fin N → ℕ → P × Bool),
      (∀ j, 0 < K j) ∧ (∀ i, 0 < K' i) ∧
      (∀ j, mate (w j 0) = none) ∧ (∀ j, mate (flip (w j (K j - 1))) = none) ∧
      (∀ j k, k + 1 < K j → mate (flip (w j k)) = some (w j (k + 1))) ∧
      (∀ i k, k + 1 < K' i → mate (flip (c i k)) = some (c i (k + 1))) ∧
      (∀ i, mate (flip (c i (K' i - 1))) = some (c i 0)) ∧
      (∀ p, (∃ j k, k < K j ∧ (w j k).1 = p) ∨ ∃ i k, k < K' i ∧ (c i k).1 = p) ∧
      (∀ j k j' k', k < K j → k' < K j' → (w j k).1 = (w j' k').1 → j = j' ∧ k = k') ∧
      (∀ i k i' k', k < K' i → k' < K' i' → (c i k).1 = (c i' k').1 → i = i' ∧ k = k') ∧
      ∀ j k i k', k < K j → k' < K' i → (w j k).1 ≠ (c i k').1 := by
  obtain ⟨W, C, hW, hC, hnd, hcov⟩ := exists_isItinerary mate hsymm hirr
  rcases isEmpty_or_nonempty P with hP | ⟨⟨p₀⟩⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0,
      fun p => isEmptyElim p, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  · have hcov' := hcov
    rw [pieces, List.map_append, List.nodup_append] at hnd
    obtain ⟨hndW, hndC, hdis⟩ := hnd
    refine ⟨W.length, fun j => (W.get j).length, fun j k => (W.get j).getD k (p₀, false),
      C.length, fun i => (C.get i).length, fun i k => (C.get i).getD k (p₀, false),
      fun j => List.length_pos_iff.2 (hW _ (List.get_mem _ _)).1,
      fun i => List.length_pos_iff.2 (hC _ (List.get_mem _ _)).1, fun j => ?_, fun j => ?_,
      fun j k hk => rel_getD_of_isChain (hW _ (List.get_mem W j)).2.1 _ hk,
      fun i k hk => rel_getD_of_isChain (hC _ (List.get_mem C i)).2.1 _ hk, fun i => ?_,
      fun p => ?_, fun j k j' k' hk hk' e => eq_of_nodup_flatten_map hndW _ hk hk' e,
      fun i k i' k' hk hk' e => eq_of_nodup_flatten_map hndC _ hk hk' e,
      fun j k i k' hk hk' e => ?_⟩
    · have h := hW _ (List.get_mem W j)
      exact h.2.2.1 _ (head?_eq_some_getD h.1 _)
    · have h := hW _ (List.get_mem W j)
      exact h.2.2.2 _ (getLast?_eq_some_getD h.1 _)
    · have h := hC _ (List.get_mem C i)
      exact h.2.2 _ (getLast?_eq_some_getD h.1 _) _ (head?_eq_some_getD h.1 _)
    · have hp := hcov' p
      rw [pieces, List.map_append, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
        obtain ⟨j, k, hk, e⟩ := exists_getD_of_mem_flatten hb (p₀, false)
        exact Or.inl ⟨j, k, hk, congrArg Prod.fst e⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
        obtain ⟨i, k, hk, e⟩ := exists_getD_of_mem_flatten hb (p₀, false)
        exact Or.inr ⟨i, k, hk, congrArg Prod.fst e⟩
    · refine hdis _ (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨_, List.get_mem W j, ?_⟩, rfl⟩) _
        (List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨_, List.get_mem C i, ?_⟩, rfl⟩) e
      · change (W.get j).getD k (p₀, false) ∈ W.get j
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem hk
      · change (C.get i).getD k' (p₀, false) ∈ C.get i
        rw [List.getD_eq_getElem _ _ hk']
        exact List.getElem_mem hk'

end EndGluing

end Skein
