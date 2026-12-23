/-
Forests given by one colouring of the vertices for each edge.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Forests by colourings

A multigraph is a forest as soon as every edge has a colouring of the vertices in two colours
that changes on this edge and on no other.  Walks are lists of directed edges, and everything
needed about forests follows from the colourings: a walk that does not repeat an edge at once
repeats none, and two such walks with the same ends use the same edges.

So values on the edges of a forest are differences of a function of the vertices.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Haken

/-- A list of directed edges of the multigraph with ends `ends` leads from `x` to `y`; the
directed edge `(e, b)` arrives at `ends e b`. -/
def IsEdgeWalk {E V : Type*} (ends : E → Bool → V) : V → List (E × Bool) → V → Prop
  | x, [], y => x = y
  | x, s :: l, y => ends s.1 (!s.2) = x ∧ IsEdgeWalk ends (ends s.1 s.2) l y

/-- No edge follows itself in the list of directed edges. -/
abbrev IsReducedWalk {E : Type*} (l : List (E × Bool)) : Prop :=
  (l.map Prod.fst).IsChain (· ≠ ·)

namespace IsEdgeWalk

variable {E V : Type*} {ends : E → Bool → V}

/-- The empty walk ends where it starts. -/
@[simp] theorem nil_iff {x y : V} : IsEdgeWalk ends x [] y ↔ x = y := Iff.rfl

/-- A walk is a first edge and a walk from its end. -/
@[simp] theorem cons_iff {x y : V} {s : E × Bool} {l : List (E × Bool)} :
    IsEdgeWalk ends x (s :: l) y ↔
      ends s.1 (!s.2) = x ∧ IsEdgeWalk ends (ends s.1 s.2) l y := Iff.rfl

/-- A walk along a concatenation is two walks that meet. -/
theorem append_iff {x z : V} {l m : List (E × Bool)} :
    IsEdgeWalk ends x (l ++ m) z ↔ ∃ y, IsEdgeWalk ends x l y ∧ IsEdgeWalk ends y m z := by
  induction l generalizing x with
  | nil => simp
  | cons s l ih => simp [ih, and_assoc]

/-- Walks that meet can be concatenated. -/
theorem append {x y z : V} {l m : List (E × Bool)} (hl : IsEdgeWalk ends x l y)
    (hm : IsEdgeWalk ends y m z) : IsEdgeWalk ends x (l ++ m) z :=
  append_iff.2 ⟨y, hl, hm⟩

end IsEdgeWalk

/-- A multigraph with a colouring for each edge that changes on this edge alone. -/
structure EdgeForest (E V : Type*) where
  /-- The two ends of an edge. -/
  ends : E → Bool → V
  /-- The colouring of the vertices that belongs to an edge. -/
  colour : E → V → Bool
  /-- The colours of the two ends of the edge itself differ. -/
  colour_self : ∀ e b, colour e (ends e b) = b
  /-- The two ends of any other edge have one colour. -/
  colour_other : ∀ e f, f ≠ e → ∀ b, colour e (ends f b) = colour e (ends f (!b))

namespace EdgeForest

variable {E V : Type*} (F : EdgeForest E V) {x y : V} {l m : List (E × Bool)}

/-- The colour of an edge is constant along a walk that avoids it. -/
theorem colour_eq_of_notMem {e : E} (hl : IsEdgeWalk F.ends x l y) (he : e ∉ l.map Prod.fst) :
    F.colour e x = F.colour e y := by
  induction l generalizing x with
  | nil => simp_all
  | cons s l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at he
    rw [← ih hl.2 he.2, ← hl.1, ← F.colour_other e s.1 (Ne.symm he.1)]

/-- A closed walk without a repeated edge is empty. -/
theorem eq_nil_of_nodup_closed (hl : IsEdgeWalk F.ends x l x) (hn : (l.map Prod.fst).Nodup) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons s l =>
    rw [List.map_cons, List.nodup_cons] at hn
    have h := F.colour_eq_of_notMem hl.2 hn.1
    rw [F.colour_self, ← hl.1, F.colour_self] at h
    simp at h

/-- A walk without repeated edges that uses an edge changes its colour. -/
theorem colour_ne_of_mem {e : E} (hl : IsEdgeWalk F.ends x l y) (hn : (l.map Prod.fst).Nodup)
    (he : e ∈ l.map Prod.fst) : F.colour e x ≠ F.colour e y := by
  induction l generalizing x with
  | nil => simp at he
  | cons s l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [← hl.1]
    rcases List.mem_cons.1 he with rfl | he'
    · rw [F.colour_self, ← F.colour_eq_of_notMem hl.2 hn.1, F.colour_self]
      simp
    · have hne : s.1 ≠ e := fun h => hn.1 (h ▸ he')
      rw [← F.colour_other e s.1 hne]
      exact ih hl.2 hn.2 he'

/-- Two walks without repeated edges and with the same ends use the same edges. -/
theorem mem_iff_mem (hl : IsEdgeWalk F.ends x l y) (hn : (l.map Prod.fst).Nodup)
    (hm : IsEdgeWalk F.ends x m y) (hn' : (m.map Prod.fst).Nodup) (e : E) :
    e ∈ l.map Prod.fst ↔ e ∈ m.map Prod.fst :=
  ⟨fun he => by_contra fun h => F.colour_ne_of_mem hl hn he (F.colour_eq_of_notMem hm h),
    fun he => by_contra fun h => F.colour_ne_of_mem hm hn' he (F.colour_eq_of_notMem hl h)⟩

/-- An edge at the first vertex of a walk without repeated edges can only be its first edge. -/
theorem exists_eq_cons_of_mem {e : E} {c : Bool} (hl : IsEdgeWalk F.ends (F.ends e c) l y)
    (hn : (l.map Prod.fst).Nodup) (he : e ∈ l.map Prod.fst) :
    ∃ m, l = (e, !c) :: m := by
  obtain ⟨⟨e, b⟩, hs, rfl⟩ := List.mem_map.1 he
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs
  obtain ⟨z, h₁, h₂⟩ := IsEdgeWalk.append_iff.1 hl
  rw [List.map_append, List.map_cons, List.nodup_append] at hn
  obtain ⟨hn₁, -, hdis⟩ := hn
  have he₁ : e ∉ l₁.map Prod.fst := fun h => hdis e h e List.mem_cons_self rfl
  have hc := F.colour_eq_of_notMem h₁ he₁
  rw [F.colour_self, ← h₂.1, F.colour_self] at hc
  subst hc
  rw [← h₂.1] at h₁
  exact ⟨l₂, by simp [F.eq_nil_of_nodup_closed h₁ hn₁]⟩

/-- A walk in which no edge follows itself at once repeats no edge. -/
theorem nodup_of_isReducedWalk (hl : IsEdgeWalk F.ends x l y) (hr : IsReducedWalk l) :
    (l.map Prod.fst).Nodup := by
  induction l generalizing x with
  | nil => simp
  | cons s l ih =>
    have hn := ih hl.2 hr.tail
    refine List.nodup_cons.2 ⟨fun he => ?_, hn⟩
    obtain ⟨m, hm⟩ := F.exists_eq_cons_of_mem hl.2 hn he
    rw [hm] at hr
    simp [IsReducedWalk, List.isChain_cons_cons] at hr

/-- An edge at the last vertex of a walk without repeated edges can only be its last edge. -/
theorem exists_eq_concat_of_mem {e : E} {c : Bool} (hl : IsEdgeWalk F.ends x l (F.ends e c))
    (hn : (l.map Prod.fst).Nodup) (he : e ∈ l.map Prod.fst) :
    ∃ m, l = m ++ [(e, c)] := by
  obtain ⟨⟨e, b⟩, hs, rfl⟩ := List.mem_map.1 he
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hs
  obtain ⟨z, -, h₂⟩ := IsEdgeWalk.append_iff.1 hl
  rw [List.map_append, List.map_cons, List.nodup_append] at hn
  obtain ⟨he₂, hn₂⟩ := List.nodup_cons.1 hn.2.1
  have hc := F.colour_eq_of_notMem h₂.2 he₂
  rw [F.colour_self, F.colour_self] at hc
  obtain rfl : b = c := hc
  exact ⟨l₁, by simp [F.eq_nil_of_nodup_closed h₂.2 hn₂]⟩

/-- Three walks without repeated edges join to one, if the middle one avoids the edges at which
it meets the outer ones and these two edges differ. -/
theorem nodup_join {x' y' : V} {r n : List (E × Bool)} {t t' : E}
    (hl : IsEdgeWalk F.ends x l x') (hl' : (l.map Prod.fst).Nodup)
    (hr : IsEdgeWalk F.ends x' r y') (hr' : (r.map Prod.fst).Nodup)
    (hm : IsEdgeWalk F.ends y' n y) (hm' : (n.map Prod.fst).Nodup)
    (ht : (l.map Prod.fst).getLast? = some t) (ht' : (n.map Prod.fst).head? = some t')
    (h : t ∉ r.map Prod.fst) (h' : t' ∉ r.map Prod.fst) (hne : t ≠ t') :
    IsEdgeWalk F.ends x (l ++ r ++ n) y ∧ ((l ++ r ++ n).map Prod.fst).Nodup := by
  have hw := (hl.append hr).append hm
  refine ⟨hw, F.nodup_of_isReducedWalk hw ?_⟩
  show List.IsChain _ _
  rw [List.map_append, List.map_append, List.append_assoc, List.isChain_append,
    List.isChain_append]
  refine ⟨hl'.isChain, ⟨hr'.isChain, hm'.isChain, fun u hu v hv => ?_⟩, fun u hu v hv => ?_⟩
  · rw [ht'] at hv
    obtain rfl : t' = v := by simpa using hv
    exact fun e => h' (e ▸ List.mem_of_mem_getLast? hu)
  · rw [ht] at hu
    obtain rfl : t = u := by simpa using hu
    rw [List.head?_append] at hv
    cases hh : (r.map Prod.fst).head? with
    | none =>
      rw [hh, ht'] at hv
      obtain rfl : t' = v := by simpa using hv
      exact hne
    | some w =>
      rw [hh] at hv
      obtain rfl : w = v := by simpa using hv
      exact fun e => h (e ▸ List.mem_of_mem_head? hh)

/-- A walk can be shortened to one without repeated edges. -/
theorem exists_nodup (hl : IsEdgeWalk F.ends x l y) :
    ∃ m, IsEdgeWalk F.ends x m y ∧ (m.map Prod.fst).Nodup := by
  induction l generalizing x with
  | nil => exact ⟨[], hl, List.nodup_nil⟩
  | cons s l ih =>
    obtain ⟨m, hm, hn⟩ := ih hl.2
    by_cases he : s.1 ∈ m.map Prod.fst
    · obtain ⟨m', rfl⟩ := F.exists_eq_cons_of_mem hm hn he
      rw [List.map_cons, List.nodup_cons] at hn
      exact ⟨m', hl.1 ▸ hm.2, hn.2⟩
    · exact ⟨s :: m, ⟨hl.1, hm⟩, List.nodup_cons.2 ⟨he, hn⟩⟩

/-- There is one walk without repeated edges between two vertices. -/
theorem eq_of_nodup (hl : IsEdgeWalk F.ends x l y) (hn : (l.map Prod.fst).Nodup)
    (hm : IsEdgeWalk F.ends x m y) (hn' : (m.map Prod.fst).Nodup) : l = m := by
  induction l generalizing x m with
  | nil =>
    obtain rfl : x = y := hl
    exact (F.eq_nil_of_nodup_closed hm hn').symm
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := hl
    have he := (F.mem_iff_mem (l := s :: l) ⟨hs, hl⟩ hn hm hn' s.1).1 List.mem_cons_self
    rw [← hs] at hm
    obtain ⟨m, rfl⟩ := F.exists_eq_cons_of_mem hm hn' he
    rw [Bool.not_not] at hm hn' ⊢
    rw [List.map_cons, List.nodup_cons] at hn hn'
    rw [ih hl hn.2 hm.2 hn'.2]

/-- The product of the values of the edges along a walk, inverted against the direction. -/
def walkValue {H : Type*} [Group H] (k : E → H) (l : List (E × Bool)) : H :=
  (l.map fun s => if s.2 then k s.1 else (k s.1)⁻¹).prod

/-- **Every value on the edges of a forest is the difference of a function of the vertices.** -/
theorem exists_potential {H : Type*} [Group H] (k : E → H) :
    ∃ C : V → H, ∀ e, C (F.ends e true) = C (F.ends e false) * k e := by
  let S : Setoid V :=
    Relation.EqvGen.setoid fun p q => ∃ e b, F.ends e b = p ∧ F.ends e (!b) = q
  have hwalk : ∀ p q, S p q → ∃ l, IsEdgeWalk F.ends p l q ∧ (l.map Prod.fst).Nodup := by
    suffices h : ∀ p q, S p q → ∀ r, (∃ l, IsEdgeWalk F.ends r l p) ↔
        ∃ l, IsEdgeWalk F.ends r l q by
      intro p q hpq
      obtain ⟨l, hl⟩ := (h p q hpq p).1 ⟨[], rfl⟩
      exact F.exists_nodup hl
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      obtain ⟨e, b, rfl, rfl⟩ := hpq
      exact fun r => ⟨fun ⟨l, hl⟩ => ⟨l ++ [(e, !b)], hl.append ⟨by simp, rfl⟩⟩,
        fun ⟨l, hl⟩ => ⟨l ++ [(e, b)], hl.append ⟨rfl, rfl⟩⟩⟩
    | refl p => exact fun r => Iff.rfl
    | symm p q _ ih => exact fun r => (ih r).symm
    | trans p q r _ _ ih ih' => exact fun o => (ih o).trans (ih' o)
  choose W hW hWn using fun p => hwalk _ p (Quotient.mk_out (s := S) p)
  refine ⟨fun p => walkValue k (W p), fun e => ?_⟩
  have hbase : (Quotient.mk S (F.ends e true)).out = (Quotient.mk S (F.ends e false)).out :=
    congrArg Quotient.out (Quotient.sound (s := S) (.rel _ _ ⟨e, true, rfl, rfl⟩))
  have hl := hW (F.ends e false)
  have hl' := hW (F.ends e true)
  rw [hbase] at hl'
  show walkValue k (W (F.ends e true)) = walkValue k (W (F.ends e false)) * k e
  by_cases he : e ∈ (W (F.ends e false)).map Prod.fst
  · obtain ⟨m, hm⟩ := F.exists_eq_concat_of_mem hl (hWn _) he
    obtain ⟨z, h₁, h₂⟩ := IsEdgeWalk.append_iff.1 (hm ▸ hl)
    obtain rfl : F.ends e true = z := h₂.1
    have hn := hWn (F.ends e false)
    rw [hm, List.map_append] at hn
    rw [F.eq_of_nodup hl' (hWn _) h₁ hn.of_append_left, hm]
    simp [walkValue]
  · rw [F.eq_of_nodup hl' (hWn _) (m := W (F.ends e false) ++ [(e, true)])
      (hl.append ⟨rfl, rfl⟩) (by
        rw [List.map_append, List.nodup_append]
        exact ⟨hWn _, List.nodup_singleton e, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; rintro rfl; exact he ha⟩)]
    simp [walkValue]

end EdgeForest

/-- A multigraph in which every closed walk repeats some edge at once has, for each edge, a
colouring that changes on this edge alone: it is a forest. -/
theorem exists_edgeForest {E V : Type*} (ends : E → Bool → V)
    (h : ∀ x l, IsEdgeWalk ends x l x → IsReducedWalk l → l = []) :
    ∃ F : EdgeForest E V, F.ends = ends := by
  classical
  let Avoid : E → V → V → Prop := fun e x y =>
    ∃ l, IsEdgeWalk ends x l y ∧ e ∉ l.map Prod.fst
  have hflip : ∀ e f, f ≠ e → ∀ b y, Avoid e (ends f b) y → Avoid e (ends f (!b)) y := by
    rintro e f hf b y ⟨l, hl, he⟩
    exact ⟨(f, b) :: l, ⟨rfl, hl⟩, by simp [hf.symm, he]⟩
  have hno : ∀ e, ¬ Avoid e (ends e false) (ends e true) := by
    rintro e ⟨l, hl, he⟩
    obtain ⟨n, hn⟩ : ∃ n, l.length = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      by_cases hr : IsReducedWalk l
      · have hr' : IsReducedWalk ((e, false) :: l) := by
          refine List.isChain_cons.2 ⟨fun f hf hfe => he ?_, hr⟩
          subst hfe
          exact List.mem_of_mem_head? hf
        exact List.cons_ne_nil _ _ (h _ _ ⟨rfl, hl⟩ hr')
      · obtain ⟨l₁, s, t, l₂, rfl, hst⟩ : ∃ (l₁ : List (E × Bool)) (s t : E × Bool)
            (l₂ : List (E × Bool)), l = l₁ ++ s :: t :: l₂ ∧ s.1 = t.1 := by
          clear hl hn ih he
          induction l with
          | nil => exact absurd List.isChain_nil hr
          | cons s l ih =>
            cases l with
            | nil => exact absurd (List.isChain_singleton _) hr
            | cons t l =>
              by_cases hst : s.1 = t.1
              · exact ⟨[], s, t, l, rfl, hst⟩
              · simp only [IsReducedWalk, List.map_cons, List.isChain_cons_cons, ne_eq, hst,
                  not_false_eq_true, true_and] at hr
                obtain ⟨l₁, s', t', l₂, h₁, h₂⟩ := ih hr
                exact ⟨s :: l₁, s', t', l₂, by simp [h₁], h₂⟩
        obtain ⟨z, h₁, hs, ht, h₂⟩ := IsEdgeWalk.append_iff.1 hl
        have hz : z = ends t.1 t.2 := by
          rw [← hs, hst]
          rw [hst] at ht
          revert ht
          cases s.2 <;> cases t.2 <;> simp
        refine ih (l₁ ++ l₂).length ?_ (l₁ ++ l₂) (h₁.append (hz ▸ h₂)) ?_ rfl
        · simp at hn ⊢; omega
        · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons,
            not_or] at he ⊢
          exact ⟨he.1, he.2.2.2⟩
  refine ⟨⟨ends, fun e x => decide (Avoid e x (ends e true)), fun e b => ?_, fun e f hf b => ?_⟩,
    rfl⟩
  · cases b
    · simpa using hno e
    · simpa using ⟨[], rfl, by simp⟩
  · simp only [decide_eq_decide]
    exact ⟨hflip e f hf b _, fun hA => by simpa using hflip e f hf (!b) _ hA⟩

end NormalSurfaces.Haken
