/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Basic

/-!
# The pieces of a diagram from which a mark is erased

When a mark is erased from a diagram, the two pieces next to it become one. Conversely, a mark can
be put on a piece.

## Main results

* `WFoamB.SKTG.exists_links_erase`: the pieces next to the mark become one.
* `WFoamB.SKTG.Sliced.links_erase`, `WFoamB.SKTG.Sliced.exists_links_insert`: the same when one of
  the two pieces is known.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {σ : Type} {D : Diagram σ}

/-- The pieces of a word before and after a mark is put into it. -/
theorem exists_wordLinks_insert (a b : Port) (u v : List Mark) : ∃ p q X Y,
    wordLinks a (u ++ v) b = X ++ (p, q) :: Y ∧ ∀ x,
      wordLinks a (u ++ x :: v) b = X ++ (p, .inl (x, false)) :: (.inl (x, true), q) :: Y := by
  induction u generalizing a with
  | nil =>
    rcases v with - | ⟨y, v⟩
    · exact ⟨a, b, [], [], rfl, fun _ => rfl⟩
    · exact ⟨a, _, [], _, rfl, fun _ => rfl⟩
  | cons y u ih =>
    obtain ⟨p, q, X, Y, h1, h2⟩ := ih (.inl (y, true))
    exact ⟨p, q, (a, .inl (y, false)) :: X, Y, congrArg _ h1, fun x => congrArg _ (h2 x)⟩

/-- The last piece of a word. -/
theorem exists_wordLinks_last (a : Port) (w : List Mark) : ∃ p X, ∀ b,
    wordLinks a w b = X ++ [(p, b)] := by
  induction w generalizing a with
  | nil => exact ⟨a, [], fun _ => rfl⟩
  | cons y w ih =>
    obtain ⟨p, X, h⟩ := ih (.inl (y, true))
    exact ⟨p, (a, .inl (y, false)) :: X, fun b => congrArg _ (h b)⟩

/-- The pieces of a closed component. -/
def loopLinks : List Mark → List (Port × Port)
  | [] => []
  | x :: t => wordLinks (.inl (x, true)) t (.inl (x, false))

theorem links_eq (D : Diagram σ) : links D =
    D.strands.flatMap (fun s => wordLinks (.inr s.1) s.2.1 (.inr s.2.2)) ++
      D.loops.flatMap loopLinks := by
  unfold links
  congr 1

/-- The pieces of a closed component before and after a mark is put into it. -/
theorem exists_loopLinks_insert {u v : List Mark} (h : u ++ v ≠ []) : ∃ p q R,
    (loopLinks (u ++ v)).Perm ((p, q) :: R) ∧ ∀ x,
      (loopLinks (u ++ x :: v)).Perm ((p, .inl (x, false)) :: (.inl (x, true), q) :: R) := by
  rcases u with - | ⟨y, u⟩
  · obtain ⟨y, v, rfl⟩ := List.exists_cons_of_ne_nil h
    obtain ⟨p, X, h1⟩ := exists_wordLinks_last (.inl (y, true)) v
    refine ⟨p, .inl (y, false), X, (List.Perm.of_eq (h1 _)).trans List.perm_append_comm,
      fun x => ?_⟩
    show (_ :: wordLinks _ v _).Perm _
    rw [h1]
    exact (List.perm_append_comm.cons _).trans (.swap _ _ _)
  · obtain ⟨p, q, X, Y, h1, h2⟩ := exists_wordLinks_insert (.inl (y, true)) (.inl (y, false)) u v
    refine ⟨p, q, X ++ Y, ?_, fun x => ?_⟩
    · exact (List.Perm.of_eq h1).trans List.perm_middle
    · exact (List.Perm.of_eq (h2 x)).trans (List.perm_middle.trans (List.perm_middle.cons _))

/-- **The pieces next to a mark are joined when the mark is erased.** -/
theorem exists_links_erase {x : Mark} (hn : D.marks.Nodup) (hx : x ∈ D.marks)
    (h0 : [x] ∉ D.loops) : ∃ p q R,
      (links D).Perm ((p, .inl (x, false)) :: (.inl (x, true), q) :: R) ∧
        (links (D.mapWords (List.filter (· ≠ x)))).Perm ((p, q) :: R) := by
  have hf : ∀ {w : List Mark}, x ∉ w → w.filter (· ≠ x) = w := fun h =>
    List.filter_eq_self.2 fun y hy => decide_eq_true fun e => h (e ▸ hy)
  have hs : ∀ {A : List Strand}, (¬ ∃ s ∈ A, x ∈ s.2.1) →
      A.map (fun s => (s.1, s.2.1.filter (· ≠ x), s.2.2)) = A := fun h =>
    map_eq_self fun s hs => by rw [hf fun hx => h ⟨s, hs, hx⟩]
  have hl : ∀ {A : List (List Mark)}, (¬ ∃ w ∈ A, x ∈ w) → A.map (List.filter (· ≠ x)) = A :=
    fun h => map_eq_self fun w hw => hf fun hx => h ⟨w, hw, hx⟩
  have key : ∀ {A B L : List (Port × Port)} {a b : Port × Port} {R}, L.Perm (a :: b :: R) →
      (A ++ (L ++ B)).Perm (a :: b :: (A ++ (R ++ B))) := fun h =>
    ((h.append_right _).append_left _).trans (List.perm_middle.trans (List.perm_middle.cons _))
  have key' : ∀ {A B L : List (Port × Port)} {a : Port × Port} {R}, L.Perm (a :: R) →
      (A ++ (L ++ B)).Perm (a :: (A ++ (R ++ B))) := fun h =>
    ((h.append_right _).append_left _).trans List.perm_middle
  obtain ⟨w, hw, hxw⟩ := List.mem_flatten.1 hx
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hxw
  have h3 : (u ++ x :: v).filter (· ≠ x) = u ++ v := by
    have := List.perm_middle.nodup_iff.1 ((List.nodup_flatten.1 hn).1 _ hw)
    rw [List.filter_append, List.filter_cons_of_neg (by simp), ← List.filter_append,
      hf (List.nodup_cons.1 this).1]
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs', e⟩ := List.mem_map.1 hw
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hs'
    have h1 : D.marks.Perm (x :: ((A.flatMap (·.2.1)) ++ (u ++ v) ++ B.flatMap (·.2.1) ++
        D.loops.flatten)) := by
      simp only [marks, words, hAB, e, List.map_append, List.map_cons, List.flatten_append,
        List.flatten_cons, List.append_assoc, List.cons_append, ← List.flatMap_def]
      exact (List.perm_middle.append_left _).trans List.perm_middle
    have h2 := (List.nodup_cons.1 (h1.nodup_iff.1 hn)).1
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_flatMap, List.mem_flatMap,
      List.mem_flatten, not_or, not_or, not_or] at h2
    have h4 : D.mapWords (List.filter (· ≠ x)) = D.setStrands (A ++ (s.1, u ++ v, s.2.2) :: B) := by
      unfold mapWords
      rw [hl h2.2, hAB, List.map_append, List.map_cons, hs h2.1.1.1, hs h2.1.2, e, h3]
      rfl
    obtain ⟨p, q, X, Y, h5, h6⟩ := exists_wordLinks_insert (.inr s.1) (.inr s.2.2) u v
    rw [h4, links_eq, links_eq, hAB]
    simp only [setStrands, strands_mk, loops_mk, List.flatMap_append, List.flatMap_cons,
      List.append_assoc, e]
    exact ⟨p, q, _, key ((List.Perm.of_eq (h6 x)).trans (List.perm_middle.trans
      (List.perm_middle.cons _))), key' ((List.Perm.of_eq h5).trans List.perm_middle)⟩
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem hw
    have h1 : D.marks.Perm (x :: ((D.strands.flatMap (·.2.1)) ++ (A.flatten ++ (u ++ v) ++
        B.flatten))) := by
      simp only [marks, words, hAB, List.flatten_append,
        List.flatten_cons, List.append_assoc, List.cons_append, ← List.flatMap_def]
      exact ((List.perm_middle.append_left _).trans List.perm_middle).append_left _ |>.trans
        List.perm_middle
    have h2 := (List.nodup_cons.1 (h1.nodup_iff.1 hn)).1
    rw [List.mem_append, List.mem_append, List.mem_append, List.mem_flatMap, List.mem_flatten,
      List.mem_flatten, not_or, not_or, not_or] at h2
    have h4 : D.mapWords (List.filter (· ≠ x)) = D.setLoops (A ++ (u ++ v) :: B) := by
      unfold mapWords
      rw [hs h2.1, hAB, List.map_append, List.map_cons, hl h2.2.1.1, hl h2.2.2, h3]
      rfl
    obtain ⟨p, q, R, h5, h6⟩ := exists_loopLinks_insert (u := u) (v := v) fun e => h0 (by
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e
      exact hw)
    rw [h4, links_eq, links_eq, hAB]
    simp only [setLoops, strands_mk, loops_mk, List.flatMap_append, List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc (List.flatMap _ D.strands)]
    exact ⟨p, q, _, key (h6 x), key' h5⟩

namespace Sliced

variable {x : Mark} {a : Foot} {Ω : List (Port × Port)}

/-- The place `p` instead of the side `i` of the mark `x`. -/
def skip (x : Mark) (i : Bool) (p : Port) (r : Port) : Port :=
  if r = .inl (x, i) then p else r

theorem map_skip {i : Bool} {R : List (Port × Port)} (h : .inl (x, i) ∉ places R)
    (p : Port) : R.map (Prod.map (skip x i p) (skip x i p)) = R :=
  map_eq_self fun l hl => Prod.ext (if_neg fun e => h (mem_places.2 ⟨l, hl, .inl e.symm⟩))
    (if_neg fun e => h (mem_places.2 ⟨l, hl, .inr e.symm⟩))

/-- A mark that a piece joins to another place is not the only one on a closed component. -/
theorem singleton_notMem (hn : (places (links D)).Nodup)
    (h : (links D).Perm (piece a (.inl (x, !a.2)) :: Ω)) (ha : a.1 ≠ .inl (x, a.2)) :
    [x] ∉ D.loops := fun h0 => ha (by
  have h1 : ((.inl (x, true), .inl (x, false)) : Port × Port) ∈ links D :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h0, List.mem_cons_self⟩)
  have h2 := eq_of_places_nodup hn (h.symm.subset List.mem_cons_self) h1 (p := .inl (x, !a.2))
    (by unfold piece; split_ifs <;> simp) (by cases a.2 <;> simp)
  obtain ⟨a, - | -⟩ := a
  exacts [congrArg Prod.snd h2, congrArg Prod.fst h2])

/-- The pieces after the mark at which a given piece ends is erased. -/
theorem links_erase (hn : (places (links D)).Nodup)
    (h : (links D).Perm (piece a (.inl (x, !a.2)) :: Ω)) (ha : a.1 ≠ .inl (x, a.2)) :
    (links (D.mapWords (List.filter (· ≠ x)))).Perm
      (Ω.map (Prod.map (skip x a.2 a.1) (skip x a.2 a.1))) := by
  have hm := h.symm.subset List.mem_cons_self
  have hx : x ∈ D.marks := by
    have : .inl (x, !a.2) ∈ places (links D) := mem_places.2 ⟨_, hm, by
      unfold piece; split_ifs <;> simp⟩
    have := (links_places_perm D).subset this
    simp at this
    obtain ⟨y, hy, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := this <;> exact hy
  obtain ⟨p, q, R, h1, h2⟩ := exists_links_erase (nodup_marks_of_places hn) hx
    (singleton_notMem hn h ha)
  have hn' := (perm_places h1).nodup_iff.1 hn
  simp only [places_cons, List.nodup_cons, List.mem_cons, not_or] at hn'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, n11⟩ := hn'
  refine h2.trans ?_
  have h3 := h1.symm.trans h
  obtain ⟨a, - | -⟩ := a
  · have e : ((.inl (x, true), q) : Port × Port) = (.inl (x, true), a) := eq_of_places_nodup hn
      (h1.symm.subset (by simp)) hm (.inl rfl) (.inl rfl)
    cases e
    have h4 := ((List.Perm.swap _ _ _).trans h3).cons_inv
    refine List.Perm.trans (.of_eq ?_) (h4.map _)
    rw [List.map_cons, map_skip n7]
    simp [skip, n1]
  · have e : ((p, .inl (x, false)) : Port × Port) = (a, .inl (x, false)) := eq_of_places_nodup hn
      (h1.symm.subset (by simp)) hm (.inr rfl) (.inr rfl)
    cases e
    refine List.Perm.trans (.of_eq ?_) (h3.cons_inv.map _)
    rw [List.map_cons, map_skip n9]
    simp [skip, Ne.symm n8]

/-- A mark is put on a piece. -/
theorem exists_links_insert {D' : Diagram σ}
    (h : (links D').Perm (Ω.map (Prod.map (skip x a.2 a.1) (skip x a.2 a.1)))) (hx : x ∉ D'.marks)
    (hn : (places (piece a (.inl (x, !a.2)) :: Ω)).Nodup)
    (hd : ∀ l ∈ Ω, l.1 ≠ .inl (x, false) ∧ l.2 ≠ .inl (x, true)) (hm : .inl (x, a.2) ∈ places Ω) :
    ∃ D : Diagram σ, D.mapWords (List.filter (· ≠ x)) = D' ∧
      (links D).Perm (piece a (.inl (x, !a.2)) :: Ω) := by
  obtain ⟨⟨p, q⟩, hl, e⟩ := mem_places.1 hm
  have hR := List.perm_cons_erase hl
  set R := Ω.erase _
  have hn' := (perm_places (hR.cons _)).nodup_iff.1 hn
  have h1 := h.trans (hR.map _)
  obtain ⟨a, - | -⟩ := a
  · obtain rfl := e.resolve_left (hd _ hl).1.symm
    simp only [piece, places_cons, List.nodup_cons, List.mem_cons, not_or] at hn'
    obtain ⟨-, -, ⟨n1, n2⟩, n3, n4⟩ := hn'
    rw [List.map_cons, map_skip n3] at h1
    simp only [skip, n1, if_pos, Prod.map] at h1
    obtain ⟨D, h2, h3⟩ := exists_insert h1 hx
    exact ⟨D, h2, h3.trans ((List.Perm.swap _ _ _).trans (hR.symm.cons _))⟩
  · obtain rfl := e.resolve_right (hd _ hl).2.symm
    simp only [piece, places_cons, List.nodup_cons, List.mem_cons, not_or] at hn'
    obtain ⟨-, -, ⟨n1, n2⟩, n3, n4⟩ := hn'
    rw [List.map_cons, map_skip n2] at h1
    simp only [skip, Ne.symm n1, if_pos, Prod.map] at h1
    obtain ⟨D, h2, h3⟩ := exists_insert h1 hx
    exact ⟨D, h2, h3.trans (hR.symm.cons _)⟩

end Sliced

end WFoamB.SKTG
