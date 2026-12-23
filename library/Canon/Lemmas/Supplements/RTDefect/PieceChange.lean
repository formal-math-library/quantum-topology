/-
Pieces of walls with more marks and after an edge is cut.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CutEdge
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.WallPaths

/-!
# Pieces of walls with more marks and after an edge is cut

The walls of a decorated sphere consist of pieces between marks.  More marks divide them into
smaller pieces.  If an edge is cut at a new vertex without a mark, the piece of this edge runs
through the new vertex, and the others remain.

## Main results

* `Supplements.exists_piece_of_subset`: pieces between more marks.
* `Supplements.exists_piece_starEdge_of_subset`: pieces after an edge is cut.
* `Supplements.isWallEdge_starEdge_of_region`, `Supplements.isPiece_starEdge_of_region`: an edge
  in a region may be cut without changing the walls and their pieces.
-/

open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex FurtherNotions.RTDefect

namespace Supplements

section Lists

variable {α : Type*}

/-- If a list is divided at two neighbours, any two neighbours are these two or lie on one side. -/
theorem pair_infix_append_cons_cons {u t a b : α} {A B : List α}
    (h : [u, t] <:+: A ++ a :: b :: B) :
    [u, t] <:+: A ++ [a] ∨ (u = a ∧ t = b) ∨ [u, t] <:+: b :: B := by
  induction A with
  | nil =>
    rcases List.infix_cons_iff.1 h with h | h
    · exact .inr (.inl (by simpa using h))
    · exact .inr (.inr h)
  | cons c A ih =>
    rcases List.infix_cons_iff.1 h with h | h
    · refine .inl (List.infix_cons_iff.2 (.inl ?_))
      cases A <;> simpa using h
    · exact (ih h).imp_left fun h => h.trans (List.infix_cons (List.infix_refl _))

/-- A list that meets a set has a first element in it. -/
theorem exists_append_cons_of_exists_mem {M : Set α} {l : List α} (h : ∃ v ∈ l, v ∈ M) :
    ∃ p P P', p ∈ M ∧ l = P ++ p :: P' ∧ ∀ v ∈ P, v ∉ M := by
  classical
  obtain ⟨v, hv, hvM⟩ := h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun v => decide (v ∈ M)).2 ⟨v, hv, decide_eq_true hvM⟩)
  obtain ⟨hpM, P, P', rfl, hP⟩ := List.find?_eq_some_iff_append.1 hp
  exact ⟨p, P, P', by simpa using hpM, rfl, by simpa using hP⟩

end Lists

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M M' : Set ℕ}

/-- **If walls consist of pieces between some marks, they consist of pieces between more marks.** -/
theorem exists_piece_of_subset (hM : M ⊆ M')
    (h : ∀ u t, IsWallEdge S u t → ∃ l, IsArc S M l ∧ [u, t] <:+: l) (u t : ℕ)
    (hut : IsWallEdge S u t) : ∃ l, IsArc S M' l ∧ [u, t] <:+: l := by
  obtain ⟨l, ⟨hn, hc, hl⟩, A, B, rfl⟩ := h u t hut
  -- the last mark up to `u` and the first one from `t` on
  obtain ⟨p, P, P', hp, hP, hPM⟩ := exists_append_cons_of_exists_mem (M := M')
    (l := u :: A.reverse) (by
      cases A with
      | nil => exact ⟨u, by simp, hM ((hl u (by simp)).2 (.inl (by simp)))⟩
      | cons c A => exact ⟨c, by simp, hM ((hl c (by simp)).2 (.inl (by simp)))⟩)
  obtain ⟨q, Q, Q', hq, hQ, hQM⟩ := exists_append_cons_of_exists_mem (M := M') (l := t :: B) (by
    rcases B.eq_nil_or_concat' with rfl | ⟨B, c, rfl⟩
    · exact ⟨t, by simp, hM ((hl t (by simp)).2 (.inr (by simp)))⟩
    · exact ⟨c, by simp, hM ((hl c (by simp)).2
        (.inr (by rw [← List.append_assoc, List.getLast?_concat])))⟩)
  have hPu : ∃ X, p :: P.reverse = X ++ [u] := by
    cases P with
    | nil => exact ⟨[], by simpa [eq_comm] using (List.cons.inj hP).1⟩
    | cons c P => exact ⟨p :: P.reverse, by simp [(List.cons.inj hP).1]⟩
  have hQt : ∃ Y, Q ++ [q] = t :: Y := by
    cases Q with
    | nil => exact ⟨[], by simpa [eq_comm] using (List.cons.inj hQ).1⟩
    | cons c Q => exact ⟨Q ++ [q], by simp [(List.cons.inj hQ).1]⟩
  have hi : p :: P.reverse ++ (Q ++ [q]) <:+: A ++ [u, t] ++ B := by
    refine ⟨P'.reverse, Q', ?_⟩
    have h1 := congrArg List.reverse hP
    simp only [List.reverse_cons, List.reverse_reverse, List.reverse_append] at h1
    calc _ = (P'.reverse ++ [p] ++ P.reverse) ++ (Q ++ q :: Q') := by simp
      _ = _ := by rw [← hQ, ← h1]; simp
  refine ⟨_, ⟨hn.sublist hi.sublist, hc.infix hi, fun v hv => ?_⟩, ?_⟩
  · have hv' : v = p ∨ v ∈ P ∨ v ∈ Q ∨ v = q := by simpa [or_assoc] using hv
    have h1 : (p :: P.reverse ++ (Q ++ [q])).head? = some p := rfl
    have h2 : (p :: P.reverse ++ (Q ++ [q])).getLast? = some q := by
      rw [← List.append_assoc, List.getLast?_concat]
    rw [h1, h2, Option.some_inj, Option.some_inj]
    grind
  · obtain ⟨X, hX⟩ := hPu
    obtain ⟨Y, hY⟩ := hQt
    rw [hX, hY]
    exact ⟨X, Y, by simp⟩

variable {a b w : ℕ}

/-- The walls between old vertices remain, except for the edge that is cut. -/
theorem isWallEdge_starEdge_of_ne {u t : ℕ} (hu : u ≠ w) (ht : t ≠ w) :
    IsWallEdge (S.starEdge a b w) u t ↔
      IsWallEdge S u t ∧ ¬ ({a, b} : Finset ℕ) ⊆ {u, t} := by
  rw [IsWallEdge, label_starEdge, starLabel, starParent_of_notMem (by simp [hu.symm, ht.symm]),
    IsWallEdge, and_assoc]
  refine and_congr_right fun _ => ?_
  split_ifs with h <;> simp [h]

section Star

variable (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
include hab he hw

/-- An edge in a region may be cut without changing the walls. -/
theorem isWallEdge_starEdge_of_region {c : L 3} (hc : S.label {a, b} = some ⟨3, c⟩) (u t : ℕ) :
    IsWallEdge (S.starEdge a b w) u t ↔ IsWallEdge S u t := by
  have hne : ∀ c', S.label {a, b} ≠ some ⟨2, c'⟩ := fun c' h => by
    rw [hc] at h
    simpa using congrArg (Option.map Sigma.fst) h
  have key {t : ℕ} : ¬IsWallEdge (S.starEdge a b w) w t ∧ ¬IsWallEdge S w t :=
    ⟨fun h => (((isWallEdge_starEdge_iff hab he hw).1 h).2.elim hne),
      fun h => hw (mem_vertices_of_mem h.mem_faces (by simp))⟩
  by_cases hu : u = w
  · subst hu
    exact iff_of_false key.1 key.2
  by_cases ht : t = w
  · subst ht
    exact iff_of_false (fun h => key.1 h.symm) fun h => key.2 h.symm
  rw [isWallEdge_starEdge_of_ne hu ht, and_iff_left_iff_imp]
  intro h hs
  have heq : ({a, b} : Finset ℕ) = {u, t} :=
    Finset.eq_of_subset_of_card_le hs (Finset.card_le_two.trans_eq (Finset.card_pair hab).symm)
  obtain ⟨c', hc'⟩ := h.2
  exact hne c' (heq ▸ hc')

/-- An edge in a region may be cut without changing the pieces of the walls. -/
theorem isPiece_starEdge_of_region {c : L 3} (hc : S.label {a, b} = some ⟨3, c⟩) (l : List ℕ) :
    IsArc (S.starEdge a b w) M l ↔ IsArc S M l := by
  have h : IsWallEdge (S.starEdge a b w) = IsWallEdge S :=
    funext₂ fun u t => propext (isWallEdge_starEdge_of_region hab he hw hc u t)
  rw [IsArc, h, IsArc]

/-- A piece of wall through the edge that is cut runs through the new vertex. -/
theorem isPiece_starEdge_of_pair (hM : M ⊆ S.vertices) {A B : List ℕ}
    (hl : IsArc S M (A ++ a :: b :: B)) :
    IsArc (S.starEdge a b w) M (A ++ a :: w :: b :: B) := by
  obtain ⟨hn, hc, h⟩ := hl
  have hv : ∀ v ∈ A ++ a :: b :: B, v ≠ w := fun v hv hvw => by
    obtain ⟨u, hu⟩ := exists_isWallEdge hc (by simp; omega) hv
    exact hw (hvw ▸ mem_vertices_of_mem hu.mem_faces (by simp))
  obtain ⟨hcA, hS, hcB⟩ := List.isChain_append_cons_cons.1 hc
  have hb : b ∉ A ++ [a] := fun hb => by
    have h1 : (A ++ [a] ++ b :: B).Nodup := by simpa using hn
    exact (List.nodup_cons.1 (List.nodup_middle.1 h1)).1 (List.mem_append_left _ hb)
  have ha : a ∉ b :: B := fun ha =>
    (List.nodup_cons.1 (List.nodup_middle.1 hn)).1 (List.mem_append_right _ ha)
  have key {l' : List ℕ} (hl' : l'.IsChain (IsWallEdge S)) (hsub : l' ⊆ A ++ a :: b :: B)
      (hx : a ∉ l' ∨ b ∉ l') : l'.IsChain (IsWallEdge (S.starEdge a b w)) :=
    hl'.imp_of_mem_imp fun x y hx' hy' hxy =>
      (isWallEdge_starEdge_of_ne (hv x (hsub hx')) (hv y (hsub hy'))).2 ⟨hxy, fun hs => by
        have h1 := hs (Finset.mem_insert_self a {b})
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        grind⟩
  refine ⟨?_, ?_, fun v hv' => ?_⟩
  · have e : A ++ a :: w :: b :: B = A ++ [a] ++ w :: b :: B := by simp
    rw [e, List.nodup_middle, List.nodup_cons]
    exact ⟨fun h => hv w (by simpa using h) rfl, by simpa using hn⟩
  · refine List.isChain_append_cons_cons.2 ⟨key hcA (fun x hx => by grind) (.inr hb),
      ((isWallEdge_starEdge_iff hab he hw).2 ⟨.inl rfl, hS.2⟩).symm, List.isChain_cons_cons.2
        ⟨(isWallEdge_starEdge_iff hab he hw).2 ⟨.inr rfl, hS.2⟩,
          key hcB (fun x hx => by grind) (.inl ha)⟩⟩
  · have h1 : (A ++ a :: w :: b :: B).head? = (A ++ a :: b :: B).head? := by cases A <;> rfl
    have h2 : (A ++ a :: w :: b :: B).getLast? = (A ++ a :: b :: B).getLast? := by
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      simp [List.getLast?_cons_cons]
    rw [h1, h2]
    by_cases hvw : v = w
    · subst hvw
      refine iff_of_false (fun h => hw (hM h)) ?_
      rintro (h | h)
      exacts [hv v (List.mem_of_head? h) rfl, hv v (List.mem_of_getLast? h) rfl]
    · exact h v (by simpa [hvw] using hv')

/-- **After an edge is cut the walls still consist of pieces between the same marks.** -/
theorem exists_piece_starEdge_of_subset (hM : M ⊆ S.vertices)
    (h : ∀ u t, IsWallEdge S u t → ∃ l, IsArc S M l ∧ [u, t] <:+: l) (u t : ℕ)
    (hut : IsWallEdge (S.starEdge a b w) u t) :
    ∃ l, IsArc (S.starEdge a b w) M l ∧ [u, t] <:+: l := by
  have key {l : List ℕ} {u t : ℕ} (hl : IsArc S M l) (hut : [u, t] <:+: l)
      (hne : ¬ ({a, b} : Finset ℕ) ⊆ {u, t}) (hl' : [a, b] <:+: l) :
      ∃ l, IsArc (S.starEdge a b w) M l ∧ [u, t] <:+: l := by
    obtain ⟨A, B, rfl⟩ := hl'
    refine ⟨_, isPiece_starEdge_of_pair hab he hw hM (A := A) (B := B) (by simpa using hl), ?_⟩
    rcases pair_infix_append_cons_cons (A := A) (B := B) (a := a) (b := b)
      (by simpa using hut) with h | ⟨rfl, rfl⟩ | h
    · exact h.trans ⟨[], w :: b :: B, by simp⟩
    · exact absurd subset_rfl hne
    · exact h.trans ⟨A ++ [a, w], [], by simp⟩
  have hnew {u : ℕ} (h' : IsWallEdge (S.starEdge a b w) w u) :
      ∃ l, IsArc (S.starEdge a b w) M l ∧ [w, u] <:+: l := by
    obtain ⟨hu, hc⟩ := (isWallEdge_starEdge_iff hab he hw).1 h'
    obtain ⟨l, hl, A, B, rfl⟩ := h a b ⟨hab, hc⟩
    have hl' := isPiece_starEdge_of_pair hab he hw hM (A := A) (B := B) (by simpa using hl)
    rcases hu with rfl | rfl
    · exact ⟨_, isArc_reverse hl', B.reverse ++ [b], A.reverse, by simp⟩
    · exact ⟨_, hl', A ++ [a], B, by simp⟩
  by_cases hu : u = w
  · subst hu
    exact hnew hut
  by_cases ht : t = w
  · subst ht
    obtain ⟨l, hl, hl'⟩ := hnew hut.symm
    exact ⟨_, isArc_reverse hl, List.reverse_infix.2 hl'⟩
  obtain ⟨hS, hne⟩ := (isWallEdge_starEdge_of_ne hu ht).1 hut
  obtain ⟨l, hl, hl'⟩ := h u t hS
  by_cases h1 : [a, b] <:+: l
  · exact key hl hl' hne h1
  by_cases h2 : [b, a] <:+: l
  · obtain ⟨l₁, h3, h4⟩ := key (isArc_reverse hl) (List.reverse_infix.2 hl')
      (by rwa [Finset.pair_comm t u]) (List.reverse_infix.2 h2)
    exact ⟨_, isArc_reverse h3, List.reverse_infix.2 h4⟩
  refine ⟨l, ⟨hl.1, List.isChain_iff_forall_rel_of_append_cons_cons.2 ?_, hl.2.2⟩, hl'⟩
  rintro x y A B rfl
  have hxy := (List.isChain_append_cons_cons.1 hl.2.1).2.1
  have hx : x ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hxy.mem_faces (by simp))
  have hy : y ≠ w := fun h => hw (h ▸ mem_vertices_of_mem hxy.mem_faces (by simp))
  refine (isWallEdge_starEdge_of_ne hx hy).2 ⟨hxy, fun hs => ?_⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at hs
  rcases hs with ⟨rfl | rfl, rfl | rfl⟩
  exacts [hab rfl, h1 ⟨A, B, by simp⟩, h2 ⟨A, B, by simp⟩, hab rfl]

end Star

end Supplements
