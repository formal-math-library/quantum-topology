import Canon.Lemmas.RibbonDiagram.Sweep.Pairing

/-!
# No circles without crossings

Of two open strands of one arc, the left one is directed upwards and the right one downwards;
so a cap, which finds a strand directed downwards on its left, never closes an arc on itself.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- Induction along a sweep, the row of open strands being split at the place of the event. -/
theorem Reach.induction_split {P : List (LinkStrand C) × LinkState C → Prop}
    (init : P ([], (0, [], fun a => a, [], true)))
    (cross : ∀ (o : Bool) (pre : List (LinkStrand C)) (a b : LinkStrand C)
      (post : List (LinkStrand C)) (s : LinkState C) (r : RegionState),
      Reach (pre ++ a :: b :: post, s) r → P (pre ++ a :: b :: post, s) →
      P (pre ++ (LinkState.cross o a b s).1 :: (LinkState.cross o a b s).2.1 :: post,
        (LinkState.cross o a b s).2.2))
    (curl : ∀ (o : Bool) (pre : List (LinkStrand C)) (a : LinkStrand C)
      (post : List (LinkStrand C)) (s : LinkState C) (r : RegionState),
      Reach (pre ++ a :: post, s) r → P (pre ++ a :: post, s) →
      P (pre ++ (LinkState.curl o a s).1 :: post, (LinkState.curl o a s).2))
    (cup : ∀ (V : C) (pre post : List (LinkStrand C)) (s : LinkState C) (r : RegionState),
      Reach (pre ++ post, s) r → P (pre ++ post, s) →
      P (pre ++ (s.fresh, V, true) :: (s.fresh, V, false) :: post,
        (s.fresh + 1, s.crossings, s.name, s.circles, s.ok)))
    (cap : ∀ (pre : List (LinkStrand C)) (a b : LinkStrand C) (post : List (LinkStrand C))
      (s : LinkState C) (r : RegionState), Reach (pre ++ a :: b :: post, s) r →
      a.2.2 = false → b.2.2 = true → P (pre ++ a :: b :: post, s) →
      P (if s.name a.1 = s.name b.1 then
          (pre ++ post, (s.fresh, s.crossings, s.name, s.circles ++ [(a.2.1, b.2.2)], s.ok))
        else (pre ++ post, (s.fresh, s.crossings,
          fun y => if s.name y = s.name b.1 then s.name a.1 else s.name y, s.circles, s.ok))))
    {x : List (LinkStrand C) × LinkState C} {r : RegionState} (h : Reach x r) : P x := by
  induction h with
  | init => exact init
  | @step x r e h hfit ih =>
    obtain ⟨row, s⟩ := x
    have key : ∀ p, p ≤ row.length → row = row.take p ++ row.drop p ∧ (row.take p).length = p :=
      fun p hp => ⟨(List.take_append_drop p row).symm, List.length_take_of_le hp⟩
    cases e with
    | cross p o =>
      have hp : p + 1 < row.length := hfit
      obtain ⟨e, hlen⟩ := key p (by omega)
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hp] at e
      rw [e] at h ih ⊢
      have := cross o _ _ _ _ s r h ih
      rwa [← draw_cross_append, hlen] at this
    | curl p o =>
      have hp : p < row.length := hfit
      obtain ⟨e, hlen⟩ := key p (by omega)
      rw [List.drop_eq_getElem_cons hp] at e
      rw [e] at h ih ⊢
      have := curl o _ _ _ s r h ih
      rwa [← draw_curl_append, hlen] at this
    | cup p V =>
      have hp : p ≤ row.length := hfit
      obtain ⟨e, hlen⟩ := key p hp
      rw [e] at h ih ⊢
      have := cup V _ _ s r h ih
      rwa [← draw_cup_append, hlen] at this
    | cap p =>
      obtain ⟨a, b, ha, hb, hau, hbu⟩ := hfit
      obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hp', rfl⟩ := List.getElem?_eq_some_iff.mp hb
      change p < row.length at hp
      change p + 1 < row.length at hp'
      obtain ⟨e, hlen⟩ := key p (by omega)
      rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hp'] at e
      rw [e] at h ih ⊢
      have := cap _ _ _ _ s r h hau hbu ih
      rwa [← draw_cap_append, hlen] at this

/-- Strands of new arcs, put anywhere in the row, keep the order of the ends of every arc. -/
theorem pairwise_up_insert {nm : ℕ → ℕ} {f : ℕ} {pre mid post : List (LinkStrand C)}
    (h : (pre ++ post).Pairwise fun u v => nm u.1 = nm v.1 → u.2.2 = true ∧ v.2.2 = false)
    (hmid : mid.Pairwise fun u v => nm u.1 = nm v.1 → u.2.2 = true ∧ v.2.2 = false)
    (hold : ∀ u ∈ pre ++ post, nm u.1 < f) (hnew : ∀ v ∈ mid, f ≤ nm v.1) :
    (pre ++ (mid ++ post)).Pairwise fun u v =>
      nm u.1 = nm v.1 → u.2.2 = true ∧ v.2.2 = false := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp h
  have hne : ∀ u ∈ pre ++ post, ∀ v ∈ mid, nm u.1 ≠ nm v.1 :=
    fun u hu v hv => ((hold u hu).trans_le (hnew v hv)).ne
  refine List.pairwise_append.mpr ⟨h1, List.pairwise_append.mpr ⟨hmid, h2, ?_⟩, ?_⟩
  · intro u hu v hv huv
    exact absurd huv.symm (hne v (List.mem_append_right _ hv) u hu)
  · intro u hu v hv huv
    rcases List.mem_append.mp hv with hv | hv
    · exact absurd huv (hne u (List.mem_append_left _ hu) v hv)
    · exact h3 u hu v hv huv

/-- A cap that joins the arcs of a strand directed downwards and of the strand directed upwards
on its right keeps the order of the ends of every arc. -/
theorem pairwise_up_cap {nm : ℕ → ℕ} {pre post : List (LinkStrand C)} {a b : LinkStrand C}
    (h : (pre ++ a :: b :: post).Pairwise fun u v =>
      nm u.1 = nm v.1 → u.2.2 = true ∧ v.2.2 = false)
    (ha : a.2.2 = false) (hb : b.2.2 = true) :
    (pre ++ post).Pairwise fun u v =>
      (if nm u.1 = nm b.1 then nm a.1 else nm u.1) =
        (if nm v.1 = nm b.1 then nm a.1 else nm v.1) → u.2.2 = true ∧ v.2.2 = false := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨h1, ⟨⟨-, hapost⟩, hbpost, h2⟩, h3⟩ := h
  have hpre : ∀ u ∈ pre, nm u.1 ≠ nm b.1 := fun u hu e => by
    have := ((h3 u hu).2.1 e).2
    rw [hb] at this
    exact absurd this (by decide)
  have hpost : ∀ v ∈ post, nm v.1 ≠ nm a.1 := fun v hv e => by
    have := (hapost v hv e.symm).1
    rw [ha] at this
    exact absurd this (by decide)
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine h1.imp_of_mem fun {u v} hu hv huv e => huv ?_
    rwa [if_neg (hpre u hu), if_neg (hpre v hv)] at e
  · refine h2.imp_of_mem fun {u v} hu hv huv e => huv ?_
    by_cases hu' : nm u.1 = nm b.1 <;> by_cases hv' : nm v.1 = nm b.1
    · exact hu'.trans hv'.symm
    · rw [if_pos hu', if_neg hv'] at e
      exact absurd e.symm (hpost v hv)
    · rw [if_neg hu', if_pos hv'] at e
      exact absurd e (hpost u hu)
    · rwa [if_neg hu', if_neg hv'] at e
  · intro u hu v hv e
    rw [if_neg (hpre u hu)] at e
    by_cases hv' : nm v.1 = nm b.1
    · rw [if_pos hv'] at e
      exact ⟨((h3 u hu).1 e).1, (hbpost v hv hv'.symm).2⟩
    · rw [if_neg hv'] at e
      exact (h3 u hu).2.2 v hv e

/-- Of two open strands of one arc, the left one is directed upwards and the right one
downwards: the statement for the pairs of strands of the row. -/
theorem Reach.pairwise_up {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) :
    x.1.Pairwise fun u v => x.2.name u.1 = x.2.name v.1 → u.2.2 = true ∧ v.2.2 = false := by
  refine Reach.induction_split (P := fun x => x.1.Pairwise fun u v =>
    x.2.name u.1 = x.2.name v.1 → u.2.2 = true ∧ v.2.2 = false) ?_ ?_ ?_ ?_ ?_ h
  · exact List.Pairwise.nil
  · intro o pre a b post s r hr ih
    have hsub : (pre ++ post).Sublist (pre ++ a :: b :: post) :=
      (List.Sublist.refl pre).append ((List.sublist_cons_self b post).cons a)
    have e0 : s.name s.fresh = s.fresh := hr.paired.1 _ le_rfl
    have e1 : s.name (s.fresh + 1) = s.fresh + 1 := hr.paired.1 _ (Nat.le_succ _)
    exact pairwise_up_insert (nm := s.name) (f := s.fresh)
      (mid := [(s.fresh + 1, b.2), (s.fresh, a.2)]) (ih.sublist hsub) (by simp [e0, e1])
      (fun u hu => hr.name_lt (hr.strand_lt (hsub.subset hu))) (by simp [e0, e1])
  · intro o pre a post s r hr ih
    have hsub : (pre ++ post).Sublist (pre ++ a :: post) :=
      (List.Sublist.refl pre).append (List.sublist_cons_self a post)
    have e1 : s.name (s.fresh + 1) = s.fresh + 1 := hr.paired.1 _ (Nat.le_succ _)
    exact pairwise_up_insert (nm := s.name) (f := s.fresh) (mid := [(s.fresh + 1, a.2)])
      (ih.sublist hsub) (List.pairwise_singleton _ _)
      (fun u hu => hr.name_lt (hr.strand_lt (hsub.subset hu))) (by simp [e1])
  · intro V pre post s r hr ih
    have e0 : s.name s.fresh = s.fresh := hr.paired.1 _ le_rfl
    exact pairwise_up_insert (nm := s.name) (f := s.fresh)
      (mid := [(s.fresh, V, true), (s.fresh, V, false)]) ih (by simp)
      (fun u hu => hr.name_lt (hr.strand_lt hu)) (by simp [e0])
  · intro pre a b post s r hr ha hb ih
    by_cases hab : s.name a.1 = s.name b.1
    · rw [if_pos hab]
      exact ih.sublist ((List.Sublist.refl pre).append ((List.sublist_cons_self b post).cons a))
    · rw [if_neg hab]
      exact pairwise_up_cap ih ha hb

/-- A strand directed downwards and the strand on its right lie on two arcs. -/
theorem Reach.name_ne_of_down {pre post : List (LinkStrand C)} {a b : LinkStrand C}
    {s : LinkState C} {r : RegionState} (h : Reach (pre ++ a :: b :: post, s) r)
    (ha : a.2.2 = false) : s.name a.1 ≠ s.name b.1 := by
  intro e
  have hp := h.pairwise_up
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
  have := (hp.2.1.1.1 e).1
  rw [ha] at this
  exact absurd this (by decide)

/-- No cap closes a circle without crossings. -/
theorem Reach.circles {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) : x.2.circles = [] := by
  refine Reach.induction_split (P := fun x => x.2.circles = []) rfl ?_ ?_ ?_ ?_ h
  · exact fun o pre a b post s r _ ih => ih
  · exact fun o pre a post s r _ ih => ih
  · exact fun V pre post s r _ ih => ih
  · intro pre a b post s r hr ha hb ih
    rw [if_neg (hr.name_ne_of_down ha)]
    exact ih

/-- The arc of an open strand has another end: at an open strand with the opposite direction,
or at a crossing. -/
theorem exists_other_end {s : LinkState C} {l : List (LinkStrand C)}
    (h : Paired s (l : Multiset (LinkStrand C))) {a : LinkStrand C} (ha : a ∈ l) :
    (∃ w ∈ l, s.name w.1 = s.name a.1 ∧ w.2.2 = !a.2.2) ∨
      ∃ k ∈ s.crossings, ∃ i : ZMod 4,
        s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = s.name a.1 := by
  obtain ⟨-, -, -, hpair⟩ := h
  have hmem : (s.name a.1, !a.2.2) ∈ ends s l :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨a, Multiset.mem_coe.mpr ha, rfl⟩))
  have hmem' : (s.name a.1, a.2.2) ∈ ends s l := by
    cases hb : a.2.2 <;> rw [hb] at hmem
    · exact (hpair _).mp hmem
    · exact (hpair _).mpr hmem
  rcases Multiset.mem_add.mp hmem' with hk | hw
  · right
    obtain ⟨k, hk, hek⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hk)
    simp only [ends4, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hek
    rcases hek with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨k, hk, 0, e.symm⟩
    · exact ⟨k, hk, 1, e.symm⟩
    · exact ⟨k, hk, 2, e.symm⟩
    · exact ⟨k, hk, 3, e.symm⟩
  · left
    obtain ⟨w, hw, hew⟩ := Multiset.mem_map.mp hw
    refine ⟨w, Multiset.mem_coe.mp hw, congrArg Prod.fst hew, ?_⟩
    have h2 : (!w.2.2) = a.2.2 := congrArg Prod.snd hew
    rw [← h2, Bool.not_not]

/-- Every arc numbered so far ends at an open strand or at a crossing. -/
theorem Reach.exists_end_crossing {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) : ∀ c < x.2.fresh, (∃ u ∈ x.1, x.2.name u.1 = x.2.name c) ∨
      ∃ k ∈ x.2.crossings, ∃ i : ZMod 4,
        x.2.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = x.2.name c := by
  refine Reach.induction_split (P := fun x => ∀ c < x.2.fresh,
    (∃ u ∈ x.1, x.2.name u.1 = x.2.name c) ∨ ∃ k ∈ x.2.crossings, ∃ i : ZMod 4,
      x.2.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = x.2.name c) ?_ ?_ ?_ ?_ ?_ h
  · exact fun c hc => absurd hc (Nat.not_lt_zero c)
  · intro o pre a b post s r hr ih c hc
    change c < s.fresh + 2 at hc
    change (∃ u ∈ pre ++ (s.fresh + 1, b.2) :: (s.fresh, a.2) :: post, s.name u.1 = s.name c) ∨
      ∃ k ∈ s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)], ∃ i : ZMod 4,
        s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = s.name c
    by_cases h0 : c = s.fresh
    · exact Or.inl ⟨(s.fresh, a.2), by simp, by rw [h0]⟩
    by_cases h1 : c = s.fresh + 1
    · exact Or.inl ⟨(s.fresh + 1, b.2), by simp, by rw [h1]⟩
    rcases ih c (show c < s.fresh by omega) with ⟨u, hu, hn⟩ | ⟨k, hk, i, hn⟩
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl ⟨u, List.mem_append_left _ hu, hn⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), 0, hn⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), 1, hn⟩
          · exact Or.inl ⟨u, by simp [hu], hn⟩
    · exact Or.inr ⟨k, List.mem_append_left _ hk, i, hn⟩
  · intro o pre a post s r hr ih c hc
    change c < s.fresh + 2 at hc
    change (∃ u ∈ pre ++ (s.fresh + 1, a.2) :: post, s.name u.1 = s.name c) ∨
      ∃ k ∈ s.crossings ++ [(a, (s.fresh, a.2), s.fresh, s.fresh + 1, o)], ∃ i : ZMod 4,
        s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = s.name c
    by_cases h0 : c = s.fresh
    · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), 1, by rw [h0]; rfl⟩
    by_cases h1 : c = s.fresh + 1
    · exact Or.inl ⟨(s.fresh + 1, a.2), by simp, by rw [h1]⟩
    rcases ih c (show c < s.fresh by omega) with ⟨u, hu, hn⟩ | ⟨k, hk, i, hn⟩
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl ⟨u, List.mem_append_left _ hu, hn⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), 0, hn⟩
        · exact Or.inl ⟨u, by simp [hu], hn⟩
    · exact Or.inr ⟨k, List.mem_append_left _ hk, i, hn⟩
  · intro V pre post s r hr ih c hc
    change c < s.fresh + 1 at hc
    change (∃ u ∈ pre ++ (s.fresh, V, true) :: (s.fresh, V, false) :: post,
      s.name u.1 = s.name c) ∨ ∃ k ∈ s.crossings, ∃ i : ZMod 4,
        s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = s.name c
    by_cases h0 : c = s.fresh
    · exact Or.inl ⟨(s.fresh, V, true), by simp, by rw [h0]⟩
    rcases ih c (show c < s.fresh by omega) with ⟨u, hu, hn⟩ | hk
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl ⟨u, List.mem_append_left _ hu, hn⟩
      · exact Or.inl ⟨u, by simp [hu], hn⟩
    · exact Or.inr hk
  · intro pre a b post s r hr ha hb ih
    have hab : s.name a.1 ≠ s.name b.1 := hr.name_ne_of_down ha
    rw [if_neg hab]
    intro c hc
    change c < s.fresh at hc
    change (∃ u ∈ pre ++ post, (if s.name u.1 = s.name b.1 then s.name a.1 else s.name u.1) =
        if s.name c = s.name b.1 then s.name a.1 else s.name c) ∨
      ∃ k ∈ s.crossings, ∃ i : ZMod 4,
        (if s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = s.name b.1 then s.name a.1
          else s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i)) =
        if s.name c = s.name b.1 then s.name a.1 else s.name c
    have hother : s.name c = s.name a.1 ∨ s.name c = s.name b.1 →
        (∃ u ∈ pre ++ post, (if s.name u.1 = s.name b.1 then s.name a.1 else s.name u.1) =
          if s.name c = s.name b.1 then s.name a.1 else s.name c) ∨
        ∃ k ∈ s.crossings, ∃ i : ZMod 4,
          (if s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) = s.name b.1 then s.name a.1
            else s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i)) =
          if s.name c = s.name b.1 then s.name a.1 else s.name c := by
      intro hc'
      have hc'' : (if s.name c = s.name b.1 then s.name a.1 else s.name c) = s.name a.1 := by
        rcases hc' with hc' | hc'
        · rw [if_neg (hc'.trans_ne hab), hc']
        · rw [if_pos hc']
      rw [hc'']
      rcases exists_other_end hr.paired (a := a) (by simp) with ⟨w, hw, hn, hup⟩ | ⟨k, hk, i, hn⟩
      · left
        have hwa : w ≠ a := fun e => by
          rw [e, ha] at hup
          exact absurd hup (by decide)
        have hwb : w ≠ b := fun e => hab (by rw [← hn, e])
        refine ⟨w, ?_, by rw [hn, if_neg hab]⟩
        rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ hw
        · rcases List.mem_cons.mp hw with e | hw
          · exact absurd e hwa
          · rcases List.mem_cons.mp hw with e | hw
            · exact absurd e hwb
            · exact List.mem_append_right _ hw
      · exact Or.inr ⟨k, hk, i, by rw [hn, if_neg hab]⟩
    rcases ih c hc with ⟨u, hu, hn⟩ | ⟨k, hk, i, hn⟩
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inl ⟨u, List.mem_append_left _ hu, by rw [hn]⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hother (Or.inl hn.symm)
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact hother (Or.inr hn.symm)
          · exact Or.inl ⟨u, List.mem_append_right _ hu, by rw [hn]⟩
    · exact Or.inr ⟨k, hk, i, by rw [hn]⟩

/-- The arc at a place of a crossing of the picture is the arc at a dart. -/
theorem exists_arcAt_eq {s : LinkState C} {k : LinkCrossing C} (hk : k ∈ s.crossings)
    (i : ZMod 4) : ∃ d, s.arcAt d = s.name (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i) := by
  obtain ⟨n, rfl⟩ := List.mem_iff_get.mp hk
  exact ⟨(n, i), rfl⟩

/-- Every arc numbered so far ends at an open strand or at a dart. -/
theorem Reach.exists_end {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) {a : ℕ} (ha : a < x.2.fresh) :
    (∃ b ∈ x.1, x.2.name b.1 = x.2.name a) ∨ ∃ d, x.2.arcAt d = x.2.name a := by
  rcases h.exists_end_crossing a ha with hb | ⟨k, hk, i, hn⟩
  · exact Or.inl hb
  · obtain ⟨d, hd⟩ := exists_arcAt_eq hk i
    exact Or.inr ⟨d, hd.trans hn⟩

end RibbonDiagramB
