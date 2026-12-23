import Canon.Lemmas.StateCircles.Basic

/-!
# Loops of a smoothing of genus zero split simultaneously

Let `a`, `b` be the two smoothings of a family of crossings, in the language of
`Canon.Lemmas.StateCircles.Basic`, and write `s T` for the number of circles of the state that
smooths the crossings in `T` by `a` and all others by `b`.  A set `U` of crossings is a *state of
genus zero* when the state `U` and the complementary state have together `n + 2κ` circles, the
largest possible number; for a diagram in the plane such a state is given by a checkerboard
colouring, its circles and those of the complementary state being the faces.

Assume that a state of genus zero exists.  Then

* `StateCircles.IsSmoothingPair.numCircles_insert_ne`: switching one crossing always changes the
  number of circles;
* `StateCircles.IsSmoothingPair.numCircles_union_of_pure`: if the crossings of a set `S` all lie in
  `U`, or all lie outside `U`, and switching any single one of them raises the number of circles by
  one, then switching all of them raises it by the number of elements of `S`;
* `StateCircles.IsSmoothingPair.numCircles_of_loops`: if switching any single crossing of `S` in
  the all-`b` state raises the number of circles by one, and crossings of `S` that meet a common
  all-`b` circle lie on the same side of `U`, then `s S = s ∅ + |S|`.
-/

namespace StateCircles

variable {H C : Type*} {α a b : H → H} {cr : H → C}

section Graph

variable [DecidableEq C]

omit [DecidableEq C] in
/-- The state graph grows with its set of edges. -/
theorem graphSetoid_mono {T T' : Finset C} (hT : T ⊆ T') :
    graphSetoid α a b cr T ≤ graphSetoid α a b cr T' := by
  refine Setoid.eqvGen_mono ?_
  rintro p q ⟨d, hd, hp, hq⟩
  exact ⟨d, hT hd, hp, hq⟩

/-- An edge whose removal from a state graph disconnects it also disconnects every smaller graph
that contains it. -/
theorem IsSmoothingPair.numComponents_erase_of_subset [Finite H] (h : IsSmoothingPair α a b cr)
    {T T' : Finset C} (hT : T ⊆ T') {y : C} (hy : y ∈ T)
    (hb : numComponentsB α a b cr (T'.erase y) = numComponentsB α a b cr T' + 1) :
    numComponentsB α a b cr (T.erase y) = numComponentsB α a b cr T + 1 := by
  have hy' : y ∈ T' := hT hy
  by_cases hd : ∃ d, cr d = y
  · obtain ⟨d, hd⟩ := hd
    have e' := h.graphSetoid_insert (T'.erase y) hd
    rw [Finset.insert_erase hy'] at e'
    have e := h.graphSetoid_insert (T.erase y) hd
    rw [Finset.insert_erase hy] at e
    obtain ⟨ε', _, hε', hc'⟩ := Setoid.exists_card_quotient_sup_ofPair
      (graphSetoid α a b cr (T'.erase y)) (Quotient.mk'' d : Quotient (circleSetoid α b))
      (Quotient.mk'' (a d))
    obtain ⟨ε, hε1, hε, hc⟩ := Setoid.exists_card_quotient_sup_ofPair
      (graphSetoid α a b cr (T.erase y)) (Quotient.mk'' d : Quotient (circleSetoid α b))
      (Quotient.mk'' (a d))
    unfold numComponentsB at hb ⊢
    rw [e'] at hb
    rw [e]
    have h1 : ε' ≠ 0 := by omega
    have h2 : ¬ graphSetoid α a b cr (T.erase y) (Quotient.mk'' d) (Quotient.mk'' (a d)) :=
      fun hr => h1 (hε'.mpr (graphSetoid_mono (Finset.erase_subset_erase y hT) hr))
    have h3 : ε ≠ 0 := fun h0 => h2 (hε.mp h0)
    omega
  · have hc : ∀ d, cr d ≠ y := fun d hd' => hd ⟨d, hd'⟩
    have e' := graphSetoid_insert_of_forall_ne (α := α) (a := a) (b := b) (T := T'.erase y) hc
    rw [Finset.insert_erase hy'] at e'
    unfold numComponentsB at hb
    rw [e'] at hb
    omega

/-- Removing a set of edges each of which disconnects the state graph raises the number of
components by the number of edges removed. -/
theorem IsSmoothingPair.numComponents_sdiff [Finite H] (h : IsSmoothingPair α a b cr)
    (T S : Finset C) (hS : S ⊆ T)
    (hb : ∀ y ∈ S, numComponentsB α a b cr (T.erase y) = numComponentsB α a b cr T + 1) :
    numComponentsB α a b cr (T \ S) = numComponentsB α a b cr T + S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
    have hS' : S ⊆ T := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hS' fun z hz => hb z (Finset.mem_insert_of_mem hz)
    have hyT : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hS (Finset.mem_insert_self y S), hy⟩
    have key := h.numComponents_erase_of_subset (Finset.sdiff_subset : T \ S ⊆ T) hyT
      (hb y (Finset.mem_insert_self y S))
    rw [Finset.sdiff_insert, key, ih', Finset.card_insert_of_notMem hy]
    omega

end Graph

/-- The connected components of a diagram do not depend on the order of the two smoothings. -/
theorem connSetoid_comm (α a b : H → H) : connSetoid α b a = connSetoid α a b := by
  apply le_antisymm
  · refine Setoid.eqvGen_le ?_
    rintro x y (h | h | h)
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
  · refine Setoid.eqvGen_le ?_
    rintro x y (h | h | h)
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))

section GenusZero

variable [DecidableEq C] [Fintype C] [Finite H]

/-- In genus zero, switching back a set of crossings each of which alone would raise the number of
circles by one raises it by the number of crossings switched. -/
theorem IsSmoothingPair.numCircles_sdiff_of_genus_zero (h : IsSmoothingPair α a b cr)
    (hg : numCircles α a + numCircles α b =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α a b)))
    (T S : Finset C) (hS : S ⊆ T)
    (hb : ∀ y ∈ S, numCircles α (statePairing a b cr (T.erase y)) =
      numCircles α (statePairing a b cr T) + 1) :
    numCircles α (statePairing a b cr (T \ S)) =
      numCircles α (statePairing a b cr T) + S.card := by
  have f := h.numCircles_add_eq hg
  have hk : ∀ y ∈ S, numComponentsB α a b cr (T.erase y) = numComponentsB α a b cr T + 1 := by
    intro y hy
    have h1 := f (T.erase y)
    have h2 := f T
    have h3 := hb y hy
    have h4 := Finset.card_erase_of_mem (hS hy)
    have h5 : 0 < T.card := Finset.card_pos.mpr ⟨y, hS hy⟩
    omega
  have h1 := h.numComponents_sdiff T S hS hk
  have h2 := f (T \ S)
  have h3 := f T
  have h4 := Finset.card_sdiff_add_card_eq_card hS
  omega

/-- In genus zero, switching a set of crossings each of which alone would raise the number of
circles by one raises it by the number of crossings switched. -/
theorem IsSmoothingPair.numCircles_union_of_genus_zero (h : IsSmoothingPair α a b cr)
    (hg : numCircles α a + numCircles α b =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α a b)))
    (T S : Finset C) (hS : Disjoint S T)
    (hb : ∀ y ∈ S, numCircles α (statePairing a b cr (insert y T)) =
      numCircles α (statePairing a b cr T) + 1) :
    numCircles α (statePairing a b cr (T ∪ S)) =
      numCircles α (statePairing a b cr T) + S.card := by
  have hg' : numCircles α b + numCircles α a =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α b a)) := by
    rw [connSetoid_comm, ← hg, add_comm]
  have e : ∀ V : Finset C, statePairing b a cr Vᶜ = statePairing a b cr V := fun V =>
    statePairing_compl V
  have hS' : S ⊆ Tᶜ := fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hS hx)
  have key := h.symm.numCircles_sdiff_of_genus_zero hg' Tᶜ S hS' (by
    intro y hy
    have e1 : Tᶜ.erase y = (insert y T)ᶜ := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, not_or]
    rw [e1, e, e]
    exact hb y hy)
  have e2 : Tᶜ \ S = (T ∪ S)ᶜ := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union, not_or]
  rw [e2, e, e] at key
  exact key

omit [Fintype C] [Finite H] in
/-- Sorting the two smoothings by a set `U` of crossings, into the state `U` and the complementary
state, gives again a pair of smoothings. -/
theorem IsSmoothingPair.resort (h : IsSmoothingPair α a b cr) (U : Finset C) :
    IsSmoothingPair α (statePairing a b cr U) (statePairing b a cr U) cr where
  α_α := h.α_α
  α_ne := h.α_ne
  a_a := h.statePairing_statePairing U
  a_ne := h.statePairing_ne U
  b_b := h.symm.statePairing_statePairing U
  b_ne := h.symm.statePairing_ne U
  a_b d := by
    by_cases hd : cr d ∈ U
    · rw [statePairing_of_mem (a := b) (b := a) hd,
        statePairing_of_mem (a := a) (b := b) (d := b d) (by rwa [h.cr_b]),
        statePairing_of_mem (a := a) (b := b) hd,
        statePairing_of_mem (a := b) (b := a) (d := a d) (by rwa [h.cr_a]), h.a_b]
    · rw [statePairing_of_notMem (a := b) (b := a) hd,
        statePairing_of_notMem (a := a) (b := b) (d := a d) (by rwa [h.cr_a]),
        statePairing_of_notMem (a := a) (b := b) hd,
        statePairing_of_notMem (a := b) (b := a) (d := b d) (by rwa [h.cr_b]), h.a_b]
  cr_a := h.cr_statePairing U
  cr_b := h.symm.cr_statePairing U
  fibre d d' hd' := by
    by_cases hd : cr d ∈ U
    · rw [statePairing_of_mem (a := b) (b := a) hd,
        statePairing_of_mem (a := a) (b := b) (d := b d) (by rwa [h.cr_b]),
        statePairing_of_mem (a := a) (b := b) hd]
      exact h.fibre d d' hd'
    · rw [statePairing_of_notMem (a := b) (b := a) hd,
        statePairing_of_notMem (a := a) (b := b) (d := a d) (by rwa [h.cr_a]),
        statePairing_of_notMem (a := a) (b := b) hd]
      rcases h.fibre d d' hd' with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (h1.trans (h.a_b d))))

omit [Finite H] in
/-- A state of the sorted pair of smoothings is a state of the original pair. -/
theorem statePairing_resort (U T : Finset C) :
    statePairing (statePairing a b cr U) (statePairing b a cr U) cr T =
      statePairing a b cr (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) := by
  funext d
  by_cases hT : cr d ∈ T <;> by_cases hU : cr d ∈ U <;>
    simp [statePairing, hT, hU]

omit [DecidableEq C] [Fintype C] [Finite H] in
/-- Sorting the two smoothings by a set of crossings does not change the connected components of
the diagram. -/
theorem connSetoid_resort [DecidableEq C] (U : Finset C) :
    connSetoid α (statePairing a b cr U) (statePairing b a cr U) = connSetoid α a b := by
  apply le_antisymm
  · refine Setoid.eqvGen_le ?_
    rintro x y (h | h | h)
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · by_cases hx : cr x ∈ U
      · rw [statePairing_of_mem hx] at h
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
      · rw [statePairing_of_notMem hx] at h
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))
    · by_cases hx : cr x ∈ U
      · rw [statePairing_of_mem hx] at h
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h))
      · rw [statePairing_of_notMem hx] at h
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
  · refine Setoid.eqvGen_le ?_
    rintro x y (h | h | h)
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · by_cases hx : cr x ∈ U
      · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ?_))
        rw [statePairing_of_mem hx]
        exact h
      · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_))
        rw [statePairing_of_notMem hx]
        exact h
    · by_cases hx : cr x ∈ U
      · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_))
        rw [statePairing_of_mem hx]
        exact h
      · refine Relation.EqvGen.rel _ _ (Or.inr (Or.inl ?_))
        rw [statePairing_of_notMem hx]
        exact h

/-- **Crossings on one side.** Let `U` be a state of genus zero, `T` a state and `S` a set of
crossings outside `T` that all lie in `U` or all lie outside `U`.  If switching any single crossing
of `S` raises the number of circles of `T` by one, then switching all of them raises it by the
number of elements of `S`. -/
theorem IsSmoothingPair.numCircles_union_of_pure (h : IsSmoothingPair α a b cr) (U : Finset C)
    (hU : numCircles α (statePairing a b cr U) + numCircles α (statePairing b a cr U) =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α a b)))
    (T S : Finset C) (hS : Disjoint S T) (hpure : (∀ y ∈ S, y ∈ U) ∨ ∀ y ∈ S, y ∉ U)
    (hb : ∀ y ∈ S, numCircles α (statePairing a b cr (insert y T)) =
      numCircles α (statePairing a b cr T) + 1) :
    numCircles α (statePairing a b cr (T ∪ S)) =
      numCircles α (statePairing a b cr T) + S.card := by
  have hg : numCircles α (statePairing a b cr U) + numCircles α (statePairing b a cr U) =
      Fintype.card C +
        2 * Nat.card (Quotient (connSetoid α (statePairing a b cr U) (statePairing b a cr U))) := by
    rw [connSetoid_resort, hU]
  have hW : ∀ V : Finset C, statePairing a b cr V =
      statePairing (statePairing a b cr U) (statePairing b a cr U) cr
        (Finset.univ.filter fun c => (c ∈ V ↔ c ∈ U)) := by
    intro V
    rw [statePairing_resort]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hST : ∀ y ∈ S, y ∉ T := fun y hy => Finset.disjoint_left.mp hS hy
  rcases hpure with hin | hout
  · have key := (h.resort U).numCircles_union_of_genus_zero hg
      (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) S (by
        rw [Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
        exact hST y hy (hy'.mpr (hin y hy))) (by
        intro y hy
        have e1 : insert y (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) =
            Finset.univ.filter fun c => (c ∈ insert y T ↔ c ∈ U) := by
          ext c
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hc : c = y
          · subst hc
            simp [hin c hy]
          · simp [hc]
        rw [e1, ← hW, ← hW]
        exact hb y hy)
    have e2 : (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) ∪ S =
        Finset.univ.filter fun c => (c ∈ T ∪ S ↔ c ∈ U) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c ∈ S
      · simp [hc, hin c hc]
      · simp [hc]
    rw [e2, ← hW, ← hW] at key
    exact key
  · have key := (h.resort U).numCircles_sdiff_of_genus_zero hg
      (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) S (by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hT => absurd hT (hST y hy), fun hU' => absurd hU' (hout y hy)⟩) (by
        intro y hy
        have e1 : (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)).erase y =
            Finset.univ.filter fun c => (c ∈ insert y T ↔ c ∈ U) := by
          ext c
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and]
          by_cases hc : c = y
          · subst hc
            simp [hout c hy]
          · simp [hc]
        rw [e1, ← hW, ← hW]
        exact hb y hy)
    have e2 : (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) \ S =
        Finset.univ.filter fun c => (c ∈ T ∪ S ↔ c ∈ U) := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c ∈ S
      · simp [hc, hout c hc]
      · simp [hc]
    rw [e2, ← hW, ← hW] at key
    exact key

/-- **Merge or split.** When a state of genus zero exists, switching one crossing of any state
changes its number of circles. -/
theorem IsSmoothingPair.numCircles_insert_ne (h : IsSmoothingPair α a b cr) (U : Finset C)
    (hU : numCircles α (statePairing a b cr U) + numCircles α (statePairing b a cr U) =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α a b)))
    (T : Finset C) {y : C} (hy : y ∉ T) :
    numCircles α (statePairing a b cr (insert y T)) ≠ numCircles α (statePairing a b cr T) := by
  have hg : numCircles α (statePairing a b cr U) + numCircles α (statePairing b a cr U) =
      Fintype.card C +
        2 * Nat.card (Quotient (connSetoid α (statePairing a b cr U) (statePairing b a cr U))) := by
    rw [connSetoid_resort, hU]
  have hW : ∀ V : Finset C, statePairing a b cr V =
      statePairing (statePairing a b cr U) (statePairing b a cr U) cr
        (Finset.univ.filter fun c => (c ∈ V ↔ c ∈ U)) := by
    intro V
    rw [statePairing_resort]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have f := (h.resort U).numCircles_add_eq hg
  have f1 := f (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U))
  have f2 := f (Finset.univ.filter fun c => (c ∈ insert y T ↔ c ∈ U))
  rw [← hW] at f1 f2
  by_cases hyU : y ∈ U
  · have e1 : (Finset.univ.filter fun c => (c ∈ insert y T ↔ c ∈ U)) =
        insert y (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)) := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c = y
      · subst hc
        simp [hyU]
      · simp [hc]
    have e2 : y ∉ Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hiff => hy (hiff.mpr hyU)
    rw [e1, Finset.card_insert_of_notMem e2] at f2
    omega
  · have e1 : (Finset.univ.filter fun c => (c ∈ insert y T ↔ c ∈ U)) =
        (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)).erase y := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c = y
      · subst hc
        simp [hyU]
      · simp [hc]
    have e2 : y ∈ Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hT => absurd hT hy, fun hU' => absurd hU' hyU⟩
    have e3 := Finset.card_erase_of_mem e2
    have e4 : 0 < (Finset.univ.filter fun c => (c ∈ T ↔ c ∈ U)).card := Finset.card_pos.mpr ⟨y, e2⟩
    rw [e1] at f2
    omega

omit [DecidableEq C] [Fintype C] [Finite H] in
/-- A circle of a smoothing is also a circle of every smoothing that agrees with it on the darts
of that circle. -/
theorem circleSetoid_of_agree {τ τ' : H → H} {d : H}
    (hag : ∀ x, circleSetoid α τ d x → τ' x = τ x) {x y : H}
    (hxy : circleSetoid α τ x y) : circleSetoid α τ d x → circleSetoid α τ' x y := by
  induction hxy with
  | rel x y hr =>
    intro hx
    rcases hr with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
      rw [hag x hx]
  | refl x => exact fun _ => (circleSetoid α τ').refl' x
  | symm x y hxy ih =>
    intro hy
    exact (circleSetoid α τ').symm' (ih ((circleSetoid α τ).trans' hy ((circleSetoid α τ).symm' hxy)))
  | trans x y z hxy _ ih1 ih2 =>
    intro hx
    exact (circleSetoid α τ').trans' (ih1 hx) (ih2 ((circleSetoid α τ).trans' hx hxy))

omit [Fintype C] [Finite H] in
/-- If the two arcs of a state at the crossing `y` lie on one circle, the circles of the state
switched at `y` refine those of the state. -/
theorem IsSmoothingPair.circleSetoid_insert_le (h : IsSmoothingPair α a b cr) {T : Finset C}
    {y : C} {d : H} (hd : cr d = y) (hy : y ∉ T)
    (hloop : circleSetoid α (statePairing a b cr T) d (a d)) :
    circleSetoid α (statePairing a b cr (insert y T)) ≤ circleSetoid α (statePairing a b cr T) := by
  have hb : ∀ x, cr x = y → circleSetoid α (statePairing a b cr T) x (b x) := by
    intro x hx
    refine Relation.EqvGen.rel _ _ (Or.inr ?_)
    rw [statePairing_of_notMem (by rw [hx]; exact hy)]
  have hbd : cr (b d) = y := (h.cr_b d).trans hd
  have had : cr (a d) = y := (h.cr_a d).trans hd
  have h1 : circleSetoid α (statePairing a b cr T) (b d) (a (b d)) := by
    refine Setoid.trans' _ (Setoid.symm' _ (hb d hd)) (Setoid.trans' _ hloop ?_)
    rw [h.a_b]
    exact hb (a d) had
  refine Setoid.eqvGen_le ?_
  rintro x z (rfl | rfl)
  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · by_cases hx : cr x = y
    · rw [statePairing_of_mem (by rw [hx]; exact Finset.mem_insert_self y T)]
      rcases h.fibre d x (hx.trans hd.symm) with rfl | rfl | rfl | rfl
      · exact hloop
      · rw [h.a_a]
        exact Setoid.symm' _ hloop
      · exact h1
      · rw [h.a_a]
        exact Setoid.symm' _ h1
    · rw [statePairing_insert_of_ne hx]
      exact Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- **Loops split simultaneously.** Let `U` be a state of genus zero and `S` a set of crossings
such that switching any single crossing of `S` in the all-`b` state raises the number of circles
by one, and such that two crossings of `S` meeting a common all-`b` circle both lie in `U` or both
lie outside `U`.  Then the state that smooths exactly the crossings of `S` by `a` has `|S|` circles
more than the all-`b` state. -/
theorem IsSmoothingPair.numCircles_of_loops (h : IsSmoothingPair α a b cr) (U : Finset C)
    (hU : numCircles α (statePairing a b cr U) + numCircles α (statePairing b a cr U) =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α a b)))
    (S : Finset C)
    (hloop : ∀ y ∈ S, numCircles α (statePairing a b cr {y}) = numCircles α b + 1)
    (hside : ∀ d d', cr d ∈ S → cr d' ∈ S → circleSetoid α b d d' → (cr d ∈ U ↔ cr d' ∈ U)) :
    numCircles α (statePairing a b cr S) = numCircles α b + S.card := by
  have h0 : statePairing a b cr ∅ = b := statePairing_empty
  -- the crossings of `S` inside `U`
  have step1 : numCircles α (statePairing a b cr (S.filter fun y => y ∈ U)) =
      numCircles α b + (S.filter fun y => y ∈ U).card := by
    have key := h.numCircles_union_of_pure U hU ∅ (S.filter fun y => y ∈ U)
      (Finset.disjoint_empty_right _) (Or.inl fun y hy => (Finset.mem_filter.mp hy).2) (by
        intro y hy
        rw [h0]
        exact hloop y (Finset.mem_filter.mp hy).1)
    rw [Finset.empty_union, h0] at key
    exact key
  -- a crossing of `S` outside `U` still splits a circle after these have been switched
  have step2 : ∀ y ∈ S.filter fun y => y ∉ U,
      numCircles α (statePairing a b cr (insert y (S.filter fun y => y ∈ U))) =
        numCircles α (statePairing a b cr (S.filter fun y => y ∈ U)) + 1 := by
    intro y hy
    obtain ⟨hyS, hyU⟩ := Finset.mem_filter.mp hy
    have hl := hloop y hyS
    obtain ⟨d, hd⟩ : ∃ d, cr d = y := by
      by_contra hne
      have e := statePairing_insert_of_forall_ne (a := a) (b := b) (T := (∅ : Finset C))
        (c := y) (fun d hd' => hne ⟨d, hd'⟩)
      rw [h0] at e
      have e' : statePairing a b cr {y} = b := e
      rw [e'] at hl
      omega
    have hl0 : circleSetoid α b d (a d) := by
      by_contra hn
      have sw := (h.switch (T := ∅) (Finset.notMem_empty y) hd).2.2 (by rw [h0]; exact hn)
      rw [h0] at sw
      have e' : statePairing a b cr (insert y ∅) = statePairing a b cr {y} := rfl
      rw [e'] at sw
      omega
    have hag : ∀ x, circleSetoid α b d x →
        statePairing a b cr (S.filter fun y => y ∈ U) x = b x := by
      intro x hx
      refine statePairing_of_notMem fun hx1 => ?_
      obtain ⟨hxS, hxU⟩ := Finset.mem_filter.mp hx1
      have := hside d x (by rw [hd]; exact hyS) hxS hx
      rw [hd] at this
      exact hyU (this.mpr hxU)
    have hl1 : circleSetoid α (statePairing a b cr (S.filter fun y => y ∈ U)) d (a d) :=
      circleSetoid_of_agree hag hl0 ((circleSetoid α b).refl' d)
    have hyS1 : y ∉ S.filter fun y => y ∈ U := fun hy1 => hyU (Finset.mem_filter.mp hy1).2
    have hle := Setoid.card_quotient_le_of_le (h.circleSetoid_insert_le hd hyS1 hl1)
    have hne := h.numCircles_insert_ne U hU (S.filter fun y => y ∈ U) hyS1
    have hup := h.numCircles_insert_le (S.filter fun y => y ∈ U) y
    unfold numCircles at hne hup ⊢
    omega
  have step3 := h.numCircles_union_of_pure U hU (S.filter fun y => y ∈ U)
    (S.filter fun y => y ∉ U) (by
      rw [Finset.disjoint_left]
      intro y hy hy'
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy').2)
    (Or.inr fun y hy => (Finset.mem_filter.mp hy).2) step2
  rw [Finset.filter_union_filter_not_eq, step1] at step3
  have hcard := Finset.card_filter_add_card_filter_not (s := S) (fun y => y ∈ U)
  omega

end GenusZero

end StateCircles
