import Canon.Lemmas.WFoam.SKTG.Generation.Cases

/-!
# Connected nets

Every connected net with one or two tangle ends and without closed components has a property
that holds for the six nets and is closed under the operations. The proof removes a loop or a
bigon, and shortens a cycle by a flip when there is none.

## Main results

* `WFoamB.SKTG.Seeded.admits_of_connected`.
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {P : Skeleton → Prop}

namespace Net

/-- An edge joins two legs of one vertex. -/
def HasLoop (U : Net) : Prop :=
  ∃ (u : ℕ) (i j : Leg), u < U.fams.length ∧ i ≠ j ∧
    s(End.leg u i, End.leg u j) ∈ U.pairs.map edge

/-- Two edges join the same two vertices. -/
def HasBigon (U : Net) : Prop :=
  ∃ (u w : ℕ) (i₁ i₂ j₁ j₂ : Leg), u < U.fams.length ∧ w < U.fams.length ∧ u ≠ w ∧ i₁ ≠ i₂ ∧
    s(End.leg u i₁, End.leg w j₁) ∈ U.pairs.map edge ∧
    s(End.leg u i₂, End.leg w j₂) ∈ U.pairs.map edge

/-- An edge joins two different vertices. -/
def Neighbours (U : Net) (u w : ℕ) : Prop :=
  u ≠ w ∧ u < U.fams.length ∧ w < U.fams.length ∧
    ∃ l l', s(End.leg u l, End.leg w l') ∈ U.pairs.map edge

theorem Neighbours.symm {U : Net} {u w : ℕ} (h : U.Neighbours u w) : U.Neighbours w u := by
  obtain ⟨h1, h2, h3, l, l', he⟩ := h
  exact ⟨h1.symm, h3, h2, l', l, Sym2.eq_swap ▸ he⟩

/-- A cycle of neighbours through at least three different vertices. -/
def IsCycle (U : Net) (c : List ℕ) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ (c ++ c.take 1).IsChain U.Neighbours

theorem exists_third {i j : Leg} (h : i ≠ j) : ∃ l : Leg, l ≠ i ∧ l ≠ j := by
  revert i j
  decide

theorem exists_perm {a b c : Leg} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (a' b' c' : Leg)
    (h' : a' ≠ b' ∧ a' ≠ c' ∧ b' ≠ c' := by decide) :
    ∃ π : Equiv.Perm Leg, π a = a' ∧ π b = b' ∧ π c = c' := by
  revert a b c a' b' c'
  decide +kernel

/-- The three different legs of a vertex are all its legs. -/
theorem leg_cases {a b c : Leg} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (l : Leg) : l = a ∨ l = b ∨ l = c := by
  revert a b c l
  decide

theorem WF.leg_mem {U : Net} (hU : U.WF) {v : ℕ} (hv : v < U.fams.length) (l : Leg) :
    End.leg v l ∈ ports U.pairs :=
  hU.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨v, List.mem_range.2 hv, by fin_cases l <;> simp⟩)))

theorem WF.tangle_mem {U : Net} (hU : U.WF) {i : ℕ} (hi : i < U.ends) :
    End.tangle i ∈ ports U.pairs :=
  hU.symm.subset (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_range.2 hi))))

/-- A set of ends is closed when it contains with each end its partner and the legs at its
vertex. -/
theorem closed_step {U : Net} (hU : U.WF) {S : End → Prop}
    (hp : ∀ a, S a → ∃ b, s(a, b) ∈ U.pairs.map edge ∧ S b)
    (hv : ∀ v l l', S (End.leg v l) → S (End.leg v l')) (a b : End) (ha : S a)
    (hab : Adjacent U.pairs a b) : S b := by
  rcases hab with hab | ⟨v, l, l', rfl, rfl⟩
  · obtain ⟨b', hb', hS⟩ := hp a ha
    exact (hU.edge_unique hab hb').1 ▸ hS
  · exact hv v l l' ha

/-- The edges of two different ends that are not joined are different. -/
theorem edge_ne {a b c d : End} (h₁ : a ≠ c) (h₂ : a ≠ d) : s(a, b) ≠ s(c, d) := fun h => by
  rcases Sym2.eq_iff.1 h with ⟨e, -⟩ | ⟨e, -⟩
  exacts [h₁ e, h₂ e]

theorem leg_ne_leg {u w : ℕ} (h : u ≠ w) (l l' : Leg) : End.leg u l ≠ End.leg w l' :=
  fun e => h (leg_inj.1 e).1

theorem leg_ne_leg' (u : ℕ) {l l' : Leg} (h : l ≠ l') : End.leg u l ≠ End.leg u l' :=
  fun e => h (leg_inj.1 e).2

end Net

open Net

section

variable {k M : ℕ} {fs : List Bool} {L : List (End × End)}

/-- A connected net with a loop. -/
theorem Seeded.admits_of_loop (hP : Seeded P) (hk : k = 1 ∨ k = 2) (ih : AdmitsSize P k M)
    (hM : fs.length = M + 2) (hU : Net.WF ⟨k, fs, L, 0⟩) (hc : Connected ⟨k, fs, L, 0⟩)
    (h : HasLoop ⟨k, fs, L, 0⟩) : Admits P ⟨k, fs, L, 0⟩ := by
  obtain ⟨u, i, j, hu, hij, he⟩ := h
  simp only at hu he
  rw [hM] at hu
  obtain ⟨i₃, h3i, h3j⟩ := exists_third hij
  obtain ⟨x, hx⟩ := exists_edge (hU.leg_mem (v := u) (by simpa [hM] using hu) i₃)
  have hk0 : 0 < k := by omega
  have hux : ∀ l, x ≠ End.leg u l := fun l e => by
    subst e
    rcases leg_cases ⟨hij, h3i.symm, h3j.symm⟩ l with rfl | rfl | rfl
    · exact absurd (leg_inj.1 (hU.edge_unique (Sym2.eq_swap ▸ hx) he).1).2 h3j
    · exact absurd (leg_inj.1 (hU.edge_unique (Sym2.eq_swap ▸ hx) (Sym2.eq_swap ▸ he)).1).2 h3i
    · exact (hU.edge_unique hx hx).2 rfl
  rcases hU.bound (mem_ports_of_edge hx).2 with ⟨t, ht, rfl⟩ | ⟨w, hw, l₂, rfl⟩
  · exfalso
    obtain ⟨z, hz, hzu⟩ : ∃ z < M + 2, z ≠ u :=
      ⟨if u = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
    set S : End → Prop := fun e => e = End.tangle t ∨ ∃ l, e = End.leg u l with hS
    have := hc.mem_of_closed (S := S) (closed_step hU ?_ ?_)
      (hU.leg_mem (v := u) (by simpa [hM] using hu) i)
      (hU.leg_mem (v := z) (by simpa [hM] using hz) 0) (Or.inr ⟨i, rfl⟩)
    · rcases this with h | ⟨l, h⟩
      · exact Sum.inl_ne_inr h.symm
      · exact hzu (leg_inj.1 h).1
    · rintro e (rfl | ⟨l, rfl⟩)
      · exact ⟨_, Sym2.eq_swap ▸ hx, Or.inr ⟨_, rfl⟩⟩
      · rcases leg_cases ⟨hij, h3i.symm, h3j.symm⟩ l with rfl | rfl | rfl
        · exact ⟨_, he, Or.inr ⟨_, rfl⟩⟩
        · exact ⟨_, Sym2.eq_swap ▸ he, Or.inr ⟨_, rfl⟩⟩
        · exact ⟨_, hx, Or.inl rfl⟩
    · rintro v l l' (h | ⟨m, h⟩)
      · exact absurd h.symm fun e => Sum.inl_ne_inr e
      · exact Or.inr ⟨l', by rw [(leg_inj.1 h).1]⟩
  · simp only [hM] at hw
    have huw : u ≠ w := fun e => hux l₂ (by rw [e])
    obtain ⟨l₁, h12⟩ : ∃ l₁, l₁ ≠ l₂ := exists_ne l₂
    obtain ⟨l₀, h01, h02⟩ := exists_third h12
    obtain ⟨a, ha⟩ := exists_edge (hU.leg_mem (v := w) (by simpa [hM] using hw) l₁)
    obtain ⟨b, hb⟩ := exists_edge (hU.leg_mem (v := w) (by simpa [hM] using hw) l₀)
    have ha2 : a ≠ End.leg w l₂ := fun e => by
      subst e
      exact leg_ne_leg huw.symm _ _ (hU.edge_unique (Sym2.eq_swap ▸ ha) (Sym2.eq_swap ▸ hx)).1
    have ha0 : a ≠ End.leg w l₀ := fun e => by
      subst e
      set S : End → Prop := fun e => ∃ l, e = End.leg u l ∨ e = End.leg w l with hS
      have key := hc.mem_of_closed (S := S) (closed_step hU ?_ ?_)
        (hU.leg_mem (v := u) (by simpa [hM] using hu) i) (hU.tangle_mem (i := 0) hk0)
        ⟨i, Or.inl rfl⟩
      · obtain ⟨l, h | h⟩ := key <;> exact Sum.inl_ne_inr h
      · rintro e ⟨l, rfl | rfl⟩
        · rcases leg_cases ⟨hij, h3i.symm, h3j.symm⟩ l with rfl | rfl | rfl
          · exact ⟨_, he, _, Or.inl rfl⟩
          · exact ⟨_, Sym2.eq_swap ▸ he, _, Or.inl rfl⟩
          · exact ⟨_, hx, _, Or.inr rfl⟩
        · rcases leg_cases ⟨h01, h02, h12⟩ l with rfl | rfl | rfl
          · exact ⟨_, Sym2.eq_swap ▸ ha, _, Or.inr rfl⟩
          · exact ⟨_, ha, _, Or.inr rfl⟩
          · exact ⟨_, Sym2.eq_swap ▸ hx, _, Or.inl rfl⟩
      · rintro v l l' ⟨m, h | h⟩
        · exact ⟨l', Or.inl (by rw [(leg_inj.1 h).1])⟩
        · exact ⟨l', Or.inr (by rw [(leg_inj.1 h).1])⟩
    obtain ⟨π, hπi, hπj, hπ3⟩ := exists_perm ⟨hij, h3i.symm, h3j.symm⟩ 0 1 2
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm ⟨h01, h02, h12⟩ 0 1 2
    obtain ⟨o, c, gs, ho, hgs, hfam, hpu, hpw, -, hcu, hcw, hsafe⟩ :=
      exists_normal hU hM hu hw huw (π, false) (σ, true)
    have key := exists_rest (L := L) (E := [(a, End.leg w l₁), (End.leg w l₀, b),
      (End.leg u i₃, End.leg w l₂), (End.leg u i, End.leg u j)]) ?_ ?_
    · obtain ⟨R, hR⟩ := key
      refine hP.admits_of_relabel hU ho (c := c) (fun v _ => ?_) ?_
      · by_cases hvu : v = u
        · subst hvu
          rw [hcu, show π.symm 1 = j from (Equiv.symm_apply_eq π).2 hπj.symm,
            show π.symm 2 = i₃ from (Equiv.symm_apply_eq π).2 hπ3.symm]
          exact fun h => absurd (leg_inj.1 (hU.edge_unique h (Sym2.eq_swap ▸ he)).1).2 h3i
        by_cases hvw : v = w
        · subst hvw
          rw [hcw, show σ.symm 1 = l₁ from (Equiv.symm_apply_eq σ).2 hσ1.symm,
            show σ.symm 2 = l₂ from (Equiv.symm_apply_eq σ).2 hσ2.symm]
          exact fun h => ha2 (hU.edge_unique ha h).1
        exact hsafe v hvu hvw
      · have hW := hU.relabel ho c
        have hcW := hc.relabel o c
        simp only [Net.relabel, hfam] at hW hcW ⊢
        refine hP.admits_tadpole (a := place o c a) (b := place o c b)
          (R := R.map (Prod.map (place o c) (place o c))) ih hgs ?_ hW hcW
        have := edges_map (place o c) hR
        simpa [hpu, hpw, hπi, hπj, hπ3, hσ0, hσ1, hσ2] using this
    · have hab : a ≠ b := fun e => by
        subst e
        exact leg_ne_leg' w h01 (hU.edge_unique (Sym2.eq_swap ▸ hb) (Sym2.eq_swap ▸ ha)).1
      have hau : ∀ l, a ≠ End.leg u l := fun l e => by
        subst e
        rcases leg_cases ⟨hij, h3i.symm, h3j.symm⟩ l with rfl | rfl | rfl
        · exact leg_ne_leg huw.symm _ _ (hU.edge_unique (Sym2.eq_swap ▸ ha) he).1
        · exact leg_ne_leg huw.symm _ _
            (hU.edge_unique (Sym2.eq_swap ▸ ha) (Sym2.eq_swap ▸ he)).1
        · exact leg_ne_leg' w h12 (hU.edge_unique (Sym2.eq_swap ▸ ha) hx).1
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true, not_false_eq_true, edge]
      refine ⟨⟨edge_ne ha0 hab, edge_ne (hau _) ha2, edge_ne (hau _) (hau _)⟩,
        ⟨edge_ne (leg_ne_leg huw.symm _ _) (leg_ne_leg' w h02),
          edge_ne (leg_ne_leg huw.symm _ _) (leg_ne_leg huw.symm _ _)⟩,
        edge_ne (leg_ne_leg' u h3i) (leg_ne_leg' u h3j)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, edge]
      exact ⟨Sym2.eq_swap ▸ ha, hb, hx, he⟩

/-- A connected net with a bigon and without loops. -/
theorem Seeded.admits_of_bigon (hP : Seeded P) (hk : k = 1 ∨ k = 2) (ih : AdmitsSize P k M)
    (hM : fs.length = M + 2) (hU : Net.WF ⟨k, fs, L, 0⟩) (hc : Connected ⟨k, fs, L, 0⟩)
    (hl : ¬HasLoop ⟨k, fs, L, 0⟩) (h : HasBigon ⟨k, fs, L, 0⟩) :
    Admits P ⟨k, fs, L, 0⟩ := by
  obtain ⟨u, w, i₁, i₂, j₁, j₂, hu, hw, huw, hi, h₁, h₂⟩ := h
  simp only at hu hw h₁ h₂
  rw [hM] at hu hw
  have hj : j₁ ≠ j₂ := fun e => by
    subst e
    exact leg_ne_leg' u hi (hU.edge_unique (Sym2.eq_swap ▸ h₁) (Sym2.eq_swap ▸ h₂)).1
  obtain ⟨i₃, h31, h32⟩ := exists_third hi
  obtain ⟨j₃, g31, g32⟩ := exists_third hj
  obtain ⟨a, ha⟩ := exists_edge (hU.leg_mem (v := u) (by simpa [hM] using hu) i₃)
  obtain ⟨b, hb⟩ := exists_edge (hU.leg_mem (v := w) (by simpa [hM] using hw) j₃)
  have hau : ∀ l, a ≠ End.leg u l := fun l e => by
    subst e
    by_cases hl3 : i₃ = l
    · subst hl3
      exact (hU.edge_unique ha ha).2 rfl
    · exact hl ⟨u, i₃, l, by simpa [hM] using hu, hl3, ha⟩
  have hbw : ∀ l, b ≠ End.leg w l := fun l e => by
    subst e
    by_cases hl3 : j₃ = l
    · subst hl3
      exact (hU.edge_unique hb hb).2 rfl
    · exact hl ⟨w, j₃, l, by simpa [hM] using hw, hl3, hb⟩
  have hab : a ≠ End.leg w j₃ := fun e => by
    subst e
    set S : End → Prop := fun e => ∃ l, e = End.leg u l ∨ e = End.leg w l with hS
    have hk0 : 0 < k := by omega
    have key := hc.mem_of_closed (S := S) (closed_step hU ?_ ?_)
      (hU.leg_mem (v := u) (by simpa [hM] using hu) i₁) (hU.tangle_mem (i := 0) hk0)
      ⟨i₁, Or.inl rfl⟩
    · obtain ⟨l, h | h⟩ := key <;> exact Sum.inl_ne_inr h
    · rintro e ⟨l, rfl | rfl⟩
      · rcases leg_cases ⟨hi, h31.symm, h32.symm⟩ l with rfl | rfl | rfl
        exacts [⟨_, h₁, _, Or.inr rfl⟩, ⟨_, h₂, _, Or.inr rfl⟩, ⟨_, ha, _, Or.inr rfl⟩]
      · rcases leg_cases ⟨hj, g31.symm, g32.symm⟩ l with rfl | rfl | rfl
        exacts [⟨_, Sym2.eq_swap ▸ h₁, _, Or.inl rfl⟩, ⟨_, Sym2.eq_swap ▸ h₂, _, Or.inl rfl⟩,
          ⟨_, Sym2.eq_swap ▸ ha, _, Or.inl rfl⟩]
    · rintro v l l' ⟨m, h | h⟩
      · exact ⟨l', Or.inl (by rw [(leg_inj.1 h).1])⟩
      · exact ⟨l', Or.inr (by rw [(leg_inj.1 h).1])⟩
  have hbu : ∀ l, b ≠ End.leg u l := fun l e => by
    subst e
    rcases leg_cases ⟨hi, h31.symm, h32.symm⟩ l with rfl | rfl | rfl
    · exact leg_ne_leg' w g31 (hU.edge_unique (Sym2.eq_swap ▸ hb) h₁).1
    · exact leg_ne_leg' w g32 (hU.edge_unique (Sym2.eq_swap ▸ hb) h₂).1
    · exact hab (hU.edge_unique ha (Sym2.eq_swap ▸ hb)).1
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm ⟨h31, h32, hi⟩ 0 1 2
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm ⟨g31, g32, hj⟩ 0 2 1
  obtain ⟨o, c, gs, ho, hgs, hfam, hpu, hpw, -, hcu, hcw, hsafe⟩ :=
    exists_normal hU hM hu hw huw (π, false) (σ, true)
  have key := exists_rest (L := L) (E := [(a, End.leg u i₃), (End.leg w j₃, b),
    (End.leg u i₂, End.leg w j₂), (End.leg u i₁, End.leg w j₁)]) ?_ ?_
  · obtain ⟨R, hR⟩ := key
    refine hP.admits_of_relabel hU ho (c := c) (fun v _ hh => ?_) ?_
    · by_cases hvu : v = u
      · subst hvu
        rw [hcu] at hh
        exact hl ⟨v, _, _, by simpa [hM] using hu,
          fun e => absurd (π.symm.injective e) (by decide), hh⟩
      by_cases hvw : v = w
      · subst hvw
        rw [hcw] at hh
        exact hl ⟨v, _, _, by simpa [hM] using hw,
          fun e => absurd (σ.symm.injective e) (by decide), hh⟩
      exact hsafe v hvu hvw hh
    · have hW := hU.relabel ho c
      have hcW := hc.relabel o c
      simp only [Net.relabel, hfam] at hW hcW ⊢
      refine hP.admits_bigon (a := place o c a) (b := place o c b)
        (R := R.map (Prod.map (place o c) (place o c))) ih hgs ?_ hW hcW
      have := edges_map (place o c) hR
      simpa [hpu, hpw, hπ0, hπ1, hπ2, hσ0, hσ1, hσ2] using this
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true, edge, Sym2.eq_swap (a := a)]
    refine ⟨⟨edge_ne (leg_ne_leg huw _ _) (hbu _).symm,
        edge_ne (leg_ne_leg' u h32) (leg_ne_leg huw _ _),
        edge_ne (leg_ne_leg' u h31) (leg_ne_leg huw _ _)⟩,
      ⟨edge_ne (leg_ne_leg huw.symm _ _) (leg_ne_leg' w g32),
        edge_ne (leg_ne_leg huw.symm _ _) (leg_ne_leg' w g31)⟩,
      edge_ne (leg_ne_leg' u hi.symm) (leg_ne_leg huw _ _)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, edge]
    exact ⟨Sym2.eq_swap ▸ ha, hb, h₂, h₁⟩

/-- A connected net without loops and bigons has a cycle. -/
theorem Net.exists_cycle (hk : k = 1 ∨ k = 2) (hM : fs.length = M + 2)
    (hU : Net.WF ⟨k, fs, L, 0⟩) (hl : ¬HasLoop ⟨k, fs, L, 0⟩) (hb : ¬HasBigon ⟨k, fs, L, 0⟩) :
    ∃ c, IsCycle ⟨k, fs, L, 0⟩ c := by
  set U : Net := ⟨k, fs, L, 0⟩
  set Bad : ℕ → Prop := fun u => ∃ l l' i i', l ≠ l' ∧
    s(End.leg u l, End.tangle i) ∈ L.map edge ∧ s(End.leg u l', End.tangle i') ∈ L.map edge
  have hnd : ∀ {u l i l'}, s(End.leg u l, End.tangle i) ∈ L.map edge →
      s(End.leg u l', End.tangle i) ∈ L.map edge → l = l' := fun h h' =>
    (leg_inj.1 (hU.edge_unique (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ h')).1).2
  have htan : ∀ {u l i}, s(End.leg u l, End.tangle i) ∈ L.map edge → i < k := fun h => by
    rcases hU.bound (mem_ports_of_edge h).2 with ⟨j, hj, e⟩ | ⟨v, -, m, e⟩
    · exact (Sum.inl.inj e) ▸ hj
    · exact absurd e fun e => Sum.inl_ne_inr e
  have hbad : ∀ {p}, Bad p → ∀ u l i, s(End.leg u l, End.tangle i) ∈ L.map edge → u = p := by
    rintro p ⟨l₀, l₁, i₀, i₁, hl01, h₀, h₁⟩ u l i h
    have := htan h₀
    have := htan h₁
    have := htan h
    have hne : i₀ ≠ i₁ := fun e => hl01 (hnd h₀ (e ▸ h₁))
    obtain rfl | rfl : i = i₀ ∨ i = i₁ := by omega
    · exact (leg_inj.1 (hU.edge_unique (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ h₀)).1).1
    · exact (leg_inj.1 (hU.edge_unique (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ h₁)).1).1
  have two : ∀ u < M + 2, ¬Bad u → ∃ x y, x ≠ y ∧ ¬Bad x ∧ ¬Bad y ∧
      U.Neighbours u x ∧ U.Neighbours u y := by
    intro u hu hgood
    have hu' : u < fs.length := by omega
    set To : Leg → ℕ → Prop := fun l x => ∃ l', s(End.leg u l, End.leg x l') ∈ L.map edge
    have hto : ∀ l, (∃ x, To l x) ∨ ∃ i, s(End.leg u l, End.tangle i) ∈ L.map edge := fun l => by
      obtain ⟨e, he⟩ := exists_edge (hU.leg_mem hu' l)
      rcases hU.bound (mem_ports_of_edge he).2 with ⟨i, -, rfl⟩ | ⟨x, -, l', rfl⟩
      exacts [Or.inr ⟨i, he⟩, Or.inl ⟨x, l', he⟩]
    have hnb : ∀ {l x}, To l x → U.Neighbours u x := by
      rintro l x ⟨l', he⟩
      have hxu : u ≠ x := fun e => by
        subst e
        exact hl ⟨u, l, l', hu', fun e => (hU.edge_unique he he).2 (by rw [e]), he⟩
      refine ⟨hxu, hu', ?_, l, l', he⟩
      rcases hU.bound (mem_ports_of_edge he).2 with ⟨i, -, e⟩ | ⟨v, hv, m, e⟩
      · exact absurd e.symm fun e => Sum.inl_ne_inr e
      · exact (leg_inj.1 e).1 ▸ hv
    have hne : ∀ {l l' x y}, l ≠ l' → To l x → To l' y → x ≠ y := by
      rintro l l' x y hll ⟨m, hm⟩ ⟨m', hm'⟩ rfl
      exact hb ⟨u, x, l, l', m, m', hu', (hnb ⟨m, hm⟩).2.2.1, (hnb ⟨m, hm⟩).1, hll, hm, hm'⟩
    by_cases hp : ∃ p, Bad p
    · obtain ⟨p, hp⟩ := hp
      have hto' : ∀ l, ∃ x, To l x := fun l =>
        (hto l).resolve_right fun ⟨i, hi⟩ => hgood (hbad hp u l i hi ▸ hp)
      choose x hx using hto'
      obtain ⟨l, l', hll, h, h'⟩ : ∃ l l', l ≠ l' ∧ x l ≠ p ∧ x l' ≠ p := by
        by_cases h0 : x 0 = p
        · exact ⟨1, 2, by decide, fun e => hne (by decide) (hx 0) (hx 1) (h0.trans e.symm),
            fun e => hne (by decide) (hx 0) (hx 2) (h0.trans e.symm)⟩
        by_cases h1 : x 1 = p
        · exact ⟨0, 2, by decide, h0,
            fun e => hne (by decide) (hx 1) (hx 2) (h1.trans e.symm)⟩
        exact ⟨0, 1, by decide, h0, h1⟩
      have huniq : ∀ {q}, Bad q → q = p := fun ⟨a, b, i, j, hab, ha, hb'⟩ => hbad hp _ a i ha
      exact ⟨x l, x l', hne hll (hx l) (hx l'), fun hq => h (huniq hq), fun hq => h' (huniq hq),
        hnb (hx l), hnb (hx l')⟩
    · have hto' : ∀ l l', l ≠ l' → (∃ x, To l x) ∨ ∃ x, To l' x := fun l l' hll => by
        rcases hto l with h | ⟨i, hi⟩
        · exact Or.inl h
        rcases hto l' with h | ⟨i', hi'⟩
        · exact Or.inr h
        exact absurd ⟨l, l', i, i', hll, hi, hi'⟩ hgood
      obtain ⟨l, l', hll, ⟨x, hx⟩, y, hy⟩ :
          ∃ l l', l ≠ l' ∧ (∃ x, To l x) ∧ ∃ y, To l' y := by
        by_cases h0 : ∃ x, To 0 x
        · rcases hto' 1 2 (by decide) with h | h
          exacts [⟨0, 1, by decide, h0, h⟩, ⟨0, 2, by decide, h0, h⟩]
        exact ⟨1, 2, by decide, (hto' 0 1 (by decide)).resolve_left h0,
          (hto' 0 2 (by decide)).resolve_left h0⟩
      exact ⟨x, y, hne hll hx hy, fun h => hp ⟨x, h⟩, fun h => hp ⟨y, h⟩, hnb hx, hnb hy⟩
  have close : ∀ (p : List ℕ) {u : ℕ} {rest : List ℕ} {i : ℕ} (hi : i < p.length),
      p = u :: rest → p.Nodup → p.IsChain U.Neighbours → 2 ≤ i → U.Neighbours p[i] u →
      ∃ c, IsCycle U c := fun p u rest i hi hp hn hch h2 hadj => by
    refine ⟨p.take (i + 1), ?_, hn.sublist (List.take_sublist _ _), ?_⟩
    · rw [List.length_take]
      omega
    · have h1 : (p.take (i + 1)).take 1 = [u] := by subst hp; simp
      rw [h1]
      refine (hch.take _).append (List.isChain_singleton _) fun x hx y hy => ?_
      rw [List.getLast?_take, if_neg (by omega)] at hx
      simp [List.getElem?_eq_getElem hi] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hadj
  have grow : ∀ (m : ℕ) (p : List ℕ), p.length + m = M + 3 → p ≠ [] → p.Nodup →
      p.IsChain U.Neighbours → (∀ v ∈ p, v < M + 2 ∧ ¬Bad v) → ∃ c, IsCycle U c := by
    intro m
    induction m with
    | zero =>
      intro p hlen _ hn _ hp
      have := (List.subperm_of_subset (l₂ := List.range (M + 2)) hn
        fun v hv => List.mem_range.2 (hp v hv).1).length_le
      simp only [List.length_range] at this
      omega
    | succ m ih =>
      rintro (_ | ⟨u, rest⟩) hlen hne hn hch hp
      · exact absurd rfl hne
      obtain ⟨x, y, hxy, hx, hy, hux, huy⟩ := two u (hp u List.mem_cons_self).1
        (hp u List.mem_cons_self).2
      have ext : ∀ z, ¬Bad z → U.Neighbours u z → z ∉ u :: rest → ∃ c, IsCycle U c :=
        fun z hz huz hzp => ih (z :: u :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
          (by simp) (List.nodup_cons.2 ⟨hzp, hn⟩)
          (List.isChain_cons_cons.2 ⟨huz.symm, hch⟩)
          (fun v hv => (List.mem_cons.1 hv).elim
            (fun e => e ▸ ⟨hM ▸ huz.2.2.1, hz⟩) (hp v))
      by_cases hxp : x ∈ u :: rest
      swap
      · exact ext x hx hux hxp
      by_cases hyp : y ∈ u :: rest
      swap
      · exact ext y hy huy hyp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyp
      have hi0 : i ≠ 0 := fun e => by subst e; exact hux.1 rfl
      have hj0 : j ≠ 0 := fun e => by subst e; exact huy.1 rfl
      have hij : i ≠ j := fun e => by subst e; exact hxy rfl
      by_cases h2 : 2 ≤ i
      · exact close _ hi rfl hn hch h2 hux.symm
      · exact close _ hj rfl hn hch (by omega) huy.symm
  obtain ⟨u, hu, hgood⟩ : ∃ u < M + 2, ¬Bad u := by
    by_cases h0 : Bad 0
    · refine ⟨1, by omega, fun h1 => ?_⟩
      obtain ⟨l, -, i, -, -, hi, -⟩ := h1
      exact absurd (hbad h0 1 l i hi) (by decide)
    · exact ⟨0, by omega, h0⟩
  exact grow (M + 2) [u] (by simp; omega) (by simp) (List.nodup_singleton u)
    (List.isChain_singleton u) (by simpa using And.intro hu hgood)

/-- A connected net with a cycle, by induction on the length of the cycle. -/
theorem Seeded.admits_of_cycle (hP : Seeded P) (hk : k = 1 ∨ k = 2) (ih : AdmitsSize P k M) :
    ∀ (n : ℕ) {fs : List Bool} {L : List (End × End)} (c : List ℕ), c.length = n →
      fs.length = M + 2 → Net.WF ⟨k, fs, L, 0⟩ → Connected ⟨k, fs, L, 0⟩ →
      IsCycle ⟨k, fs, L, 0⟩ c → Admits P ⟨k, fs, L, 0⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro fs L cyc hlen hM hU hc hcyc
  by_cases hl : HasLoop ⟨k, fs, L, 0⟩
  · exact hP.admits_of_loop hk ih hM hU hc hl
  by_cases hb : HasBigon ⟨k, fs, L, 0⟩
  · exact hP.admits_of_bigon hk ih hM hU hc hl hb
  obtain ⟨h3, hnd, hch⟩ := hcyc
  match cyc, h3 with
  | u₁ :: B :: A :: rest, _ =>
  obtain ⟨z, tl, hz⟩ : ∃ z tl, rest ++ [u₁] = z :: tl := by cases rest <;> simp
  have hch' : (u₁ :: B :: A :: (rest ++ [u₁])).IsChain (Neighbours ⟨k, fs, L, 0⟩) := by
    simpa using hch
  simp only [List.isChain_cons_cons, hz] at hch'
  obtain ⟨⟨h1B, hu₁, hB, l', b₁, e₁⟩, ⟨hBA, -, hA, b₂, a₀, e₂⟩, ⟨hAz, -, hzlt, a₁, lz, e₃⟩,
    hchz⟩ := hch'
  simp only at hu₁ hB hA hzlt e₁ e₂ e₃
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, h1A, h1r⟩, ⟨-, hBr⟩, hAr, hrest⟩ := hnd
  have hzB : z ≠ B ∧ z ≠ A := by
    have : z ∈ rest ++ [u₁] := hz ▸ List.mem_cons_self
    rcases List.mem_append.1 this with h | h
    · exact ⟨fun e => hBr (e ▸ h), fun e => hAr (e ▸ h)⟩
    · rw [List.mem_singleton.1 h]
      exact ⟨h1B, h1A⟩
  have hb12 : b₁ ≠ b₂ := fun e => by
    subst e
    exact leg_ne_leg h1A _ _ (hU.edge_unique (Sym2.eq_swap ▸ e₁) e₂).1
  have ha01 : a₀ ≠ a₁ := fun e => by
    subst e
    exact leg_ne_leg hzB.1 _ _ (hU.edge_unique e₃ (Sym2.eq_swap ▸ e₂)).1
  obtain ⟨b₀, hb01, hb02⟩ := exists_third hb12
  obtain ⟨a₂, ha20, ha21⟩ := exists_third ha01
  obtain ⟨r, er⟩ := exists_edge (hU.leg_mem hB b₀)
  obtain ⟨y, ey⟩ := exists_edge (hU.leg_mem hA a₂)
  have hloop : ∀ {v l x}, v < fs.length → s(End.leg v l, x) ∈ L.map edge → ∀ l', x ≠ End.leg v l' :=
    fun {v l x} hv hx l' e => hl ⟨v, l, l', hv, fun e' => (hU.edge_unique hx hx).2 (e' ▸ e.symm),
      e ▸ hx⟩
  have hbig : ∀ {l l'}, l ≠ b₂ → s(End.leg B l, End.leg A l') ∉ L.map edge := fun {l l'} hl' h =>
    hb ⟨B, A, l, b₂, l', a₀, hB, hA, hBA, hl', h, e₂⟩
  have hlowR : ∀ l', r ≠ End.leg B l' ∧ r ≠ End.leg A l' := fun l' =>
    ⟨hloop hB er l', fun e => hbig hb02 (e ▸ er)⟩
  have hlowY : ∀ l', y ≠ End.leg B l' ∧ y ≠ End.leg A l' := fun l' =>
    ⟨fun e => by
      subst e
      have h := Sym2.eq_swap ▸ ey
      by_cases hl' : l' = b₂
      · subst hl'
        exact ha20 (leg_inj.1 (hU.edge_unique h e₂).1).2
      · exact hbig hl' h,
      hloop hA ey l'⟩
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm ⟨ha01, ha20.symm, ha21.symm⟩ 0 1 2
  obtain ⟨σ, hσ1, hσ2, hσ0⟩ := exists_perm ⟨hb12, hb01.symm, hb02.symm⟩ 1 2 0
  rw [hM] at hA hB
  obtain ⟨o, c, gs, ho, hgs, hfam, hpA, hpB, hidx, hcA, hcB, hsafe⟩ :=
    exists_normal hU hM hA hB hBA.symm (π, true) (σ, true)
  have key := exists_rest (L := L) (E := [(End.leg u₁ l', End.leg B b₁),
    (End.leg z lz, End.leg A a₁), (y, End.leg A a₂), (End.leg A a₀, End.leg B b₂),
    (End.leg B b₀, r)]) ?_ ?_
  · obtain ⟨R, hR⟩ := key
    refine hP.admits_of_relabel hU ho (c := c) (fun v _ hh => ?_) ?_
    · by_cases hvA : v = A
      · subst hvA
        rw [hcA] at hh
        exact hl ⟨v, _, _, by simpa [hM] using hA,
          fun e => absurd (π.symm.injective e) (by decide), hh⟩
      by_cases hvB : v = B
      · subst hvB
        rw [hcB] at hh
        exact hl ⟨v, _, _, by simpa [hM] using hB,
          fun e => absurd (σ.symm.injective e) (by decide), hh⟩
      exact hsafe v hvA hvB hh
    have hW := hU.relabel ho c
    have hcW := hc.relabel o c
    simp only [Net.relabel, hfam] at hW hcW ⊢
    set L' := L.map (Prod.map (place o c) (place o c))
    set x₁ := place o c (End.leg u₁ l')
    set x₂ := place o c (End.leg z lz)
    set y' := place o c y
    set r' := place o c r
    set R' := R.map (Prod.map (place o c) (place o c))
    have hL : (L'.map edge).Perm (((x₁, End.leg (M + 1) 1) :: (x₂, End.leg M 1) ::
        (y', End.leg M 2) :: (End.leg M 0, End.leg (M + 1) 2) :: (End.leg (M + 1) 0, r') ::
        R').map edge) := by
      have := edges_map (place o c) hR
      simpa [hpA, hpB, hπ0, hπ1, hπ2, hσ0, hσ1, hσ2, L', x₁, x₂, y', r', R'] using this
    have hlowW : ∀ e ∈ x₁ :: x₂ :: y' :: r' :: Net.ports R', ¬IsHigh M e := by
      intro e he ⟨l, hel⟩
      have hnd := (ports_perm_edge hL).nodup_iff.1 hW.nodup
      have hperm : (Net.ports ((x₁, End.leg (M + 1) 1) :: (x₂, End.leg M 1) ::
          (y', End.leg M 2) :: (End.leg M 0, End.leg (M + 1) 2) :: (End.leg (M + 1) 0, r') ::
          R')).Perm ([End.leg M 0, End.leg M 1, End.leg M 2, End.leg (M + 1) 0,
          End.leg (M + 1) 1, End.leg (M + 1) 2] ++ x₁ :: x₂ :: y' :: r' :: Net.ports R') := by
        rw [List.perm_iff_count]
        intro q
        simp only [ports_cons, List.cons_append, List.nil_append, List.count_cons]
        omega
      refine (List.nodup_append.1 (hperm.nodup_iff.1 hnd)).2.2 e ?_ e he rfl
      rcases hel with rfl | rfl <;> fin_cases l <;> simp
    set T : List (End × End) := (x₁, End.leg M 1) :: (x₂, End.leg M 2) ::
      (End.leg M 0, End.leg (M + 1) 1) :: (y', End.leg (M + 1) 2) ::
      (End.leg (M + 1) 0, r') :: R'
    have hTp : (Net.ports T).Perm (Net.ports L') := by
      refine List.Perm.trans ?_ (ports_perm_edge hL).symm
      rw [List.perm_iff_count]
      intro q
      simp only [T, ports_cons, List.count_cons]
      omega
    have hTW : Net.WF ⟨k, gs ++ [true, true], T, 0⟩ := hW.of_perm rfl rfl hTp
    have hlenT : (gs ++ [true, true]).length = M + 2 := by simp [hgs]
    have eA : ∀ l m, Net.Linked T (End.leg M l) (End.leg M m) := fun l m => linked_vertex M l m
    have eB : ∀ l, Net.Linked T (End.leg (M + 1) l) (End.leg M 0) := fun l =>
      (linked_vertex (M + 1) l 1).trans (linked_edge (by simp [T, edge, Sym2.eq_swap]))
    have ex₁ : Net.Linked T x₁ (End.leg M 0) :=
      (linked_edge (b := End.leg M 1) (by simp [T, edge])).trans (eA 1 0)
    have ex₂ : Net.Linked T x₂ (End.leg M 0) :=
      (linked_edge (b := End.leg M 2) (by simp [T, edge])).trans (eA 2 0)
    have ey' : Net.Linked T y' (End.leg M 0) :=
      (linked_edge (b := End.leg (M + 1) 2) (by simp [T, edge])).trans (eB 2)
    have er' : Net.Linked T r' (End.leg M 0) :=
      (linked_edge (b := End.leg (M + 1) 0) (by simp [T, edge, Sym2.eq_swap])).trans (eB 0)
    have hcT : Connected ⟨k, gs ++ [true, true], T, 0⟩ := by
      refine hcW.replace (M := M) (End.leg M 0) (E := [(x₁, End.leg (M + 1) 1),
        (x₂, End.leg M 1), (y', End.leg M 2), (End.leg M 0, End.leg (M + 1) 2),
        (End.leg (M + 1) 0, r')]) (R := R') hL
        ⟨End.leg M 0, hTp.subset (by simp [T]), 0, Or.inl rfl⟩
        (fun p hp => ⟨by simp [T, List.mem_map_of_mem hp], hlowW _ (by simp [mem_ports_fst hp]),
          hlowW _ (by simp [mem_ports_snd hp])⟩) ?_ fun e he => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨Or.inr ex₁, Or.inl ⟨1, Or.inr rfl⟩⟩, ⟨Or.inr ex₂, Or.inl ⟨1, Or.inl rfl⟩⟩,
          ⟨Or.inr ey', Or.inl ⟨2, Or.inl rfl⟩⟩, ⟨Or.inl ⟨0, Or.inl rfl⟩, Or.inl ⟨2, Or.inr rfl⟩⟩,
          Or.inl ⟨0, Or.inr rfl⟩, Or.inr er'⟩
      · by_cases hh : IsHigh M e
        · refine Or.inr ?_
          obtain ⟨l, rfl | rfl⟩ := hh
          exacts [eA 0 l, (eB l).symm]
        · exact Or.inl ⟨hTp.subset he, hh⟩
    refine Admits.congr hP.closed hL.symm (hP.admits_flip hgs ?_ hlowW)
    have hlowv : ∀ {v}, v < M + 2 → v ≠ A → v ≠ B → o.idxOf v < M := fun {v} => hidx v
    rw [hM] at hu₁ hzlt
    have hi₁ := hlowv hu₁ h1A h1B
    have hiz := hlowv hzlt hzB.2 hzB.1
    have nT₁ : Neighbours ⟨k, gs ++ [true, true], T, 0⟩ (o.idxOf u₁) M :=
      ⟨Nat.ne_of_lt hi₁, by simp only [hlenT]; omega, by simp only [hlenT]; omega,
        (c u₁).1 l', 1, by simp [T, x₁, edge, place, End.leg]⟩
    have nT₂ : Neighbours ⟨k, gs ++ [true, true], T, 0⟩ M (o.idxOf z) :=
      ⟨(Nat.ne_of_lt hiz).symm, by simp only [hlenT]; omega, by simp only [hlenT]; omega,
        2, (c z).1 lz, by
        simp only [T, List.map_cons, List.mem_cons]
        exact Or.inr (Or.inl Sym2.eq_swap)⟩
    rcases rest with _ | ⟨z', rest⟩
    · obtain ⟨rfl, -⟩ := List.cons.inj hz
      by_cases hlT : HasLoop ⟨k, gs ++ [true, true], T, 0⟩
      · exact hP.admits_of_loop hk ih hlenT hTW hcT hlT
      refine hP.admits_of_bigon hk ih hlenT hTW hcT hlT
        ⟨o.idxOf u₁, M, (c u₁).1 l', (c u₁).1 lz, 1, 2, by simp only [hlenT]; omega,
          by simp only [hlenT]; omega, Nat.ne_of_lt hi₁, ?_, by simp [x₁, edge, place, End.leg],
          by simp [x₂, edge, place, End.leg]⟩
      exact fun e => leg_ne_leg hBA _ _
        (hU.edge_unique e₁ ((c u₁).1.injective e ▸ Sym2.eq_swap ▸ e₃)).1
    · have hmem : ∀ {v}, v < M + 2 → v ∈ o := fun hv => ho.mem_iff.2 (List.mem_range.2 (hM ▸ hv))
      have hr : ∀ v ∈ z :: tl, v < fs.length ∧ v ≠ A ∧ v ≠ B := by
        have hlt : ∀ (l : List ℕ) (v₀ : ℕ), v₀ < fs.length →
            (v₀ :: l).IsChain (Neighbours ⟨k, fs, L, 0⟩) → ∀ v ∈ v₀ :: l, v < fs.length := by
          intro l
          induction l with
          | nil => intro v₀ h₀ _ v hv; rwa [List.mem_singleton.1 hv]
          | cons v₁ l ihl =>
            intro v₀ h₀ hch v hv
            rw [List.isChain_cons_cons] at hch
            rcases List.mem_cons.1 hv with rfl | hv
            exacts [h₀, ihl v₁ hch.1.2.2.1 hch.2 v hv]
        intro v hv
        refine ⟨hlt tl z (hM ▸ hzlt) hchz v hv, ?_⟩
        rw [← hz] at hv
        rcases List.mem_append.1 hv with h | h
        · exact ⟨fun e => hAr (e ▸ h), fun e => hBr (e ▸ h)⟩
        · rw [List.mem_singleton.1 h]
          exact ⟨h1A, h1B⟩
      have hr' : ∀ v ∈ z :: tl, o.idxOf v < M := fun v hv =>
        hlowv (hM ▸ (hr v hv).1) (hr v hv).2.1 (hr v hv).2.2
      have hsub : ∀ v ∈ z' :: rest, v ∈ z :: tl := fun v hv => hz ▸ List.mem_append_left _ hv
      have hu₁m : u₁ ∈ z :: tl := hz ▸ List.mem_append_right _ (List.mem_singleton.2 rfl)
      refine ihn _ ?_ (o.idxOf u₁ :: M :: (z' :: rest).map o.idxOf) rfl hlenT hTW hcT
        ⟨by simp, ?_, ?_⟩
      · simp only [← hlen, List.length_cons, List.length_map]
        omega
      · simp only [List.nodup_cons, List.mem_cons, List.map_cons, not_or] at hrest h1r ⊢
        refine ⟨⟨Nat.ne_of_lt hi₁, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
        · exact fun e => h1r.1 ((List.idxOf_inj (hmem hu₁)).1 e)
        · rw [List.mem_map]
          rintro ⟨v, hv, e⟩
          exact h1r.2 ((List.idxOf_inj (hmem hu₁)).1 e.symm ▸ hv)
        · exact (Nat.ne_of_lt (hr' z' (hsub z' List.mem_cons_self))).symm
        · rw [List.mem_map]
          rintro ⟨v, hv, e⟩
          exact Nat.ne_of_lt (hr' v (hsub v (List.mem_cons_of_mem _ hv))) e
        · rw [List.mem_map]
          rintro ⟨v, hv, e⟩
          exact hrest.1 ((List.idxOf_inj (hmem (hM ▸ (hr v (hsub v
            (List.mem_cons_of_mem _ hv))).1))).1 e ▸ hv)
        · exact (List.nodup_map_iff_inj_on hrest.2).2 fun v hv w _ e =>
            (List.idxOf_inj (hmem (hM ▸ (hr v (hsub v (List.mem_cons_of_mem _ hv))).1))).1 e
      · rw [show (o.idxOf u₁ :: M :: (z' :: rest).map o.idxOf) ++
            (o.idxOf u₁ :: M :: (z' :: rest).map o.idxOf).take 1 =
              o.idxOf u₁ :: M :: ((z' :: rest) ++ [u₁]).map o.idxOf by simp, hz, List.map_cons,
          List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨nT₁, nT₂, ?_⟩
        refine (List.isChain_map (fun a => o.idxOf a) (l := z :: tl)).2 ?_
        refine List.IsChain.imp_of_mem_imp (fun v w hv hw hvw => ?_) hchz
        obtain ⟨hne, -, -, l, m, he⟩ := hvw
        refine ⟨fun e => hne ((List.idxOf_inj (hmem (hM ▸ (hr v hv).1))).1 e),
          by simp only [hlenT]; have := hr' v hv; omega,
          by simp only [hlenT]; have := hr' w hw; omega, (c v).1 l, (c w).1 m, ?_⟩
        have hi : s(place o c (End.leg v l), place o c (End.leg w m)) ∈ L'.map edge := by
          obtain ⟨q, hq, e⟩ := List.mem_map.1 he
          exact List.mem_map.2 ⟨_, List.mem_map_of_mem hq,
            (edge_map _ q).trans (congrArg (Sym2.map (place o c)) e)⟩
        have hi' := hL.mem_iff.1 hi
        have nh : ∀ {v} (l : Leg) (j : ℕ) (l' : Leg), v ∈ z :: tl → M ≤ j →
            place o c (End.leg v l) ≠ End.leg j l' := fun {v} l j l' hv hj e =>
          Nat.not_le.2 (hr' v hv) ((leg_inj.1 (e : End.leg (o.idxOf v) _ = _)).1 ▸ hj)
        simp only [List.map_cons, List.mem_cons, edge, Sym2.eq_iff, nh l M _ hv le_rfl,
          nh l (M + 1) _ hv (Nat.le_succ M), nh m M _ hw le_rfl,
          nh m (M + 1) _ hw (Nat.le_succ M), and_false, false_and, or_false, false_or] at hi'
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi'))))
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, not_false_eq_true, edge,
      Sym2.eq_swap (a := End.leg u₁ l'), Sym2.eq_swap (a := End.leg z lz), Sym2.eq_swap (a := y)]
    exact ⟨⟨edge_ne (leg_ne_leg hBA _ _) (leg_ne_leg hzB.1.symm _ _),
        edge_ne (leg_ne_leg hBA _ _) (hlowY b₁).1.symm,
        edge_ne (leg_ne_leg hBA _ _) (leg_ne_leg' B hb12),
        edge_ne (leg_ne_leg' B hb01.symm) (hlowR b₁).1.symm⟩,
      ⟨edge_ne (leg_ne_leg' A ha21.symm) (hlowY a₁).2.symm,
        edge_ne (leg_ne_leg' A ha01.symm) (leg_ne_leg hBA.symm _ _),
        edge_ne (leg_ne_leg hBA.symm _ _) (hlowR a₁).2.symm⟩,
      ⟨edge_ne (leg_ne_leg' A ha20) (leg_ne_leg hBA.symm _ _),
        edge_ne (leg_ne_leg hBA.symm _ _) (hlowR a₂).2.symm⟩,
      edge_ne (leg_ne_leg hBA.symm _ _) (hlowR a₀).2.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, edge]
    exact ⟨e₁, Sym2.eq_swap ▸ e₃, Sym2.eq_swap ▸ ey, Sym2.eq_swap ▸ e₂, er⟩

end
/-- **Connected nets.** A connected net with one or two tangle ends and without closed
components has the property. -/
theorem Seeded.admits_of_connected (hP : Seeded P) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∀ N, AdmitsSize P k N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro fs L hN hU hc
  match N, hN with
  | 0, hN =>
    obtain rfl : fs = [] := List.length_eq_zero_iff.1 hN
    have hp : (Net.ports L).Perm ((List.range k).map End.tangle) := by
      simpa [Net.WF, skelEnds] using hU
    have hlen : k = 2 * L.length := by
      have : ∀ L : List (End × End), (Net.ports L).length = 2 * L.length := fun L => by
        induction L <;> simp [*]
        omega
      simpa [this] using hp.length_eq.symm
    obtain rfl : k = 2 := by omega
    match L, hlen with
    | [(a, b)], _ =>
      refine Admits.congr hP.closed (L := strandNet.pairs) ?_
        (⟨by decide, hP.strand⟩ : Admits P strandNet)
      have := hp
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, ports_cons, ports_nil] at this
      refine List.Perm.of_eq ?_
      show [s(End.tangle 0, End.tangle 1)] = [s(a, b)]
      obtain ⟨ha, hb⟩ : (a = End.tangle 0 ∨ a = End.tangle 1) ∧
          (b = End.tangle 0 ∨ b = End.tangle 1) :=
        ⟨by simpa using this.subset (List.mem_cons_self),
          by simpa using this.subset (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have hne : a ≠ b := by simpa using hU.nodup
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd rfl hne, rfl, by rw [Sym2.eq_swap], absurd rfl hne]
  | 1, hN =>
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 hN
    have hp : (Net.ports L).Perm ((List.range k).map End.tangle ++
        [End.leg 0 0, End.leg 0 1, End.leg 0 2]) := by
      simpa [Net.WF, skelEnds] using hU
    have hlen : k + 3 = 2 * L.length := by
      have : ∀ L : List (End × End), (Net.ports L).length = 2 * L.length := fun L => by
        induction L <;> simp [*]
        omega
      simpa [this] using hp.length_eq.symm
    obtain rfl : k = 1 := by omega
    match L, hlen with
    | [q₁, q₂], _ =>
    have hlow : ∀ {e}, e ∈ Net.ports [q₁, q₂] → e = End.tangle 0 ∨ ∃ l, e = End.leg 0 l :=
      fun {e} he => by
        rcases hU.bound he with ⟨i, hi, rfl⟩ | ⟨v, hv, l, rfl⟩
        · obtain rfl : i = 0 := by simpa using hi
          exact Or.inl rfl
        · obtain rfl : v = 0 := by simpa using hv
          exact Or.inr ⟨l, rfl⟩
    obtain ⟨e, he⟩ := exists_edge (hU.tangle_mem (i := 0) Nat.one_pos)
    obtain ⟨i, rfl⟩ : ∃ i, e = End.leg 0 i :=
      (hlow (mem_ports_of_edge he).2).resolve_left fun h => (hU.edge_unique he he).2 h.symm
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨x, hx⟩ := exists_edge (hU.leg_mem (v := 0) (by simp) j)
    obtain ⟨l, rfl⟩ : ∃ l, x = End.leg 0 l :=
      (hlow (mem_ports_of_edge hx).2).resolve_left fun h => by
        subst h
        exact hji (leg_inj.1 (hU.edge_unique (Sym2.eq_swap ▸ hx) he).1).2
    have hjl : j ≠ l := fun e => (hU.edge_unique hx hx).2 (by rw [e])
    have hil : i ≠ l := fun e => by
      subst e
      exact Sum.inl_ne_inr (hU.edge_unique (Sym2.eq_swap ▸ hx) (Sym2.eq_swap ▸ he)).1.symm
    obtain ⟨π, hi, hj, hl⟩ := exists_perm ⟨hji.symm, hil, hjl⟩ 2 0 1
    refine hP.admits_of_relabel hU (o := [0]) (List.Perm.refl _) (c := fun _ => (π, false))
      (fun u hu h => ?_) ?_
    · obtain rfl : u = 0 := by simpa using hu
      rw [show π.symm 1 = l from (Equiv.symm_apply_eq π).2 hl.symm,
        show π.symm 2 = i from (Equiv.symm_apply_eq π).2 hi.symm] at h
      exact Sum.inl_ne_inr (hU.edge_unique (Sym2.eq_swap ▸ he) (Sym2.eq_swap ▸ h)).1
    · obtain ⟨R, hR⟩ := exists_rest (L := [q₁, q₂])
        (E := [(End.leg 0 i, End.tangle 0), (End.leg 0 j, End.leg 0 l)])
        (by simp [edge, leg_inj, hji.symm, hil])
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, edge]
          exact ⟨Sym2.eq_swap ▸ he, hx⟩)
      obtain rfl : R = [] := List.length_eq_zero_iff.1 (by simpa using hR.length_eq.symm)
      refine Admits.congr hP.closed ?_ hP.admits_sideLoop
      have h2 := (edges_map (place [0] fun _ => (π, false)) hR).symm
      have ht : ∀ m, place [0] (fun _ => (π, false)) (End.leg 0 m) = End.leg 0 (π m) :=
        fun _ => rfl
      have h0 : place [0] (fun _ => (π, false)) (End.tangle 0) = End.tangle 0 := rfl
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Prod.map, edge,
        ht, h0, hi, hj, hl] at h2
      exact h2
  | M + 2, hN =>
    have ihM := ih M (by omega)
    by_cases hl : HasLoop ⟨k, fs, L, 0⟩
    · exact hP.admits_of_loop hk ihM hN hU hc hl
    by_cases hb : HasBigon ⟨k, fs, L, 0⟩
    · exact hP.admits_of_bigon hk ihM hN hU hc hl hb
    obtain ⟨cyc, hcyc⟩ := exists_cycle hk hN hU hl hb
    exact hP.admits_of_cycle hk ihM _ cyc rfl hN hU hc hcyc


end SKTG

end WFoamB
