import Canon.Lemmas.WFoam.SKTG.Generation.Unzip

/-!
# Insertion and stick-on of nets

A net with two ends is inserted into an edge of another net, and a net with one end is stuck
onto an edge at a new vertex of the family `true`.

## Main results

* `WFoamB.SKTG.Net.Holds.insert`, `WFoamB.SKTG.Net.Holds.stick`.
-/

namespace WFoamB

namespace SKTG

open Diagram

namespace Net

/-- The renaming of the ends of the second of two nets. -/
def shiftV (N : ℕ) : End → End :=
  End.map id (· + N) id

theorem shiftV_inj (N : ℕ) : Function.Injective (shiftV N) :=
  End.map_injective Function.injective_id (fun _ _ h => Nat.add_right_cancel h)
    Function.injective_id

theorem shiftV_leg (N u : ℕ) (l : Leg) : shiftV N (End.leg u l) = End.leg (u + N) l :=
  rfl

theorem ports_map (f : End → End) (L : List (End × End)) :
    ports (L.map (Prod.map f f)) = (ports L).map f := by
  simp [ports, List.flatMap_map, List.map_flatMap]

/-- The skeleton of two families of vertices together. -/
theorem skelEnds_add (k N M : ℕ) :
    (skelEnds k (N + M) 0).Perm
      (skelEnds k N 0 ++ (skelEndsOn [] (List.range M) 0).map (shiftV N)) := by
  rw [shiftV, map_skelEndsOn, skelEnds_eq_on, skelEnds_eq_on, List.range_add]
  simp [skelEndsOn, Nat.add_comm]

/-- The legs of a net without the tangle ends. -/
theorem skelEnds_eq_tangles_append (k M : ℕ) :
    skelEnds k M 0 = (List.range k).map End.tangle ++ skelEndsOn [] (List.range M) 0 := by
  simp [skelEnds, skelEndsOn]

/-- The signs of a net that is made of two. -/
theorem signs_append {k k₁ k₂ n n₁ n₂ : ℕ} {fs gs : List Bool}
    {R L₁ L₂ : List (End × End)}
    (h₁ : ∀ u l, u < fs.length → into R (End.leg u l) = into L₁ (End.leg u l))
    (h₂ : ∀ u l, u < gs.length →
      into R (End.leg (u + fs.length) l) = into L₂ (End.leg u l)) :
    signs ⟨k, fs ++ gs, R, n⟩ = signs ⟨k₁, fs, L₁, n₁⟩ ++ signs ⟨k₂, gs, L₂, n₂⟩ := by
  simp only [signs, List.length_append, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun u hu => ?_
    rw [List.mem_range] at hu
    rw [h₁ _ _ hu, h₁ _ _ hu, List.getD_append _ _ _ _ hu]
  · refine List.map_congr_left fun u hu => ?_
    rw [List.mem_range] at hu
    simp only [Function.comp_apply]
    rw [Nat.add_comm fs.length u, h₂ _ _ hu, h₂ _ _ hu,
      List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- The ends of a skeleton without tangle ends are legs. -/
theorem exists_leg {V : List ℕ} {e : End} (h : e ∈ skelEndsOn [] V 0) :
    ∃ u l, e = End.leg u l := by
  simp only [skelEndsOn, List.map_nil, List.range_zero, List.append_nil, List.nil_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨u, -, h | h | h⟩ := h <;> exact ⟨u, _, h⟩

theorem into_congr {A B : List (End × End)} {e e' : End}
    (h : e ∈ A.map Prod.snd ↔ e' ∈ B.map Prod.snd) : into A e = into B e' :=
  decide_eq_decide.2 h

/-- The ends of a shifted net are not those of the first. -/
theorem mem_snd_shift {N u : ℕ} {l : Leg} {M : List (End × End)} :
    End.leg (u + N) l ∈ (M.map (Prod.map (shiftV N) (shiftV N))).map Prod.snd ↔
      End.leg u l ∈ M.map Prod.snd := by
  rw [List.map_map, List.mem_map, List.mem_map]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  rw [← shiftV_leg]
  exact (shiftV_inj N).eq_iff

theorem not_mem_snd_shift {N u : ℕ} {l : Leg} {M : List (End × End)} (hu : u < N) :
    End.leg u l ∉ (M.map (Prod.map (shiftV N) (shiftV N))).map Prod.snd := by
  rw [List.map_map, List.mem_map]
  rintro ⟨⟨a, b⟩, -, hp⟩
  rcases b with i | ⟨x, l'⟩ | c
  · exact Sum.inl_ne_inr hp
  · have hl : x + N = u := (leg_inj.1 (hp : End.leg (x + N) l' = End.leg u l)).1
    omega
  · exact leg_ne_cap u l c hp.symm

section

variable {P : Skeleton → Prop} {k n m : ℕ} {fs gs : List Bool} {a b : End}
  {L M : List (End × End)}

/-- **The insertion of nets.** -/
theorem Holds.insert (hP : Closed P) {x y : ℕ × Leg}
    (hT : WF ⟨k, fs, (a, b) :: L, n⟩)
    (hS : WF ⟨2, gs, (End.tangle 0, End.leg x.1 x.2) :: (End.leg y.1 y.2, End.tangle 1) :: M, m⟩)
    (h₁ : Holds P ⟨k, fs, (a, b) :: L, n⟩)
    (h₂ : Holds P
      ⟨2, gs, (End.tangle 0, End.leg x.1 x.2) :: (End.leg y.1 y.2, End.tangle 1) :: M, m⟩) :
    WF ⟨k, fs ++ gs, (a, End.leg (x.1 + fs.length) x.2) :: (End.leg (y.1 + fs.length) y.2, b) ::
        (L ++ M.map (Prod.map (shiftV fs.length) (shiftV fs.length))), n + m⟩ ∧
      Holds P ⟨k, fs ++ gs, (a, End.leg (x.1 + fs.length) x.2) ::
        (End.leg (y.1 + fs.length) y.2, b) ::
        (L ++ M.map (Prod.map (shiftV fs.length) (shiftV fs.length))), n + m⟩ := by
  set x' := End.leg (x.1 + fs.length) x.2
  set y' := End.leg (y.1 + fs.length) y.2
  set M' := M.map (Prod.map (shiftV fs.length) (shiftV fs.length))
  have hM : ((End.leg x.1 x.2) :: (End.leg y.1 y.2) :: ports M).Perm
      (skelEndsOn [] (List.range gs.length) 0) := by
    refine (List.perm_append_left_iff ((List.range 2).map End.tangle)).1 ?_
    rw [← skelEnds_eq_tangles_append]
    refine List.Perm.trans ?_ hS
    rw [List.perm_iff_count]
    intro z
    simp only [ports_cons, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, List.count_cons]
    omega
  have hwf : WF ⟨k, fs ++ gs, (a, x') :: (y', b) :: (L ++ M'), n + m⟩ := by
    show (ports _).Perm _
    rw [List.length_append]
    refine List.Perm.trans ?_ (skelEnds_add k _ _).symm
    refine List.Perm.trans ?_ (hT.append (hM.map (shiftV fs.length)))
    rw [List.perm_iff_count]
    intro z
    simp only [ports_cons, ports_append, M', ports_map, List.cons_append, List.map_cons,
      List.count_cons, List.count_append, x', y', shiftV_leg]
    omega
  refine ⟨hwf, ?_⟩
  have hTL : ∀ e ∈ ports ((a, b) :: L), ∀ i, k ≤ i → e ≠ End.tangle i := fun e he i hi h => by
    rcases hT.bound he with ⟨j, hj, h'⟩ | ⟨u, -, l, h'⟩ <;> rw [h] at h'
    · have := Sum.inl.inj h'
      simp only at hj
      omega
    · exact Sum.inl_ne_inr h'
  have hM' : ∀ e ∈ ports M', ∀ i, e ≠ End.tangle i := fun e he i h => by
    simp only [M', ports_map, List.mem_map] at he
    obtain ⟨z, hz, rfl⟩ := he
    obtain ⟨u, l', rfl⟩ := exists_leg
      (hM.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    exact Sum.inl_ne_inr h.symm
  have hx : ∀ i, x' ≠ End.tangle i := fun i h => Sum.inl_ne_inr h.symm
  have hy : ∀ i, y' ≠ End.tangle i := fun i h => Sum.inl_ne_inr h.symm
  have ha := fun i hi => hTL a (by simp) i hi
  have hb := fun i hi => hTL b (by simp) i hi
  have hout : (draw ⟨2, gs, (End.tangle 0, End.leg x.1 x.2) ::
      (End.leg y.1 y.2, End.tangle 1) :: M, m⟩).isOut (End.tangle 0) = false := by
    rw [← Bool.not_eq_true, isOut_iff]
    have hnd := hS.nodup
    simp only [ports_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [Diagram.stops, draw, strands_mk, List.map_map, List.mem_map, not_exists, not_and]
    rintro ⟨p, q⟩ hp (rfl : q = End.tangle 0)
    simp only [List.mem_cons, Prod.mk.injEq] at hp
    rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | hp
    · exact hnd.1.1 h
    · exact absurd (Sum.inl.inj h) (by decide)
    · exact hnd.1.2.2.2 (mem_ports_snd hp)
  have hins : Insertable (draw ⟨2, gs, (End.tangle 0, End.leg x.1 x.2) ::
      (End.leg y.1 y.2, End.tangle 1) :: M, m⟩) := by
    refine ⟨rfl, ?_⟩
    rw [hout, isOut_iff.2 (by simp [draw, Diagram.stops])]
    decide
  refine hP.of_binary (Sum.inl (Sum.inl a)) hT.isGraph hS.isGraph ⟨by simp [draw, strandAt], hins⟩
    ?_ hwf.isGraph h₁ h₂
  set V₀ := signs ⟨k, fs, (a, b) :: L, n⟩ ++ signs ⟨2, gs, (End.tangle 0, End.leg x.1 x.2) ::
    (End.leg y.1 y.2, End.tangle 1) :: M, m⟩
  obtain ⟨L₁, e₁, h₁'⟩ := fuse_ofPairs (k := k + 2) (vs := V₀) (n := n + m)
    (L := (a, End.tangle k) :: (End.tangle (k + 1), b) ::
      (L ++ (End.tangle k, x') :: (y', End.tangle (k + 1)) :: M'))
    (M := (End.tangle (k + 1), b) :: (y', End.tangle (k + 1)) :: (L ++ M'))
    (a := a) (e := End.tangle k) (b := x')
    (by
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_cons, List.count_append]
      omega)
    (ha k le_rfl) (hx k) (by
      simp only [ports_cons, ports_append, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h => absurd (Sum.inl.inj h) (Nat.ne_of_lt k.lt_succ_self), (hb k le_rfl).symm,
        (hy k).symm, fun h => absurd (Sum.inl.inj h) (Nat.ne_of_lt k.lt_succ_self),
        fun h => hTL _ (by simp [h]) k le_rfl rfl, fun h => hM' _ h k rfl⟩)
  obtain ⟨L₂, e₂, h₂'⟩ := fuse_ofPairs (k := k + 2) (vs := V₀) (n := n + m) (L := L₁)
    (M := (a, x') :: (L ++ M')) (a := y') (e := End.tangle (k + 1)) (b := b)
    (h₁'.trans (by
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_cons, List.count_append]
      omega))
    (hy _) (hb _ k.le_succ) (by
      simp only [ports_cons, ports_append, List.mem_cons, List.mem_append, not_or]
      exact ⟨(ha _ k.le_succ).symm, (hx _).symm,
        fun h => hTL _ (by simp [h]) (k + 1) k.le_succ rfl, fun h => hM' _ h (k + 1) rfl⟩)
  have hsig : V₀ = signs ⟨k, fs ++ gs, (a, x') :: (y', b) :: (L ++ M'), n + m⟩ := by
    refine (signs_append (fun u l hu => into_congr ?_) fun u l hu => into_congr ?_).symm
    · have hux : End.leg u l ≠ x' := fun h => by
        have := (leg_inj.1 h).1
        omega
      simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append, hux, false_or,
        M', not_mem_snd_shift hu, or_false]
    · have hub : ∀ e ∈ ports ((a, b) :: L), e ≠ End.leg (u + fs.length) l := fun e he h => by
        rcases hT.bound he with ⟨j, -, h'⟩ | ⟨v, hv, l', h'⟩ <;> rw [h] at h'
        · exact Sum.inl_ne_inr h'.symm
        · have := (leg_inj.1 h').1
          simp only at hv
          omega
      have hL : End.leg (u + fs.length) l ∉ L.map Prod.snd := fun h => by
        obtain ⟨p, hp, e⟩ := List.mem_map.1 h
        exact hub _ (by simp [mem_ports_snd hp]) e
      simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append,
        (hub b (by simp)).symm, hL, false_or, M', mem_snd_shift, x', leg_inj,
        Nat.add_right_cancel_iff, show (End.leg u l = End.tangle 1) = False from
          eq_false fun h => Sum.inl_ne_inr h.symm]
  have hd : glue (Sum.inl (Sum.inl a)) (draw ⟨k, fs, (a, b) :: L, n⟩)
      (draw ⟨2, gs, (End.tangle 0, End.leg x.1 x.2) :: (End.leg y.1 y.2, End.tangle 1) :: M, m⟩) =
      (fuse (End.tangle (k + 1)) (fuse (End.tangle k) (ofPairs (k + 2) V₀
        ((a, End.tangle k) :: (End.tangle (k + 1), b) ::
          (L ++ (End.tangle k, x') :: (y', End.tangle (k + 1)) :: M')) (n + m)))).setEnds k := by
    have hs : (draw ⟨k, fs, (a, b) :: L, n⟩).strandAt a = some (a, [], b) := by
      simp [draw, strandAt]
    simp only [glue, SKTG.insert, hs]
    rw [if_pos hins, hout]
    simp only [draw, juxt, ofPairs, ends_mk, setStrands, strands_mk, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero, Nat.sub_zero, vertices_mk, caps_mk, loops_mk, chords_mk,
      List.map_replicate, List.map_nil, List.replicate_append_replicate,
      List.map_cons, List.map_append,
      List.cons_append, List.erase_cons_head, List.map_map, length_signs]
    congr 5
    simp only [M', x', y', Function.comp_def, Prod.map, List.map_map, List.cons.injEq,
      Prod.mk.injEq, List.append_cancel_left_eq, List.map_inj_left, true_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun p hp => ?_⟩
    · exact congrArg End.tangle (Nat.zero_add k)
    · rfl
    · rfl
    · exact congrArg End.tangle (Nat.add_comm 1 k)
    obtain ⟨u, l, hu⟩ := exists_leg
      (hM.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_ports_fst hp))))
    obtain ⟨u', l', hu'⟩ := exists_leg
      (hM.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_ports_snd hp))))
    simp [hu, hu', End.map, End.leg, shiftV]
    exact ⟨rfl, rfl⟩
  rw [hd, e₁, e₂]
  refine ⟨rfl, hsig.symm, rfl, rfl, ?_, rfl⟩
  simp only [ofPairs, draw, setEnds, strands_mk]
  exact ((h₂'.trans (List.Perm.swap _ _ _)).symm.map _)

/-- **The stick-on of nets.** -/
theorem Holds.stick (hP : Closed P) (f : Bool) {x : ℕ × Leg}
    (hT : WF ⟨k, fs, (a, b) :: L, n⟩)
    (hS : WF ⟨1, gs, (End.leg x.1 x.2, End.tangle 0) :: M, m⟩)
    (h₁ : Holds P ⟨k, fs, (a, b) :: L, n⟩)
    (h₂ : Holds P ⟨1, gs, (End.leg x.1 x.2, End.tangle 0) :: M, m⟩) :
    let v := fs.length + gs.length
    let lIn : Leg := if f then 1 else 0
    let lOut : Leg := if f then 0 else 2
    let lS : Leg := if f then 2 else 1
    let U : Net := ⟨k, fs ++ gs ++ [f], (a, End.leg v lIn) :: (End.leg v lOut, b) ::
      (L ++ (End.leg (x.1 + fs.length) x.2, End.leg v lS) ::
        M.map (Prod.map (shiftV fs.length) (shiftV fs.length))), n + m⟩
    U.WF ∧ Holds P U := by
  intro v lIn lOut lS U
  set x' := End.leg (x.1 + fs.length) x.2
  set M' := M.map (Prod.map (shiftV fs.length) (shiftV fs.length))
  have hM : ((End.leg x.1 x.2) :: ports M).Perm (skelEndsOn [] (List.range gs.length) 0) := by
    refine (List.perm_append_left_iff ((List.range 1).map End.tangle)).1 ?_
    rw [← skelEnds_eq_tangles_append]
    refine List.Perm.trans ?_ hS
    exact List.Perm.swap _ _ _
  have hwf : U.WF := by
    show (ports _).Perm _
    rw [List.length_append, List.length_append]
    refine List.Perm.trans ?_ (skelEnds_add k _ _).symm
    refine List.Perm.trans ?_
      (((hT.append (hM.map (shiftV fs.length))).trans (skelEnds_add k _ _).symm).append_right _)
    rw [List.perm_iff_count]
    intro z
    rcases f <;> simp only [lIn, lOut, lS, Bool.false_eq_true, if_false, if_true, ports_cons,
      ports_append, U, ports_map, List.cons_append, List.map_cons,
      List.length_cons, List.length_nil, Nat.zero_add, List.range_one, skelEndsOn, List.map_nil,
      List.range_zero, List.append_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.count_cons, List.count_nil, List.count_append, v, shiftV_leg] <;> omega
  refine ⟨hwf, ?_⟩
  have hTL : ∀ e ∈ ports ((a, b) :: L), e ≠ End.tangle k := fun e he h => by
    rcases hT.bound he with ⟨j, hj, h'⟩ | ⟨u, -, l, h'⟩ <;> rw [h] at h'
    · have := Sum.inl.inj h'
      simp only at hj
      omega
    · exact Sum.inl_ne_inr h'
  have hv : ∀ e ∈ ports ((a, b) :: L), ∀ u, fs.length ≤ u → ∀ l, e ≠ End.leg u l :=
    fun e he u hu l h => by
    rcases hT.bound he with ⟨j, -, h'⟩ | ⟨w, hw, l', h'⟩ <;> rw [h] at h'
    · exact Sum.inl_ne_inr h'.symm
    · have := (leg_inj.1 h').1
      simp only at hw
      omega
  have hLv : ∀ u, fs.length ≤ u → ∀ l, End.leg u l ∉ L.map Prod.snd := fun u hu l h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact hv _ (by simp [mem_ports_snd hp]) u hu l e
  have hMv : ∀ l, End.leg v l ∉ M'.map Prod.snd := fun l h => by
    rw [show v = gs.length + fs.length from Nat.add_comm _ _, mem_snd_shift] at h
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    have := hM.subset (List.mem_cons_of_mem _ (mem_ports_snd hp))
    rw [e] at this
    exact absurd (List.mem_range.1 (mem_skelEndsOn_leg this)) (lt_irrefl _)
  set x₀ := End.leg x.1 x.2
  set p : End := if f then x₀ else End.tangle 0
  set q : End := if f then End.tangle 0 else x₀
  set p' : End := if f then x' else End.leg v lS
  set q' : End := if f then End.leg v lS else x'
  have hS' : WF ⟨1, gs, (p, q) :: M, m⟩ ∧ Holds P ⟨1, gs, (p, q) :: M, m⟩ := by
    cases f
    · exact ⟨hS.of_perm rfl rfl (List.Perm.swap _ _ _), h₂.flip hP hS⟩
    · exact ⟨hS, h₂⟩
  set U' : Net := ⟨k, fs ++ gs ++ [f],
    (a, End.leg v lIn) :: (End.leg v lOut, b) :: (L ++ (p', q') :: M'), n + m⟩
  have hU : (U'.pairs.map edge).Perm (U.pairs.map edge) := by
    refine List.Perm.of_eq ?_
    cases f <;> simp [U', U, p', q', edge, M', x', Sym2.eq_swap]
  have hwf' : U'.WF := hwf.of_perm rfl rfl (ports_perm_edge hU)
  refine Holds.congr hP hU hwf' ?_
  refine hP.of_binary (Sum.inr (Sum.inr (Sum.inl a, f))) hT.isGraph hS'.1.isGraph
    ⟨by simp [draw, strandAt], rfl⟩ ?_ hwf'.isGraph h₁ hS'.2
  have hs : (draw ⟨k, fs, (a, b) :: L, n⟩).strandAt a = some (a, [], b) := by
    simp [draw, strandAt]
  simp only [glue, SKTG.stick, hs]
  rw [if_pos (by rfl)]
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [draw, juxt, vertices_mk]
    rw [signs_append (k₁ := k) (n₁ := n) (k₂ := 0) (n₂ := 0)
      (L₁ := (a, b) :: L ++ (if f then (x', End.tangle 0) else (End.tangle 0, x')) :: M')
      (L₂ := if f then [(End.tangle 0, End.leg 0 1), (End.tangle 0, End.leg 0 2)]
        else [(End.tangle 0, End.leg 0 0)]) (gs := [f])]
    · congr 1
      · refine signs_append (fun u l hu => into_congr ?_) fun u l hu => into_congr ?_
        · cases f <;>
            simp only [M', x', List.cons_append, List.map_cons, List.map_append, List.mem_cons,
              List.mem_append, not_mem_snd_shift hu, or_false, Bool.false_eq_true, if_false,
              if_true, show End.leg u l ≠ End.tangle 0 from fun h => Sum.inl_ne_inr h.symm,
              show End.leg u l ≠ End.leg (x.1 + fs.length) x.2 from fun h => by
                have := (leg_inj.1 h).1
                omega]
        · cases f <;>
            simp only [M', q, x', x₀, List.cons_append, List.map_cons, List.map_append,
              List.mem_cons, List.mem_append, mem_snd_shift, hLv _ (Nat.le_add_left _ _),
              (hv b (by simp) _ (Nat.le_add_left _ _) l).symm, leg_inj, Nat.add_right_cancel_iff,
              Bool.false_eq_true, if_false, if_true,
              show End.leg (u + fs.length) l ≠ End.tangle 0 from fun h => Sum.inl_ne_inr h.symm,
              show End.leg u l ≠ End.tangle 0 from fun h => Sum.inl_ne_inr h.symm, false_or]
      · cases f <;> rfl
    · intro u l hu
      refine into_congr ?_
      simp only [List.length_append] at hu
      cases f <;>
        simp [U', q', lIn, lS, show ∀ l', End.leg u l ≠ End.leg v l' from
          fun l' h => by have := (leg_inj.1 h).1; omega,
          show End.leg u l ≠ End.tangle 0 from fun h => Sum.inl_ne_inr h.symm, M']
    · intro u l hu
      obtain rfl : u = 0 := by simpa using hu
      refine into_congr ?_
      have hxv : ∀ l, End.leg v l ≠ x' := fun l h => by
        have e := (leg_inj.1 h).1
        have := hM.subset List.mem_cons_self
        have := List.mem_range.1 (mem_skelEndsOn_leg this)
        omega
      cases f <;>
        simp [U', q', lIn, lS, hxv, hMv, hLv _ (Nat.le_add_right _ _), leg_inj,
          (hv b (by simp) _ (Nat.le_add_right _ _) l).symm, v]
  · simp only [draw, juxt, mapEnds, setStrands, strands_mk, vertices_mk, List.map_cons,
      List.map_append, List.map_map, ends_mk, U', length_signs]
    have ha : (a = End.tangle k) = False := eq_false (hTL a (by simp))
    have hb : (b = End.tangle k) = False := eq_false (hTL b (by simp))
    simp only [List.cons_append, ha, hb, if_false, List.erase_cons_head]
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.append ?_ ?_))
    · refine List.Perm.of_eq (List.map_congr_left fun p hp => ?_)
      simp [hTL p.1 (by simp [mem_ports_fst hp]), hTL p.2 (by simp [mem_ports_snd hp])]
    · refine List.Perm.of_eq ?_
      simp only [M', List.map_map, List.cons.injEq]
      refine ⟨?_, List.map_congr_left fun e he => ?_⟩
      · cases f <;> simp [p, q, p', q', x₀, x', v, lS, End.map, End.leg, End.tangle]
        · exact Prod.ext (if_pos (congrArg Sum.inl (Nat.zero_add k))).symm rfl
        · exact Prod.ext rfl (Prod.ext rfl (if_pos (congrArg Sum.inl (Nat.zero_add k))).symm)
      · obtain ⟨u, l, hu⟩ := exists_leg
          (hM.subset (List.mem_cons_of_mem _ (mem_ports_fst he)))
        obtain ⟨u', l', hu'⟩ := exists_leg
          (hM.subset (List.mem_cons_of_mem _ (mem_ports_snd he)))
        simp [hu, hu', End.map, End.leg, End.tangle, shiftV]
  · simp [draw, juxt, U', List.replicate_append_replicate]

end

end Net

end SKTG

end WFoamB
