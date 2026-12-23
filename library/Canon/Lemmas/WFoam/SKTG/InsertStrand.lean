import Canon.Lemmas.WFoam.ArrowFlowOps
import Canon.Lemmas.WFoam.WirePass
import Canon.WFoam.SignedKTG

/-!
# The bare strand is the unit of the tangle insertion

Inserting the strand without vertices and crossings into an edge or a closed component of a
diagram gives the diagram back, up to the order in which its strands and closed components are
listed, and so does the insertion of a tangle into the strand: tangle composition has a unit.

## Main results

* `WFoamB.SKTG.same_glue_strand`, `WFoamB.SKTG.same_glue_into_strand`
-/

namespace WFoamB.SKTG

open Diagram ArrowFlow

variable {σ : Type} {T S D : Diagram σ}

/-- The joining of two different strands, with the other strands in any order. -/
theorem exists_fuse_eq {x y : Strand} {R : List Strand} (hp : D.strands.Perm (x :: y :: R))
    (hD : Sep2 (x :: y :: R)) (hxy : x.2.2 = y.1) (hne : x ≠ y) :
    ∃ R', R'.Perm R ∧ fuse y.1 D = D.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) :: R') := by
  have hx : x ∈ D.strands := hp.mem_iff.2 (by simp)
  have hy : y ∈ D.strands := hp.mem_iff.2 (by simp)
  refine ⟨_, ?_, ArrowFlow.fuse_of_ne ((Sep2.perm hp).2 hD) hx hxy hy rfl hne⟩
  have h := (hp.erase x).erase y
  simpa [List.erase_cons_tail] using h

/-- Joining a bare strand into a strand moves the start of that strand. -/
theorem exists_fuse_start {a b : End} {R : List Strand} (hp : D.strands.Perm ((a, [], b) :: R))
    (hD : Sep2 ((a, [], b) :: R)) (hab : a ≠ b) (hb : ∃ y ∈ R, y.1 = b) :
    ∃ R', R'.Perm (R.map fun s => (if s.1 = b then a else s.1, s.2)) ∧
      fuse b D = D.setStrands R' := by
  obtain ⟨y, hy, rfl⟩ := hb
  have hpy := List.perm_cons_erase hy
  have hD' := (Sep2.perm (hpy.cons (a, [], y.1))).1 hD
  obtain ⟨Q, hQ, e⟩ := exists_fuse_eq (hp.trans (hpy.cons _)) hD' rfl
    fun h => hab (congrArg Prod.fst h)
  refine ⟨_, ?_, e⟩
  have h := hpy.map fun s => (if s.1 = y.1 then a else s.1, s.2)
  have h2 : (R.erase y).map (fun s => (if s.1 = y.1 then a else s.1, s.2)) = R.erase y := by
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    have h3 : s.1 ≠ y.1 := fun h3 =>
      (List.nodup_cons.1 (List.nodup_cons.1 hD'.1).2).1 (List.mem_map.2 ⟨s, hs, h3⟩)
    simp [h3]
  rw [List.map_cons, if_pos rfl, h2] at h
  exact (hQ.cons _).trans h.symm

/-- Joining a strand to a bare strand moves the stop of that strand. -/
theorem exists_fuse_stop {a b : End} {R : List Strand} (hp : D.strands.Perm ((b, [], a) :: R))
    (hD : Sep2 ((b, [], a) :: R)) (hab : a ≠ b) (hb : ∃ x ∈ R, x.2.2 = b) :
    ∃ R', R'.Perm (R.map fun s => (s.1, s.2.1, if s.2.2 = b then a else s.2.2)) ∧
      fuse b D = D.setStrands R' := by
  obtain ⟨x, hx, rfl⟩ := hb
  have hpx := List.perm_cons_erase hx
  have hD' := (Sep2.perm (hpx.cons (x.2.2, [], a))).1 hD
  obtain ⟨Q, hQ, e⟩ := exists_fuse_eq ((hp.trans (hpx.cons _)).trans (.swap _ _ _))
    ((Sep2.perm (.swap _ _ _)).1 hD') rfl fun h => hab (congrArg (fun s => s.2.2) h).symm
  refine ⟨_, ?_, e⟩
  have h := hpx.map fun s => (s.1, s.2.1, if s.2.2 = x.2.2 then a else s.2.2)
  have h2 : (R.erase x).map (fun s => (s.1, s.2.1, if s.2.2 = x.2.2 then a else s.2.2)) =
      R.erase x := by
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    have h3 : s.2.2 ≠ x.2.2 := fun h3 =>
      (List.nodup_cons.1 (List.nodup_cons.1 hD'.2).2).1 (List.mem_map.2 ⟨s, hs, h3⟩)
    simp [h3]
  rw [List.map_cons, if_pos rfl, h2] at h
  simp only [List.append_nil]
  exact (hQ.cons _).trans h.symm

/-- **The bare strand is a right unit of the tangle insertion**, into an edge or a closed
component. -/
theorem same_glue_strand (hT : T.Valid) (e : Edge) :
    Same (glue (Sum.inl e) T (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] [])) T := by
  set E : Diagram σ := Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] [] with hE
  have hins : Insertable E := ⟨rfl, by simp +decide [hE, isOut, strandInto]⟩
  have hout : E.isOut (End.tangle 0) = false := by simp +decide [hE, isOut, strandInto]
  have hj : (juxt T E).strands =
      T.strands ++ [(End.tangle T.ends, [], End.tangle (T.ends + 1))] := by
    simp [juxt, hE, End.map, add_comm]
  have hlt : ∀ s ∈ T.strands, ∀ k, T.ends ≤ k → s.1 ≠ End.tangle k ∧ s.2.2 ≠ End.tangle k :=
    fun s hs k hk => ⟨fun h => hk.not_gt (HasSkeleton.lt_ends_of_mem hT.1 hs (.inl h)),
      fun h => hk.not_gt (HasSkeleton.lt_ends_of_mem hT.1 hs (.inr h))⟩
  have hsep := sep2_of_valid hT
  rcases e with ε | k
  · change Same (SKTG.insert ε T E) T
    unfold SKTG.insert
    cases hs : T.strandAt ε with
    | none => exact ⟨rfl, rfl, rfl, rfl, .refl _, .refl _⟩
    | some s =>
      have hsm : s ∈ T.strands := List.mem_of_find?_eq_some hs
      simp only [if_pos hins, hout, hj, List.erase_append_left _ hsm]
      have hps : T.strands.Perm (s :: T.strands.erase s) := List.perm_cons_erase hsm
      have hs2 := (Sep2.perm hps).1 hsep
      have hR : ∀ t ∈ T.strands.erase s, ∀ k, T.ends ≤ k → t.1 ≠ End.tangle k ∧
          t.2.2 ≠ End.tangle k := fun t ht => hlt t (List.mem_of_mem_erase ht)
      generalize T.strands.erase s = R at *
      have hk : End.tangle T.ends ≠ End.tangle (T.ends + 1) := fun h => by
        have := Sum.inl.inj h
        omega
      have h0 := hlt s hsm _ le_rfl
      have h1 := hlt s hsm _ (Nat.le_succ _)
      have hR0 := fun t ht => hR t ht _ le_rfl
      have hR1 := fun t ht => hR t ht _ (Nat.le_succ _)
      simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hs2
      obtain ⟨R₁, hR₁, e₁⟩ := exists_fuse_eq
        (D := (juxt T E).setStrands ((s.1, [], End.tangle T.ends) ::
          (End.tangle (T.ends + 1), s.2.1, s.2.2) ::
            (R ++ [(End.tangle T.ends, [], End.tangle (T.ends + 1))])))
        (x := (s.1, [], End.tangle T.ends)) (y := (End.tangle T.ends, [], End.tangle (T.ends + 1)))
        (R := (End.tangle (T.ends + 1), s.2.1, s.2.2) :: R)
        ((((List.perm_append_singleton _ R).cons _).trans (.swap _ _ _)).cons _)
        (by
          simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
            not_exists, not_and]
          exact ⟨⟨⟨h0.1, h1.1, hs2.1.1⟩, ⟨hk, fun t ht => (hR0 t ht).1⟩, fun t ht => (hR1 t ht).1,
            hs2.1.2⟩, ⟨hk, h0.2.symm, fun t ht => (hR0 t ht).2⟩, ⟨h1.2.symm,
              fun t ht => (hR1 t ht).2⟩, hs2.2⟩) rfl fun h => h0.1 (congrArg Prod.fst h)
      obtain ⟨R₂, hR₂, e₂⟩ := exists_fuse_eq
        (D := (juxt T E).setStrands ((s.1, [], End.tangle (T.ends + 1)) :: R₁))
        (x := (s.1, [], End.tangle (T.ends + 1))) (y := (End.tangle (T.ends + 1), s.2.1, s.2.2))
        (R := R) (hR₁.cons _)
        (by
          simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
            not_exists, not_and]
          exact ⟨⟨⟨h1.1, hs2.1.1⟩, fun t ht => (hR1 t ht).1, hs2.1.2⟩,
            ⟨h1.2.symm, fun t ht => (hR1 t ht).2⟩, hs2.2⟩) rfl fun h => h1.1 (congrArg Prod.fst h)
      refine (congrArg (fun d : Diagram σ => Same (d.setEnds T.ends) T)
        ((congrArg (fuse (End.tangle (T.ends + 1))) e₁).trans e₂)).mpr
          ⟨rfl, (List.append_nil _).symm, rfl, (List.append_nil _).symm,
            hps.trans (hR₂.symm.cons _), by simp [juxt, hE]⟩
  · change Same (insertLoop k T E) T
    unfold insertLoop
    cases hw : T.loops[k]? with
    | none => exact ⟨rfl, rfl, rfl, rfl, .refl _, .refl _⟩
    | some w =>
      simp only [if_pos hins, hout, hj]
      have hk : End.tangle T.ends ≠ End.tangle (T.ends + 1) := fun h => by
        have := Sum.inl.inj h
        omega
      have hT0 := fun t ht => hlt t ht _ le_rfl
      have hT1 := fun t ht => hlt t ht _ (Nat.le_succ _)
      obtain ⟨R₁, hR₁, e₁⟩ := exists_fuse_eq
        (D := ((juxt T E).setStrands ((End.tangle (T.ends + 1), w, End.tangle T.ends) ::
          (T.strands ++ [(End.tangle T.ends, [], End.tangle (T.ends + 1))]))).setLoops
            ((juxt T E).loops.eraseIdx k))
        (x := (End.tangle (T.ends + 1), w, End.tangle T.ends))
        (y := (End.tangle T.ends, [], End.tangle (T.ends + 1))) (R := T.strands)
        ((List.perm_append_singleton _ _).cons _)
        (by
          simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
            not_exists, not_and]
          exact ⟨⟨⟨hk.symm, fun t ht => (hT1 t ht).1⟩, fun t ht => (hT0 t ht).1, hsep.1⟩,
            ⟨hk, fun t ht => (hT0 t ht).2⟩, fun t ht => (hT1 t ht).2, hsep.2⟩) rfl
        fun h => hk (congrArg Prod.fst h).symm
      have e₂ := ArrowFlow.fuse_of_eq
        (d := ((juxt T E).setStrands ((End.tangle (T.ends + 1), w ++ [], End.tangle (T.ends + 1)) ::
          R₁)).setLoops ((juxt T E).loops.eraseIdx k)) (ε := End.tangle (T.ends + 1))
        (x := (End.tangle (T.ends + 1), w ++ [], End.tangle (T.ends + 1)))
        ((Sep2.perm (hR₁.cons _)).2 (by
          simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
          exact ⟨⟨fun t ht => (hT1 t ht).1, hsep.1⟩, fun t ht => (hT1 t ht).2, hsep.2⟩))
        List.mem_cons_self rfl rfl
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hw
      have h : ((T.loops[k] ++ []) :: (T.loops ++ []).eraseIdx k).Perm T.loops := by
        simpa using List.getElem_cons_eraseIdx_perm hk'
      exact (congrArg (fun d : Diagram σ => Same (d.setEnds T.ends) T)
        ((congrArg (fuse (End.tangle (T.ends + 1))) e₁).trans e₂)).mpr
          ⟨rfl, (List.append_nil _).symm, rfl, (List.append_nil _).symm,
            hR₁.symm.trans (.of_eq (List.erase_cons_head (End.tangle (T.ends + 1),
              T.loops[k] ++ [], End.tangle (T.ends + 1)) R₁).symm),
            ((h.flatMap_right fun w : List Mark => [(w : Cycle Mark)]).map _).symm⟩

/-- **The bare strand is a left unit of the tangle insertion**: a tangle from its first end to its
second is the result of its insertion into the strand. -/
theorem same_glue_into_strand (hS : S.Valid) (h2 : S.ends = 2)
    (h0 : S.isOut (End.tangle 0) = false) (h1 : S.isOut (End.tangle 1) = true) :
    Same (glue (Sum.inl (Sum.inl (End.tangle 0)))
      (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []) S) S := by
  set E : Diagram σ := Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] [] with hE
  have hins : Insertable S := ⟨h2, by simp [h0, h1]⟩
  have hs : E.strandAt (End.tangle 0) = some (End.tangle 0, [], End.tangle 1) := by
    simp +decide [hE, strandAt]
  have hm : Mark.map (fun x => x) = id := by
    funext z
    rcases z with (k | k) | _ <;> rfl
  set e : End → End := End.map (fun x => x + 2) (fun x => x) (fun x => x) with he
  have hei : Function.Injective e := shift_injective 2 0 0
  have hj : (juxt E S).strands.erase (End.tangle 0, [], End.tangle 1) =
      S.strands.map fun s => (e s.1, s.2.1, e s.2.2) := by
    simp [juxt, hE, hm, he]
  have hsep := sep2_of_valid hS
  have hlt : ∀ s ∈ S.strands, ∀ k, s.1 = End.tangle k ∨ s.2.2 = End.tangle k → k < 2 :=
    fun s hs k hk => h2 ▸ HasSkeleton.lt_ends_of_mem hS.1 hs hk
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ S.strands, x.2.2 = End.tangle 1 :=
    List.mem_map.1 (strandInto_isSome_iff.1 h1)
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ S.strands, y.1 = End.tangle 0 := by
    obtain ⟨y, hy, h | h⟩ := exists_strand_tangle hS (k := 0) (by omega)
    · exact ⟨y, hy, h⟩
    · have h3 : S.isOut (End.tangle 0) = true := strandInto_isSome_iff.2 (List.mem_map.2 ⟨y, hy, h⟩)
      exact absurd (h0.symm.trans h3) (by decide)
  change Same (SKTG.insert (End.tangle 0) E S) S
  unfold SKTG.insert
  rw [hs]
  simp only [if_pos hins, h0, hj]
  have hsep' : Sep2 (S.strands.map fun s => (e s.1, s.2.1, e s.2.2)) := by
    constructor
    · simpa [Function.comp_def] using hsep.1.map hei
    · simpa [Function.comp_def] using hsep.2.map hei
  have hne : ∀ (a : End) (k : ℕ), k < 2 → e a ≠ End.tangle k := by
    rintro (i | ⟨v, l⟩ | c) k hk h
    · have : i + 2 = k := Sum.inl.inj h
      omega
    · cases h
    · cases h
  have hs3 : ∀ s ∈ S.strands, e s.1 ≠ End.tangle 3 := fun s hs h =>
    start_ne_stop_of_valid hS hs hx ((hei (h.trans (rfl : _ = e (End.tangle 1)))).trans hx1.symm)
  have hs2 : ∀ s ∈ S.strands, e s.2.2 ≠ End.tangle 2 := fun s hs h =>
    start_ne_stop_of_valid hS hy hs
      (hy0.trans (hei (h.trans (rfl : _ = e (End.tangle 0)))).symm)
  have hL : Sep2 ((End.tangle 0, [], End.tangle 2) :: (End.tangle 3, [], End.tangle 1) ::
      S.strands.map fun s => (e s.1, s.2.1, e s.2.2)) := by
    simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or,
      not_exists, not_and, List.map_map, Function.comp_def] at hsep' ⊢
    exact ⟨⟨⟨by decide, fun s hs => hne _ 0 (by omega)⟩, fun s hs => hs3 s hs, hsep'.1⟩,
      ⟨⟨by decide, fun s hs => hs2 s hs⟩, fun s hs => hne _ 1 (by omega), hsep'.2⟩⟩
  obtain ⟨R₁, hR₁, e₁⟩ := exists_fuse_start
    (D := (juxt E S).setStrands ((End.tangle 0, [], End.tangle 2) ::
      (End.tangle 3, [], End.tangle 1) :: S.strands.map fun s => (e s.1, s.2.1, e s.2.2)))
    (a := End.tangle 0) (b := End.tangle 2) (.refl _) hL (by decide)
    ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hy), by rw [hy0]; rfl⟩
  have key : ∀ (j : ℕ) (ε : End), (∀ k, ε = End.tangle k → k = j) →
      (if e ε = End.tangle (j + 2) then End.tangle j else e ε) = ε := by
    rintro j (i | ⟨v, l⟩ | c) h
    · obtain rfl := h i rfl
      exact if_pos rfl
    · exact if_neg fun h => by cases h
    · exact if_neg fun h => by cases h
  have hstart : ∀ s ∈ S.strands,
      (if e s.1 = End.tangle 2 then End.tangle 0 else e s.1) = s.1 := fun s hs =>
    key 0 _ fun k hk => by
      have h3 := hlt s hs k (.inl hk)
      have h4 : k ≠ 1 := fun h => hs3 s hs (by rw [hk, h]; rfl)
      omega
  have hstop : ∀ s ∈ S.strands,
      (if e s.2.2 = End.tangle 3 then End.tangle 1 else e s.2.2) = s.2.2 := fun s hs =>
    key 1 _ fun k hk => by
      have h3 := hlt s hs k (.inr hk)
      have h4 : k ≠ 0 := fun h => hs2 s hs (by rw [hk, h]; rfl)
      omega
  rw [List.map_cons, List.map_map, List.map_congr_left (g := fun s => (s.1, s.2.1, e s.2.2))
    fun s hs => by simp only [Function.comp_apply, hstart s hs]] at hR₁
  have hR₂ : Sep2 ((End.tangle 3, [], End.tangle 1) ::
      S.strands.map fun s => (s.1, s.2.1, e s.2.2)) := by
    simp only [Sep2, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and,
      List.map_map, Function.comp_def] at hsep' ⊢
    exact ⟨⟨fun s hs h => absurd (hlt s hs 3 (.inl h)) (by omega), hsep.1⟩,
      fun s hs => hne _ 1 (by omega), hsep'.2⟩
  obtain ⟨R₂, hR₂, e₂⟩ := exists_fuse_stop (D := (juxt E S).setStrands R₁) (a := End.tangle 1)
    (b := End.tangle 3) hR₁ hR₂ (by decide)
    ⟨_, List.mem_map_of_mem hx, by simp only [hx1]; rfl⟩
  rw [List.map_map, (List.map_congr_left (g := id) fun s hs => by
    simp only [Function.comp_apply, hstop s hs, id]), List.map_id] at hR₂
  change Same ((fuse (End.tangle 3) (fuse (End.tangle 2) _)).setEnds 2) S
  erw [e₁, e₂]
  have hl : (juxt E S).loops = S.loops := by
    simp [juxt, hE, hm]
  exact ⟨h2, rfl, (Nat.zero_add _).symm, rfl, hR₂.symm, by
    change List.Perm _ (List.map _ (do let a ← (juxt E S).loops; pure (a : Cycle Mark)))
    rw [hl]⟩

end WFoamB.SKTG
