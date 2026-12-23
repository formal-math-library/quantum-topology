import Canon.Lemmas.WFoam.SKTG.Plane.Insert
import Canon.Lemmas.WFoam.SKTG.Plane.Moves

/-!
# Sticking a planar diagram onto an edge

A diagram with one end, stuck onto a bare strand, is a diagram with two ends, and sticking the first
diagram onto an edge is inserting the second one into it. So the results of both stick-ons are
planar.

## Main definitions

* `WFoamB.SKTG.stuckStrand`: a diagram stuck onto a bare strand.

## Main results

* `WFoamB.SKTG.relisted_stick`, `WFoamB.SKTG.relisted_stickLoop`.
* `WFoamB.SKTG.IsDiagram.stick`, `WFoamB.SKTG.IsDiagram.stickLoop`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram Function

variable {σ : Type} {S T : Diagram Bool} {sg : Bool}

/-- A bare strand. -/
def bareStrand : Diagram σ :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- A diagram with one end, stuck onto a bare strand at a vertex of sign `sg`. -/
def stuckStrand (sg : Bool) (S : Diagram σ) : Diagram σ :=
  stick (End.tangle 0) sg bareStrand S

/-- The name that the end of a diagram gets when the diagram is stuck onto a bare strand. -/
def stuckEnd (sg : Bool) (n : ℕ) (e : End) : End :=
  if e = End.tangle 0 then End.leg n (if sg then 2 else 1) else e

theorem stuckStrand_eq {S : Diagram σ} (h : S.HasSkeleton) (hS : S.ends = 1) : stuckStrand sg S =
    Diagram.mk 2 (S.vertices ++ [sg]) S.caps
      ((End.tangle 0, [], End.leg S.vertices.length (if sg then 1 else 0)) ::
        (End.leg S.vertices.length (if sg then 0 else 2), [], End.tangle 1) ::
          (S.mapEnds (stuckEnd sg S.vertices.length)).strands) S.loops S.chords := by
  have h0 : (bareStrand : Diagram σ).strandAt (End.tangle 0) =
      some (End.tangle 0, [], End.tangle 1) :=
    rfl
  have hm : ∀ m : Mark, m.map (· + 0) = m := by rintro ((c | c) | ⟨⟩) <;> rfl
  have he : ∀ e ∈ S.strandEnds, (if e.map (· + 2) (· + 0) (· + 0) = End.tangle 2 then
      End.leg S.vertices.length (if sg then 2 else 1) else e.map (· + 2) (· + 0) (· + 0)) =
        stuckEnd sg S.vertices.length e := fun e he => by
    rcases mem_skeletonEnds_cases (h.subset he) with ⟨k, hk, rfl⟩ | ⟨v, -, l, rfl⟩ | ⟨c, -, rfl⟩
    · obtain rfl : k = 0 := by omega
      rfl
    · exact (if_neg Sum.inr_ne_inl).trans (if_neg Sum.inr_ne_inl).symm
    · exact (if_neg Sum.inr_ne_inl).trans (if_neg Sum.inr_ne_inl).symm
  unfold stuckStrand stick
  rw [h0]
  simp only [if_pos hS, show (bareStrand : Diagram σ).vertices.length + S.vertices.length =
    S.vertices.length from Nat.zero_add _]
  have hstr : (((juxt bareStrand S).mapEnds
    fun x => if x = End.tangle (bareStrand : Diagram σ).ends then
      End.leg S.vertices.length (if sg then 2 else 1) else x).strands.erase
        (End.tangle 0, [], End.tangle 1)) =
          (S.mapEnds (stuckEnd sg S.vertices.length)).strands := by
    show List.erase ((End.tangle 0, [], End.tangle 1) :: List.map _ (List.map _ S.strands)) _ = _
    rw [List.erase_cons_head, List.map_map]
    refine List.map_congr_left fun s hs => Prod.ext (he s.1 (List.mem_flatMap.2 ⟨s, hs, by simp⟩))
      (Prod.ext ?_ (he s.2.2 (List.mem_flatMap.2 ⟨s, hs, by simp⟩)))
    exact (List.map_congr_left fun m _ => hm m).trans (List.map_id _)
  rw [hstr]
  have hl : (juxt bareStrand S).loops = S.loops :=
    (List.map_congr_left fun w _ => (List.map_congr_left fun m _ => hm m).trans
      (List.map_id _)).trans
      (List.map_id _)
  rw [hl, show (juxt bareStrand S).caps = S.caps from Nat.zero_add _]
  rfl

theorem isPlain_bareStrand : IsPlain bareStrand :=
  ⟨by decide, rfl, by decide, Or.inr rfl⟩

/-- A planar diagram with one end, stuck onto a bare strand, is planar. -/
theorem IsDiagram.stuckStrand (hS : IsDiagram S) (h1 : S.ends = 1) (sg : Bool) :
    IsDiagram (stuckStrand sg S) := by
  have hp : IsPlain (SKTG.stuckStrand sg S) :=
    isPlain_bareStrand.glue hS.isPlain (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg)))
  refine hp.isDiagram ?_
  rw [stuckStrand_eq hS.1.1 h1] at hp ⊢
  rw [planar_iff_exists_isLift hp.valid hp.caps hp.wen hp.ends]
  set n := S.vertices.length with hn
  set lI : Leg := if sg then 1 else 0 with hlI
  set lO : Leg := if sg then 0 else 2 with hlO
  set e := Diagram.mk 2 (S.vertices ++ [sg]) S.caps ((End.tangle 0, [], End.leg n lI) ::
    (End.leg n lO, [], End.tangle 1) :: (S.mapEnds (stuckEnd sg n)).strands)
      S.loops S.chords with he
  have key : ∀ {α : Type} {ι : α → α} {F : Mark → Bool → α} {E : End → α}, Follows ι F E E e ↔
      (E (End.leg n lI) = ι (E (End.tangle 0)) ∧ E (End.tangle 1) = ι (E (End.leg n lO))) ∧
        Follows ι F (fun e => E (stuckEnd sg n e)) (fun e => E (stuckEnd sg n e)) S := by
    intro α ι F E
    simp only [he, Follows, strands_mk, loops_mk, List.forall_mem_cons, Runs, mapEnds, setStrands,
      List.forall_mem_map]
    tauto
  intro F E hF
  have hleg : ∀ v l, stuckEnd sg n (End.leg v l) = End.leg v l := fun v l => if_neg Sum.inr_ne_inl
  have hvl : e.vertices.length = n + 1 := List.length_append
  obtain ⟨⟨hI, hO⟩, hSf⟩ := key.1 hF.follows
  have hSo : Obeys flowRule F (fun e => E (stuckEnd sg n e)) S := ⟨hSf, hF.crossing, fun v hv => by
    simp only [hleg]
    exact hF.vertex v (by omega)⟩
  have h0 : E (stuckEnd sg n (End.tangle 0)) = 0 := by
    simpa [h1] using hSo.sum_ends hS.1 hS.2.1 hS.2.2.1
  obtain ⟨FS, ES, hL⟩ :=
    (planar_iff_exists_isLift hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).1 hS.2.2.2.2 F _ hSo
  have hh := hL.tangle 0 (by omega)
  rw [h0, sub_eq_zero] at hh
  set z := E (End.tangle 0) with hz
  obtain ⟨h, hh'⟩ : ∃ h, ES (End.tangle 0) = (h, h) := ⟨(ES (End.tangle 0)).1, Prod.ext rfl hh.symm⟩
  have hv := hF.vertex n (by omega)
  let E' : End → ℚ × ℚ := fun
    | End.tangle i => if i = 0 then (h, h - z) else (h - z, h)
    | End.leg v l => if v < n then ES (End.leg v l) else
        if l = lI then (h - z, h) else if l = lO then (h, h - z) else (h, h)
    | End.cap _ => (h, h)
  have hE1 : ∀ v < n, ∀ l, E' (End.leg v l) = ES (End.leg v l) := fun v hv l => if_pos hv
  have hE2 : ∀ l, E' (End.leg n l) =
      if l = lI then (h - z, h) else if l = lO then (h, h - z) else (h, h) :=
    fun l => if_neg (lt_irrefl n)
  have hSe : ∀ e ∈ S.strandEnds, ES e = E' (stuckEnd sg n e) := fun e he => by
    rcases mem_skeletonEnds_cases (hS.1.1.subset he) with ⟨i, hi, rfl⟩ |
      ⟨v, hv, l, rfl⟩ | ⟨c, hc, rfl⟩
    · obtain rfl : i = 0 := by omega
      rw [hh', show stuckEnd sg n (End.tangle 0) = End.leg n _ from if_pos rfl, hE2]
      cases sg <;> rfl
    · rw [hleg, hE1 v hv]
    · rw [hS.2.1] at hc
      omega
  rw [show stuckEnd sg n (End.tangle 0) = End.leg n _ from if_pos rfl] at h0
  refine ⟨FS, E', ⟨⟨key.2 ⟨⟨?_, ?_⟩, (follows_congr (fun _ _ => rfl)
    (fun e he => hSe e (mem_strandEnds_of_mem_starts he)) fun e he =>
      hSe e (mem_strandEnds_of_mem_stops he)).1 hL.follows⟩, hL.crossing, fun v hv' => ?_⟩, hL.mark,
        fun v hv' l => ?_, fun i hi => ?_, fun _ => rfl⟩⟩
  · rw [hE2, if_pos rfl]
    rfl
  · rw [hE2]
    cases sg <;> rfl
  · rcases Nat.lt_or_ge v n with hv' | hv'
    · rw [hE1 v hv', hE1 v hv', hE1 v hv']
      exact hL.vertex v hv'
    · obtain rfl : v = n := by omega
      rw [hE2, hE2, hE2]
      cases sg <;> exact ⟨rfl, rfl, rfl⟩
  · rcases Nat.lt_or_ge v n with hv' | hv'
    · rw [hE1 v hv', ← hleg v l]
      exact hL.leg v hv' l
    · obtain rfl : v = n := by omega
      rw [hE2]
      have hI' : E (End.leg n lI) = -z := hI
      have hv' : E (End.leg n 0) + E (End.leg n 1) + E (End.leg n 2) = 0 := hv
      cases sg <;> simp only [hlI, hlO, if_true, Bool.false_eq_true, if_false] at hI' h0 ⊢ <;>
        fin_cases l <;> simp <;> linarith
  · have hi : i < 2 := hi
    interval_cases i
    · exact sub_sub_cancel h z
    · have hO' : E (End.tangle 1) = -E (End.leg n lO) := hO
      have hI' : E (End.leg n lI) = -z := hI
      have hv' : E (End.leg n 0) + E (End.leg n 1) + E (End.leg n 2) = 0 := hv
      rw [hO']
      show h - z - h = _
      cases sg <;> simp only [hlI, hlO, if_true, Bool.false_eq_true, if_false] at hI' h0 ⊢ <;>
        linarith

/-- Joining two different edges, for any order of the list of edges. -/
theorem relisted_fuse_of_perm {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {ε : End}
    {x y : Strand} {R : List Strand} (hp : d.strands.Perm (x :: y :: R)) (hx : x.2.2 = ε)
    (hy : y.1 = ε) : Relisted (fuse ε d) (d.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) :: R)) := by
  have hxm : x ∈ d.strands := hp.symm.subset List.mem_cons_self
  have hym : y ∈ d.strands := hp.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hxy : x ≠ y := fun h => by
    have hn : d.strands.Nodup := List.Nodup.of_map _ hs
    rw [hp.nodup_iff, h] at hn
    exact (List.nodup_cons.1 hn).1 List.mem_cons_self
  rw [fuse_of_ne (hx ▸ strandInto_of_mem_of_nodup ht hxm)
    (hy ▸ strandFrom_eq_some_of_mem hs hym) hxy]
  refine ⟨rfl, rfl, rfl, rfl, (List.Perm.cons _ ?_).symm, rfl⟩
  have h := (hp.erase x).erase y
  rwa [List.erase_cons_head, List.erase_cons_head] at h

/-- Joining edges at two ends, for any order of the list of edges. -/
theorem relisted_fuse_fuse {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {a b : End}
    {x y z t : Strand} {R : List Strand} (hp : d.strands.Perm (x :: y :: z :: t :: R))
    (hx : x.2.2 = a) (hy : y.1 = a) (hz : z.2.2 = b) (ht' : t.1 = b) :
    Relisted (fuse b (fuse a d)) (d.setStrands ((z.1, z.2.1 ++ t.2.1, t.2.2) ::
      (x.1, x.2.1 ++ y.2.1, y.2.2) :: R)) := by
  have h1 := relisted_fuse_of_perm hs ht hp hx hy
  have hn := nodup_fuse (ε := a) hs ht
  have hs' := ((h1.2.2.2.2.1.map fun s : Strand => s.1).nodup_iff.2 hn.1 :)
  have ht'' := ((h1.2.2.2.2.1.map fun s : Strand => s.2.2).nodup_iff.2 hn.2 :)
  exact ChordRel.relisted_trans (relisted_fuse_of_nodup h1 hn.1 hn.2 b)
    (relisted_fuse_of_perm hs' ht'' ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)) hz ht')

/-- Joining an edge at both of its ends, for any order of the list of edges. -/
theorem relisted_fuse_fuse_around {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    {a b : End} {x y z : Strand} {R : List Strand} (hp : d.strands.Perm (x :: y :: z :: R))
    (hx : x.2.2 = a) (hy : y.1 = a) (hz : z.2.2 = b) (hx' : x.1 = b) :
    Relisted (fuse b (fuse a d)) (d.setStrands ((z.1, z.2.1 ++ (x.2.1 ++ y.2.1), y.2.2) :: R)) := by
  have h1 := relisted_fuse_of_perm hs ht hp hx hy
  have hn := nodup_fuse (ε := a) hs ht
  have hs' := ((h1.2.2.2.2.1.map fun s : Strand => s.1).nodup_iff.2 hn.1 :)
  have ht' := ((h1.2.2.2.2.1.map fun s : Strand => s.2.2).nodup_iff.2 hn.2 :)
  exact ChordRel.relisted_trans (relisted_fuse_of_nodup h1 hn.1 hn.2 b)
    (relisted_fuse_of_perm hs' ht' (List.Perm.swap ..) hz hx')

/-- The edges of a juxtaposition whose ends are renamed, when the ends of the first part keep their
names. -/
theorem strands_mapEnds_juxt {f g : End → End} (hT : ∀ e ∈ T.strandEnds, f e = e)
    (hS : ∀ e ∈ S.strandEnds, f (e.map (· + T.ends) (· + T.vertices.length) (· + T.caps)) =
      (g e).map (· + T.ends) (· + T.vertices.length) (· + T.caps)) :
    ((juxt T S).mapEnds f).strands = T.strands ++ (S.mapEnds g).strands.map fun t =>
      (t.1.map (· + T.ends) (· + T.vertices.length) (· + T.caps),
        t.2.1.map (Mark.map (· + T.chords.length)),
        t.2.2.map (· + T.ends) (· + T.vertices.length) (· + T.caps)) := by
  have hmem : ∀ {d : Diagram Bool} {t : Strand}, t ∈ d.strands →
      t.1 ∈ d.strandEnds ∧ t.2.2 ∈ d.strandEnds := fun ht =>
    ⟨List.mem_flatMap.2 ⟨_, ht, by simp⟩, List.mem_flatMap.2 ⟨_, ht, by simp⟩⟩
  simp only [mapEnds, juxt, setStrands, strands_mk, List.map_append, List.map_map]
  refine congrArg₂ _ ?_ (List.map_congr_left fun t ht => Prod.ext (hS _ (hmem ht).1) (Prod.ext rfl
    (hS _ (hmem ht).2)))
  conv_rhs => rw [← List.map_id T.strands]
  exact List.map_congr_left fun t ht =>
    Prod.ext (hT _ (hmem ht).1) (Prod.ext rfl (hT _ (hmem ht).2))

/-- The edges of the two diagrams that are stuck together, at the new vertex. -/
theorem strands_sticking (hT : T.HasSkeleton) (hS : S.HasSkeleton) (h1 : S.ends = 1) (sg : Bool) :
    ((juxt T S).mapEnds fun x => if x = End.tangle T.ends then
        End.leg (S.vertices.length + T.vertices.length) (if sg then 2 else 1) else x).strands =
      T.strands ++ (S.mapEnds (stuckEnd sg S.vertices.length)).strands.map fun t =>
        (t.1.map (· + T.ends) (· + T.vertices.length) (· + T.caps),
          t.2.1.map (Mark.map (· + T.chords.length)),
          t.2.2.map (· + T.ends) (· + T.vertices.length) (· + T.caps)) := by
  refine strands_mapEnds_juxt (fun e he => if_neg (ne_tangle_of_mem hT 0 e he)) fun e he => ?_
  rcases mem_skeletonEnds_cases (hS.subset he) with ⟨k, hk, rfl⟩ | ⟨v, -, l, rfl⟩ | ⟨c, -, rfl⟩
  · obtain rfl : k = 0 := by omega
    exact if_pos (congrArg End.tangle (Nat.zero_add _))
  · exact (if_neg Sum.inr_ne_inl).trans (congrArg _ (if_neg Sum.inr_ne_inl).symm)
  · exact (if_neg Sum.inr_ne_inl).trans (congrArg _ (if_neg Sum.inr_ne_inl).symm)

/-- The ends of a diagram stuck onto a bare strand: an edge starts at the first and one stops at the
second. -/
theorem stuck_ends (hS : IsDiagram S) (h1 : S.ends = 1) (sg : Bool) :
    Insertable (stuckStrand sg S) ∧ (stuckStrand sg S).isOut (End.tangle 0) = false ∧
      End.tangle 0 ∈ (stuckStrand sg S).starts ∧ End.tangle 1 ∈ (stuckStrand sg S).stops := by
  have h0 : End.tangle 0 ∈ (stuckStrand sg S).starts := by
    rw [stuckStrand_eq hS.1.1 h1]
    exact List.mem_cons_self
  have h2 : End.tangle 1 ∈ (stuckStrand sg S).stops := by
    rw [stuckStrand_eq hS.1.1 h1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have h3 : (stuckStrand sg S).isOut (End.tangle 0) = false := by
    have := HasSkeleton.not_mem_stops (hS.stuckStrand h1 sg).1.1 h0
    rwa [← isOut_iff, Bool.not_eq_true] at this
  refine ⟨⟨by rw [stuckStrand_eq hS.1.1 h1]; rfl, ?_⟩, h3, h0, h2⟩
  rw [h3, isOut_iff.2 h2]
  decide

/-- **Sticking onto an edge is inserting the diagram stuck onto a bare strand.** -/
theorem relisted_stick (hT : IsDiagram T) (hS : IsDiagram S) (h1 : S.ends = 1)
    (sg : Bool) (ε : End) :
    Relisted (SKTG.insert ε T (stuckStrand sg S)) (SKTG.stick ε sg T S) := by
  obtain ⟨hins, hout, h0, h2⟩ := stuck_ends hS h1 sg
  unfold SKTG.insert SKTG.stick
  cases hs : T.strandAt ε with
  | none => exact ChordRel.relisted_refl T
  | some s =>
    have hsm : s ∈ T.strands := List.mem_of_find?_eq_some hs
    simp only [if_pos hins, hout, if_pos h1, Bool.false_eq_true, if_false]
    have hn := ((cutsAt_cutEdge hT hsm 0 0).juxt_facts hT.1 (hS.stuckStrand h1 sg).1 h0 h2).1
    have e : (juxt T (stuckStrand sg S)).setStrands ((s.1, [], End.tangle (T.ends + 0)) ::
        (End.tangle (T.ends + (1 - 0)), s.2.1, s.2.2) ::
          (juxt T (stuckStrand sg S)).strands.erase s) =
        juxt (T.setStrands ((s.1, [], End.tangle (T.ends + 0)) ::
          (End.tangle (T.ends + 1), s.2.1, s.2.2) :: T.strands.erase s)) (stuckStrand sg S) := by
      rw [show (juxt T (stuckStrand sg S)).strands.erase s = _ from List.erase_append_left _ hsm]
      rfl
    rw [e]
    have hR := congrArg (List.erase · s) (strands_sticking (T := T) hT.1.1 hS.1.1 h1 sg)
    rw [List.erase_append_left _ hsm] at hR
    have hgen : ∀ (p q r t : Strand) (A B : List Strand),
        (p :: q :: (A ++ r :: t :: B)).Perm (p :: r :: t :: q :: (A ++ B)) := fun p q r t A B =>
      List.perm_iff_count.2 fun a => by
        simp only [List.count_cons, List.count_append]
        omega
    have hp := relisted_fuse_fuse hn.1 hn.2 (a := End.tangle (T.ends + 0))
      (b := End.tangle (T.ends + 1))
      (by
        rw [stuckStrand_eq hS.1.1 h1]
        exact hgen _ _ _ _ _ _) rfl (congrArg End.tangle (Nat.add_comm ..))
          (congrArg End.tangle (Nat.add_comm ..)) rfl
    refine ChordRel.relisted_trans (relisted_setEnds hp T.ends) ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show (T.vertices ++ S.vertices) ++ [sg] = T.vertices ++ (stuckStrand sg S).vertices
      rw [stuckStrand_eq hS.1.1 h1, List.append_assoc]
      rfl
    · show T.caps + S.caps = T.caps + (stuckStrand sg S).caps
      rw [stuckStrand_eq hS.1.1 h1]
      rfl
    · show T.chords ++ S.chords = T.chords ++ (stuckStrand sg S).chords
      rw [stuckStrand_eq hS.1.1 h1]
      rfl
    · rw [Nat.add_comm T.vertices.length]
      exact (hR ▸ List.Perm.swap ..)
    · have hl : (juxt T (stuckStrand sg S)).loops = (juxt T S).loops := by
        rw [stuckStrand_eq hS.1.1 h1]
        rfl
      exact congrArg (fun L : List (List Mark) => L.map fun w => (w : Cycle Mark)) hl.symm

/-- **Sticking onto a closed component is inserting the diagram stuck onto a bare strand.** -/
theorem relisted_stickLoop (hT : IsDiagram T) (hS : IsDiagram S) (h1 : S.ends = 1) (sg : Bool)
    (k : ℕ) : Relisted (SKTG.insertLoop k T (stuckStrand sg S)) (SKTG.stickLoop k sg T S) := by
  obtain ⟨hins, hout, h0, h2⟩ := stuck_ends hS h1 sg
  unfold SKTG.insertLoop SKTG.stickLoop
  rcases Nat.lt_or_ge k T.loops.length with hk | hk
  · simp only [List.getElem?_eq_getElem hk, if_pos hins, hout, if_pos h1,
      Bool.false_eq_true, if_false]
    have hn := ((cutsAt_cutLoop hT hk 0 0).juxt_facts hT.1 (hS.stuckStrand h1 sg).1 h0 h2).1
    rw [cutLoop, List.getD_eq_getElem _ _ hk, List.rotate_zero] at hn
    have e : ((juxt T (stuckStrand sg S)).setStrands ((End.tangle (T.ends + (1 - 0)), T.loops[k],
        End.tangle (T.ends + 0)) :: (juxt T (stuckStrand sg S)).strands)).setLoops
          ((juxt T (stuckStrand sg S)).loops.eraseIdx k) =
        juxt ((T.setStrands ((End.tangle (T.ends + 1), T.loops[k], End.tangle (T.ends + 0)) ::
          T.strands)).setLoops (T.loops.eraseIdx k)) (stuckStrand sg S) := by
      rw [show (juxt T (stuckStrand sg S)).loops.eraseIdx k =
        _ from List.eraseIdx_append_of_lt_length hk _]
      rfl
    rw [e]
    have hl : (juxt T (stuckStrand sg S)).loops = (juxt T S).loops := by
      rw [stuckStrand_eq hS.1.1 h1]
      rfl
    have hgen : ∀ (p r t : Strand) (A B : List Strand),
        (p :: (A ++ r :: t :: B)).Perm (p :: r :: t :: (A ++ B)) := fun p r t A B =>
      List.perm_iff_count.2 fun a => by
        simp only [List.count_cons, List.count_append]
        omega
    have hp := relisted_fuse_fuse_around hn.1 hn.2 (a := End.tangle (T.ends + 0))
      (b := End.tangle (T.ends + 1))
      (by
        rw [stuckStrand_eq hS.1.1 h1]
        exact hgen _ _ _ _ _) rfl (congrArg End.tangle (Nat.add_comm ..))
          (congrArg End.tangle (Nat.add_comm ..)) rfl
    refine ChordRel.relisted_trans (relisted_setEnds hp T.ends) ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show (T.vertices ++ S.vertices) ++ [sg] = T.vertices ++ (stuckStrand sg S).vertices
      rw [stuckStrand_eq hS.1.1 h1, List.append_assoc]
      rfl
    · show T.caps + S.caps = T.caps + (stuckStrand sg S).caps
      rw [stuckStrand_eq hS.1.1 h1]
      rfl
    · show T.chords ++ S.chords = T.chords ++ (stuckStrand sg S).chords
      rw [stuckStrand_eq hS.1.1 h1]
      rfl
    · rw [Nat.add_comm T.vertices.length, strands_sticking hT.1.1 hS.1.1 h1 sg]
      simp only [List.map_nil, List.append_nil, List.nil_append]
      exact List.Perm.refl _
    · have h := (congrArg (List.eraseIdx · k) hl).symm.trans
        (List.eraseIdx_append_of_lt_length hk _)
      exact congrArg (fun L : List (List Mark) => L.map fun w => (w : Cycle Mark)) h
  · simp only [List.getElem?_eq_none hk]
    exact ChordRel.relisted_refl T

/-- A planar diagram with one end, stuck onto an edge of a planar diagram, gives a planar diagram.
-/
theorem IsDiagram.stick (hT : IsDiagram T) (hS : IsDiagram S) (ε : End) (sg : Bool) :
    IsDiagram (SKTG.stick ε sg T S) := by
  by_cases h1 : S.ends = 1
  · exact (hT.insert (hS.stuckStrand h1 sg) ε).relisted (relisted_stick hT hS h1 sg ε)
  · unfold SKTG.stick
    split
    · exact hT
    · rwa [if_neg h1]

/-- A planar diagram with one end, stuck onto a closed component of a planar diagram, gives a planar
diagram. -/
theorem IsDiagram.stickLoop (hT : IsDiagram T) (hS : IsDiagram S) (k : ℕ) (sg : Bool) :
    IsDiagram (SKTG.stickLoop k sg T S) := by
  by_cases h1 : S.ends = 1
  · exact (hT.insertLoop (hS.stuckStrand h1 sg) k).relisted (relisted_stickLoop hT hS h1 sg k)
  · unfold SKTG.stickLoop
    split
    · exact hT
    · rwa [if_neg h1]

end WFoamB.SKTG
