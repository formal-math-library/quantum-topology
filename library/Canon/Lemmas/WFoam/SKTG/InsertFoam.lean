import Canon.Lemmas.WFoam.SKTG.SpliceOpened
import Canon.Lemmas.WFoam.SKTG.OpenedUnzip
import Canon.Lemmas.WFoam.SKTG.StickFoam

/-!
# The foam of an insertion with the closed components cut open

The foam of an insertion into an edge is the insertion of the foams, as no leg changes its
direction. With the closed components cut open it is the first foam cut at the edge and joined to
the second, with the pairs of the second foam moved in front of those of the first.

## Main definitions

* `WFoamB.SKTG.insertPerm`: the new numbers of the pairs.

## Main results

* `WFoamB.SKTG.toFoam_insert`: the foam of an insertion.
* `WFoamB.SKTG.same_openLoops_insert`: an insertion cut open.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- More edges, away from an end at which no edge closes up, do not change the joining there. -/
theorem fuse_setStrands_append {ε : End} {d : Diagram σ} (hc : (ε, ε) ∉ d.arcs)
    {X : List Strand} (hX : ∀ s ∈ X, s.1 ≠ ε ∧ s.2.2 ≠ ε) (L : List (List Mark)) :
    fuse ε ((d.setStrands (d.strands ++ X)).setLoops L) =
      ((fuse ε d).setStrands ((fuse ε d).strands ++ X)).setLoops L := by
  set e := (d.setStrands (d.strands ++ X)).setLoops L
  have hI : e.strandInto ε = d.strandInto ε := by
    unfold strandInto
    simp only [e, setStrands, setLoops, strands_mk, List.find?_append]
    rw [List.find?_eq_none.2 fun p hp h => (hX p hp).2 (of_decide_eq_true h), Option.or_none]
  have hF : e.strandFrom ε = d.strandFrom ε := by
    unfold strandFrom
    simp only [e, setStrands, setLoops, strands_mk, List.find?_append]
    rw [List.find?_eq_none.2 fun p hp h => (hX p hp).1 (of_decide_eq_true h), Option.or_none]
  cases hx : d.strandInto ε with
  | none => rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none (hI.trans hx)]
  | some x =>
    cases hy : d.strandFrom ε with
    | none => rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none (hF.trans hy)]
    | some y =>
      have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
      have hxe : x.2.2 = ε := by simpa using List.find?_some hx
      have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
      have hye : y.1 = ε := by simpa using List.find?_some hy
      have hxy : x ≠ y := fun h => hc (List.mem_map.2 ⟨y, hym, by rw [hye, ← h, hxe]⟩)
      rw [Diagram.fuse_of_ne hx hy hxy, Diagram.fuse_of_ne (hI.trans hx) (hF.trans hy) hxy]
      have hye' : y ∈ d.strands.erase x := (List.mem_erase_of_ne hxy.symm).2 hym
      simp only [e, setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
        chords_mk, List.cons_append]
      rw [List.erase_append_left _ hxm, List.erase_append_left _ hye']

end Diagram

namespace SKTG

variable {σ : Type}

/-- The pairs of the second diagram are moved in front of those of the first. -/
def insertPerm (n L M k : ℕ) : ℕ :=
  if k < n then k else if k < n + 2 * L then k + 2 * M
  else if k < n + 2 * L + 2 * M then k - 2 * L else k

theorem insertPerm_lt {n L M k : ℕ} (h : k < n + 2 * L + 2 * M) :
    insertPerm n L M k < n + 2 * L + 2 * M := by
  unfold insertPerm
  split_ifs <;> omega

variable {a b : Diagram σ} {ε : End}

/-- The diagram that an insertion joins: the first cut at the end, beside the second. -/
def insertJoin (s : Strand) (i : ℕ) (a b : Diagram σ) : Diagram σ :=
  (juxt a b).setStrands ((s.1, [], End.tangle (a.ends + i)) ::
    (End.tangle (a.ends + (1 - i)), s.2.1, s.2.2) :: (juxt a b).strands.erase s)

/-- An insertion into an edge is two joinings. -/
theorem insert_eq_fuse {s : Strand} (hs : a.strandAt ε = some s) (h : Insertable b) :
    SKTG.insert ε a b =
      (fuse (End.tangle (a.ends + (1 - if b.isOut (End.tangle 0) then 1 else 0)))
        (fuse (End.tangle (a.ends + if b.isOut (End.tangle 0) then 1 else 0))
          (insertJoin s (if b.isOut (End.tangle 0) then 1 else 0) a b))).setEnds a.ends := by
  unfold SKTG.insert insertJoin
  rw [hs]
  simp only [if_pos h]

/-- The facts about the joined diagram that the two joinings need. -/
theorem insertJoin_facts (ha : a.HasSkeleton) (hb : b.HasSkeleton) {s : Strand}
    (hs : a.strandAt ε = some s) (h : Insertable b) {i : ℕ}
    (hi : i = if b.isOut (End.tangle 0) then 1 else 0) :
    let D := insertJoin s i a b
    D.starts.Nodup ∧ D.stops.Nodup ∧
      (End.tangle (a.ends + i) ∈ D.starts ∧ End.tangle (a.ends + i) ∈ D.stops) ∧
      (End.tangle (a.ends + (1 - i)) ∈ D.starts ∧ End.tangle (a.ends + (1 - i)) ∈ D.stops) ∧
      (End.tangle (a.ends + i), End.tangle (a.ends + i)) ∉ D.arcs ∧
      (End.tangle (a.ends + (1 - i)), End.tangle (a.ends + (1 - i))) ∉
        (fuse (End.tangle (a.ends + i)) D).arcs ∧
      ∀ k, End.tangle k ∈ D.starts ++ D.stops → k < a.ends + 2 := by
  intro D
  set n := a.ends
  have hsm := (ArrowFlow.strandAt_some hs).1
  set sh := End.map (· + n) (· + a.vertices.length) (· + a.caps) with hsh
  have hst : D.starts.Perm (End.tangle (n + (1 - i)) :: (a.starts ++ b.starts.map sh)) := by
    have e : (juxt a b).strands.erase s = a.strands.erase s ++ b.strands.map (fun t : Strand =>
        ((sh t.1, t.2.1.map (Mark.map (· + a.chords.length)), sh t.2.2) : Strand)) :=
      List.erase_append_left _ hsm
    simp only [D, insertJoin, Diagram.starts, setStrands, strands_mk, e, List.map_cons,
      List.map_append, List.map_map]
    refine (List.Perm.swap ..).trans (List.Perm.cons _ ?_)
    exact (((List.perm_cons_erase hsm).map fun t : Strand => t.1).symm).append_right _
  have hsp : D.stops.Perm (End.tangle (n + i) :: (a.stops ++ b.stops.map sh)) := by
    have e : (juxt a b).strands.erase s = a.strands.erase s ++ b.strands.map (fun t : Strand =>
        ((sh t.1, t.2.1.map (Mark.map (· + a.chords.length)), sh t.2.2) : Strand)) :=
      List.erase_append_left _ hsm
    simp only [D, insertJoin, Diagram.stops, setStrands, strands_mk, e, List.map_cons,
      List.map_append, List.map_map]
    refine List.Perm.cons _ ?_
    exact (((List.perm_cons_erase hsm).map fun t : Strand => t.2.2).symm).append_right _
  obtain ⟨h2, hne⟩ := h
  have hi1 : i < 2 := by rw [hi]; split <;> omega
  have hbi : b.isOut (End.tangle i) = false ∧ b.isOut (End.tangle (1 - i)) = true := by
    rw [hi]
    cases h0 : b.isOut (End.tangle 0) <;> cases h1 : b.isOut (End.tangle 1) <;> simp_all
  have hia : ∀ {e}, e ∈ a.starts ++ a.stops → ∀ k, e = End.tangle k → k < n := fun {e} he k hk =>
    tangle_lt_of_mem (ha.subset ((List.mem_append.1 (hk ▸ he)).elim mem_strandEnds_of_mem_starts
      mem_strandEnds_of_mem_stops))
  have hib : ∀ {e}, e ∈ b.starts ++ b.stops → ∀ k, sh e = End.tangle k → ∃ q < 2,
      e = End.tangle q ∧ k = q + n := by
    intro e he k hk
    rcases e with q | ⟨v, l⟩ | c
    · have hq : q < b.ends := tangle_lt_of_mem (hb.subset ((List.mem_append.1 he).elim
        mem_strandEnds_of_mem_starts mem_strandEnds_of_mem_stops))
      exact ⟨q, h2 ▸ hq, rfl, (Sum.inl.inj hk).symm⟩
    · cases hk
    · cases hk
  have hys : End.tangle (1 - i) ∉ b.starts := fun hm =>
    HasSkeleton.not_mem_stops hb hm (isOut_iff.1 hbi.2)
  have hxp : End.tangle i ∉ b.stops := fun hm => by
    rw [← isOut_iff, hbi.1] at hm
    cases hm
  have hxs : End.tangle i ∈ b.starts := by
    rcases List.mem_flatMap.1 (hb.symm.subset (mem_skeletonEnds_tangle (show i < b.ends by omega)))
      with ⟨t, ht, he⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · exact List.mem_map.2 ⟨t, ht, he.symm⟩
    · exact absurd (List.mem_map.2 ⟨t, ht, he.symm⟩) hxp
  have hinj : Function.Injective sh := Diagram.shift_injective _ _ _
  have hns : D.starts.Nodup := by
    rw [hst.nodup_iff, List.nodup_cons, List.nodup_append, List.mem_append, not_or]
    refine ⟨⟨fun hm => by have := hia (List.mem_append_left _ hm) _ rfl; omega, fun hm => ?_⟩,
      HasSkeleton.nodup_starts ha, (List.nodup_map_iff hinj).2 (HasSkeleton.nodup_starts hb),
      fun x hx y hy he => ?_⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
      obtain ⟨q, -, rfl, hq⟩ := hib (List.mem_append_left _ he) _ hee
      exact hys (by rwa [show 1 - i = q by omega])
    · obtain ⟨e, hem, rfl⟩ := List.mem_map.1 hy
      rcases e with q | ⟨v, l⟩ | c
      · have := hia (List.mem_append_left _ hx) (q + n) he
        omega
      · have := lt_of_leg_mem_skeletonEnds (ha.subset
          (mem_strandEnds_of_mem_starts (show End.leg (v + a.vertices.length) l ∈ a.starts from
            (show x = End.leg (v + a.vertices.length) l from he) ▸ hx)))
        omega
      · have := lt_of_mem_skeletonEnds.2.2 (ha.subset
          (mem_strandEnds_of_mem_starts (show End.cap (c + a.caps) ∈ a.starts from
            (show x = End.cap (c + a.caps) from he) ▸ hx)))
        omega
  have hnp : D.stops.Nodup := by
    rw [hsp.nodup_iff, List.nodup_cons, List.nodup_append, List.mem_append, not_or]
    refine ⟨⟨fun hm => by have := hia (List.mem_append_right _ hm) _ rfl; omega, fun hm => ?_⟩,
      HasSkeleton.nodup_stops ha, (List.nodup_map_iff hinj).2 (HasSkeleton.nodup_stops hb),
      fun x hx y hy he => ?_⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
      obtain ⟨q, -, rfl, hq⟩ := hib (List.mem_append_right _ he) _ hee
      exact hxp (by rwa [show i = q by omega])
    · obtain ⟨e, hem, rfl⟩ := List.mem_map.1 hy
      rcases e with q | ⟨v, l⟩ | c
      · have := hia (List.mem_append_right _ hx) (q + n) he
        omega
      · have := lt_of_leg_mem_skeletonEnds (ha.subset
          (mem_strandEnds_of_mem_stops (show End.leg (v + a.vertices.length) l ∈ a.stops from
            (show x = End.leg (v + a.vertices.length) l from he) ▸ hx)))
        omega
      · have := lt_of_mem_skeletonEnds.2.2 (ha.subset
          (mem_strandEnds_of_mem_stops (show End.cap (c + a.caps) ∈ a.stops from
            (show x = End.cap (c + a.caps) from he) ▸ hx)))
        omega
  have hshi : ∀ q, sh (End.tangle q) = End.tangle (n + q) := fun q =>
    congrArg End.tangle (Nat.add_comm q n)
  refine ⟨hns, hnp, ⟨hst.mem_iff.2 ?_, hsp.mem_iff.2 List.mem_cons_self⟩,
    ⟨hst.mem_iff.2 List.mem_cons_self, hsp.mem_iff.2 ?_⟩, fun hm => ?_, fun hm => ?_,
    fun k hk => ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hxs, hshi i⟩))
  · exact List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨_, isOut_iff.1 hbi.2, hshi _⟩))
  · obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    simp only [D, insertJoin, setStrands, strands_mk, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · have := hia (List.mem_append_left _ (List.mem_map.2 ⟨s, hsm, rfl⟩)) _ he.1
      omega
    · have := ChordRel.tangle_inj.1 he.1
      omega
    · rcases List.mem_append.1 (List.mem_of_mem_erase ht) with ht | ht
      · have := hia (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)) _ he.1
        omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        obtain ⟨q, -, hq, hqn⟩ := hib (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)) _ he.2
        exact hxp (List.mem_map.2 ⟨u, hu, by rw [hq]; exact congrArg End.tangle (by omega)⟩)
  · have hyd : (End.tangle (n + (1 - i)), s.2.2) ∈ D.arcs :=
      List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    have hne' : End.tangle (n + (1 - i)) ≠ s.2.2 := fun e => by
      have := hia (List.mem_append_right _ (List.mem_map.2 ⟨s, hsm, rfl⟩)) _ e.symm
      omega
    refine Diagram.not_mem_foldr_fuseArcs hns hnp hyd hne' (εs := [End.tangle (n + i)])
      (fun hm => ?_) (fun hm => ?_) ?_
    · rw [List.mem_singleton] at hm
      have := ChordRel.tangle_inj.1 hm
      omega
    · rw [List.mem_singleton] at hm
      have := hia (List.mem_append_right _ (List.mem_map.2 ⟨s, hsm, rfl⟩)) _ hm
      omega
    · rw [← arcs_foldr_fuse _ hns hnp]
      exact hm
  · have key : ∀ l l' : List End, (∀ e ∈ l, e ∈ a.starts ++ a.stops) →
        (∀ e ∈ l', e ∈ b.starts ++ b.stops) → End.tangle k ∈ l ++ l'.map sh → k < n + 2 := by
      intro l l' h1 h2' hk
      rcases List.mem_append.1 hk with hk | hk
      · have := hia (h1 _ hk) _ rfl
        omega
      · obtain ⟨e, he, hee⟩ := List.mem_map.1 hk
        obtain ⟨q, hq, -, rfl⟩ := hib (h2' _ he) _ hee
        omega
    rcases List.mem_append.1 hk with hk | hk
    · rcases List.mem_cons.1 (hst.mem_iff.1 hk) with hk | hk
      · have := ChordRel.tangle_inj.1 hk
        omega
      · exact key _ _ (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _) hk
    · rcases List.mem_cons.1 (hsp.mem_iff.1 hk) with hk | hk
      · have := ChordRel.tangle_inj.1 hk
        omega
      · exact key _ _ (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _) hk

/-- **The foam of an insertion into an edge** is the insertion of the foams. -/
theorem toFoam_insert (ha : a.HasSkeleton) (hb : b.HasSkeleton) (hε : (a.strandAt ε).isSome)
    (h : Insertable b) :
    toFoam (SKTG.insert ε a b) =
      SKTG.insert (flipEnd (foamType a) ε) (toFoam a) (toFoam b) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  set i := if b.isOut (End.tangle 0) then 1 else 0 with hi
  set n := a.ends with hn
  obtain ⟨hns, hnp, hx, hy, hxc, hyc, -⟩ := insertJoin_facts ha hb hs h hi
  set D := insertJoin s i a b with hD
  set R := SKTG.insert ε a b with hR
  set G := foamType (juxt a b) with hG
  have hRv : R.vertices = (juxt a b).vertices := by
    rw [hR, insert_eq_fuse hs h, Diagram.setEnds, vertices_mk, vertices_fuse, vertices_fuse]
    rfl
  have hleg : ∀ v l, (R.strandFrom (End.leg v l)).isSome =
      ((juxt a b).strandFrom (End.leg v l)).isSome := fun v l => by
    have hne : ∀ k, End.leg v l ≠ End.tangle k := fun k => Diagram.leg_ne_tangle v l k
    have hns' : (fuse (End.tangle (n + i)) D).starts.Nodup :=
      (nodup_foldr_fuse [End.tangle (n + i)] hns hnp).1
    have hnp' : (fuse (End.tangle (n + i)) D).stops.Nodup :=
      (nodup_foldr_fuse [End.tangle (n + i)] hns hnp).2
    have hy' : End.tangle (n + (1 - i)) ∈ (fuse (End.tangle (n + i)) D).starts ∧
        End.tangle (n + (1 - i)) ∈ (fuse (End.tangle (n + i)) D).stops := by
      have hne' : End.tangle (n + (1 - i)) ≠ End.tangle (n + i) := fun e => by
        have := ChordRel.tangle_inj.1 e
        omega
      exact ⟨(mem_fuse hns hnp hx.2 hx.1 _).1.2 ⟨hy.1, hne'⟩,
        (mem_fuse hns hnp hx.2 hx.1 _).2.2 ⟨hy.2, hne'⟩⟩
    rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, hR, insert_eq_fuse hs h,
      ← hi, ← hn]
    show End.leg v l ∈ (fuse (End.tangle (n + (1 - i))) (fuse (End.tangle (n + i)) D)).starts ↔ _
    rw [(mem_fuse hns' hnp' hy'.2 hy'.1 _).1, (mem_fuse hns hnp hx.2 hx.1 _).1]
    simp only [ne_eq, hne, not_false_eq_true, and_true]
    have hsm := (ArrowFlow.strandAt_some hs).1
    have hp := (List.perm_cons_erase (List.mem_append_left
      (b.strands.map fun t : Strand => ((End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)
        t.1, t.2.1.map (Mark.map (· + a.chords.length)),
        End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) t.2.2) : Strand)) hsm)).map
        fun t : Strand => t.1
    simp only [hD, insertJoin, Diagram.starts, setStrands, strands_mk, List.map_cons,
      List.mem_cons, hne, false_or]
    exact (hp.mem_iff.trans List.mem_cons).symm
  have hF : foamType R = G := funext fun v => by
    unfold IsFoamOf.foamType at hG ⊢
    rw [hleg, hleg, hRv]
    rw [hG]
  have hj : relabel G (juxt a b) = juxt (toFoam a) (toFoam b) := by
    rw [hG, ← toFoam_eq_relabel]
    exact toFoam_juxt ha
  have hA : (toFoam a).strandAt (flipEnd (foamType a) ε) =
      some (flipEnd (foamType a) s.1, s.2.1, flipEnd (foamType a) s.2.2) := by
    show ((a.mapEnds (flipEnd (foamType a))).strandAt _) = _
    rw [strandAt_mapEnds (flipEnd_injective _), hs]
    rfl
  have hBo : ∀ q, (toFoam b).isOut (End.tangle q) = b.isOut (End.tangle q) := fun q => by
    show (b.mapEnds (flipEnd (foamType b))).isOut (flipEnd (foamType b) (End.tangle q)) = _
    exact isOut_mapEnds (flipEnd_injective _) _ b
  have hIns : Insertable (toFoam b) := ⟨h.1, by rw [hBo, hBo]; exact h.2⟩
  have hfs : ∀ e ∈ a.strandEnds, flipEnd G e = flipEnd (foamType a) e := by
    rintro (q | ⟨v, l⟩ | c) he
    · rfl
    · change End.leg v _ = End.leg v _
      rw [hG, foamType_juxt ha, if_pos (lt_of_leg_mem_skeletonEnds (ha.subset he))]
    · rfl
  rw [insert_eq_fuse hA hIns, hBo, ← hi, show (toFoam a).ends = n from rfl,
    toFoam_eq_relabel, hF]
  have hjoin : relabel G D = insertJoin
      (flipEnd (foamType a) s.1, s.2.1, flipEnd (foamType a) s.2.2) i (toFoam a) (toFoam b) := by
    have hsm := (ArrowFlow.strandAt_some hs).1
    unfold insertJoin
    rw [← hj, hD]
    unfold insertJoin
    simp only [relabel, Diagram.mapEnds, setVertices, setStrands, strands_mk, loops_mk, ends_mk,
      vertices_mk, caps_mk, chords_mk, List.map_cons]
    refine congrArg (fun ss => Diagram.mk _ _ _ ss _ _) ?_
    have e1 := hfs s.1 (List.mem_flatMap.2 ⟨s, hsm, by simp⟩)
    have e2 := hfs s.2.2 (List.mem_flatMap.2 ⟨s, hsm, by simp⟩)
    rw [← e1, ← e2]
    refine congrArg₂ List.cons rfl (congrArg₂ List.cons rfl ?_)
    refine (List.map_erase ?_ _).trans rfl
    intro x y e
    simp only [Prod.mk.injEq, (flipEnd_injective G).eq_iff] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  rw [← hjoin, hR, insert_eq_fuse hs h, ← hi, ← hn, ← hD]
  have hrel : ∀ (d : Diagram σ) (e : End), d.vertices = (juxt a b).vertices →
      relabel G (fuse e d) = fuse (flipEnd G e) (relabel G d) := fun d e hd => by
    unfold relabel
    rw [vertices_fuse, fuse_setVertices, fuse_mapEnds (flipEnd_injective G)]
  have hDv : D.vertices = (juxt a b).vertices := rfl
  rw [show (fuse (End.tangle (n + (1 - i))) (fuse (End.tangle (n + i)) (relabel G D))) =
      relabel G (fuse (End.tangle (n + (1 - i))) (fuse (End.tangle (n + i)) D)) by
    rw [hrel _ _ ((vertices_fuse _ _).trans hDv), hrel _ _ hDv]
    rfl]
  rfl

/-- The renaming of the joined diagram into the cut one. -/
def insertShift (n L : ℕ) : End → End :=
  End.map (fun k => if k < n then k else k + (2 * L + 2)) id id

theorem insertShift_injective (n L : ℕ) : Function.Injective (insertShift n L) :=
  End.map_injective (fun p q e => by
    replace e : (if p < n then p else p + (2 * L + 2)) = if q < n then q else q + (2 * L + 2) := e
    split_ifs at e <;> omega) Function.injective_id Function.injective_id

theorem insertShift_tangle {n L k : ℕ} (h : n ≤ k) :
    insertShift n L (End.tangle k) = End.tangle (k + (2 * L + 2)) :=
  congrArg End.tangle (if_neg (by omega))

theorem insertShift_old {n L : ℕ} {e : End} (h : ∀ k, e = End.tangle k → k < n) :
    insertShift n L e = e := by
  rcases e with k | ⟨v, l⟩ | c
  · exact congrArg End.tangle (if_pos (h k rfl))
  · rfl
  · rfl

/-- The pairs of the two diagrams in the cut one. -/
def insertPairs (a b : Diagram σ) : List Strand :=
  pairEdges a.ends a.loops.reverse ++ pairEdges (a.ends + 2 * a.loops.length + 4)
    (b.loops.map fun w => w.map (Mark.map (· + a.chords.length))).reverse

/-- The first diagram cut beside the second one, and the joined diagram. -/
theorem same_juxt_openEdge (ha : a.HasSkeleton) (hb2 : b.ends = 2) {s : Strand}
    (hs : a.strandAt ε = some s) (i : ℕ) :
    let C := (juxt (openEdge ε (openLoops a)) (openLoops b)).mapEnds
      (spliceEnd (a.ends + 2 * a.loops.length) i)
    let D := (insertJoin s i a b).mapEnds (insertShift a.ends a.loops.length)
    Same C (((D.setStrands (D.strands ++ insertPairs a b)).setLoops []).setEnds C.ends) := by
  intro C D
  set n := a.ends with hn
  set L := a.loops.length with hL
  set N := n + 2 * L with hN
  have hsm := (ArrowFlow.strandAt_some hs).1
  have hat : (openLoops a).strandAt ε = some s := by
    unfold Diagram.strandAt at hs ⊢
    rw [strands_openLoops, List.find?_append, hs]
    rfl
  have hcut : openEdge ε (openLoops a) = Diagram.mk (N + 2) a.vertices a.caps
      ((s.1, [], End.tangle N) :: (End.tangle (N + 1), s.2.1, s.2.2) ::
        (a.strands.erase s ++ pairEdges n a.loops.reverse)) [] a.chords := by
    unfold Diagram.openEdge
    rw [hat]
    simp only [strands_openLoops, List.erase_append_left _ hsm]
    rfl
  have hsh : (juxt a b).strands.erase s = a.strands.erase s ++ b.strands.map fun t : Strand =>
      ((End.map (· + n) (· + a.vertices.length) (· + a.caps) t.1,
        t.2.1.map (Mark.map (· + a.chords.length)),
        End.map (· + n) (· + a.vertices.length) (· + a.caps) t.2.2) : Strand) :=
    List.erase_append_left _ hsm
  set M1 := fun t : Strand => ((spliceEnd N i t.1, t.2.1, spliceEnd N i t.2.2) : Strand) with hM1
  set F1 := fun t : Strand =>
    ((insertShift n L t.1, t.2.1, insertShift n L t.2.2) : Strand) with hF1
  set sB := fun t : Strand => ((End.map (· + (N + 2)) (· + a.vertices.length) (· + a.caps) t.1,
    t.2.1.map (Mark.map (· + a.chords.length)),
    End.map (· + (N + 2)) (· + a.vertices.length) (· + a.caps) t.2.2) : Strand) with hsB
  set sb := fun t : Strand => ((End.map (· + n) (· + a.vertices.length) (· + a.caps) t.1,
    t.2.1.map (Mark.map (· + a.chords.length)),
    End.map (· + n) (· + a.vertices.length) (· + a.caps) t.2.2) : Strand) with hsb
  have hold : ∀ e, (∀ k, e = End.tangle k → k < n) → spliceEnd N i e = e := by
    rintro (k | ⟨v, l⟩ | c) he
    · have := he k rfl
      exact spliceEnd_old (Or.inl (by omega))
    · exact spliceEnd_leg _ _ _ _
    · exact spliceEnd_cap _ _ _
  have hae : ∀ t ∈ a.strands, ∀ k, (t.1 = End.tangle k ∨ t.2.2 = End.tangle k) → k < n :=
    fun t ht k hk => ha.lt_ends_of_mem ht hk
  have hA : ∀ t ∈ a.strands, M1 t = F1 t := fun t ht => by
    simp only [hM1, hF1, hold t.1 fun k hk => hae t ht k (Or.inl hk),
      hold t.2.2 fun k hk => hae t ht k (Or.inr hk),
      insertShift_old fun k hk => hae t ht k (Or.inl hk),
      insertShift_old fun k hk => hae t ht k (Or.inr hk)]
  have hB : ∀ t, M1 (sB t) = F1 (sb t) := fun t => by
    have key : ∀ e, spliceEnd N i (End.map (· + (N + 2)) (· + a.vertices.length) (· + a.caps) e) =
        insertShift n L (End.map (· + n) (· + a.vertices.length) (· + a.caps) e) := by
      rintro (k | ⟨v, l⟩ | c)
      · refine (spliceEnd_old (Or.inr (show N + 2 ≤ k + (N + 2) by omega))).trans ?_
        exact congrArg End.tangle ((show k + (N + 2) = k + n + (2 * L + 2) by omega).trans
          (if_neg (show ¬k + n < n by omega)).symm)
      · exact spliceEnd_leg _ _ _ _
      · exact spliceEnd_cap _ _ _
    simp only [hM1, hF1, hsB, hsb, key]
  have hAp : (pairEdges n a.loops.reverse).map M1 = pairEdges n a.loops.reverse := by
    refine (map_pairEdges id fun q hq => ?_).trans (by rw [List.map_id])
    rw [List.length_reverse] at hq
    exact spliceEnd_old (Or.inl (by omega))
  have hBp : (pairEdges 2 b.loops.reverse).map (M1 ∘ sB) = pairEdges (N + 4)
      (b.loops.map fun w => w.map (Mark.map (· + a.chords.length))).reverse := by
    rw [← List.map_reverse]
    refine map_pairEdges (r := fun e =>
      spliceEnd N i (End.map (· + (N + 2)) (· + a.vertices.length) (· + a.caps) e))
      (fun w : List Mark => w.map (Mark.map (· + a.chords.length))) fun q _ => ?_
    refine (spliceEnd_old (Or.inr (show N + 2 ≤ 2 + q + (N + 2) by omega))).trans ?_
    exact congrArg End.tangle (by omega)
  have hs1 : F1 (s.1, [], End.tangle (n + i)) = M1 (s.1, [], End.tangle N) := by
    simp only [hM1, hF1, insertShift_old fun k hk => hae s hsm k (Or.inl hk),
      hold s.1 fun k hk => hae s hsm k (Or.inl hk), insertShift_tangle (Nat.le_add_right n i),
      spliceEnd_stop, show n + i + (2 * L + 2) = N + 2 + i by omega]
  have hs2 : F1 (End.tangle (n + (1 - i)), s.2.1, s.2.2) =
      M1 (End.tangle (N + 1), s.2.1, s.2.2) := by
    simp only [hM1, hF1, insertShift_old fun k hk => hae s hsm k (Or.inr hk),
      hold s.2.2 fun k hk => hae s hsm k (Or.inr hk), insertShift_tangle (Nat.le_add_right n (1 - i)),
      spliceEnd_start, show n + (1 - i) + (2 * L + 2) = N + 2 + (1 - i) by omega]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [C, hcut]; rfl
  · simp only [C, hcut]; rfl
  · simp only [C, hcut]; rfl
  · have hC : C.strands = ((s.1, [], End.tangle N) :: (End.tangle (N + 1), s.2.1, s.2.2) ::
        (a.strands.erase s ++ pairEdges n a.loops.reverse) ++
          ((b.strands ++ pairEdges 2 b.loops.reverse).map sB)).map M1 := by
      simp only [C, hcut]
      rw [show pairEdges 2 b.loops.reverse = pairEdges b.ends b.loops.reverse by rw [hb2]]
      rfl
    have hD : D.strands = ((s.1, [], End.tangle (n + i)) ::
        (End.tangle (n + (1 - i)), s.2.1, s.2.2) :: (a.strands.erase s ++ b.strands.map sb)).map
          F1 := by
      show ((_ :: _ :: (juxt a b).strands.erase s : List Strand)).map F1 = _
      rw [hsh]
    refine List.Perm.symm ?_
    show C.strands.Perm (D.strands ++ insertPairs a b)
    rw [hC, hD]
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_map, hs1, hs2, hAp, hBp]
    rw [show (a.strands.erase s).map M1 = (a.strands.erase s).map F1 from
        List.map_congr_left fun t ht => hA t (List.mem_of_mem_erase ht),
      show b.strands.map (M1 ∘ sB) = b.strands.map (F1 ∘ sb) from
        List.map_congr_left fun t _ => hB t]
    refine ((?_ : List.Perm _ _).cons _).cons _
    simp only [insertPairs, ← hn, ← hL, ← hN, List.perm_iff_count, List.count_append]
    intro z
    omega
  · simp only [C, hcut]; exact List.Perm.refl _

/-- The joined diagram beside the pairs has its starts and stops apart. -/
theorem nodup_insertJoin_pairs (ha : a.HasSkeleton) (hb : b.HasSkeleton) {s : Strand}
    (hs : a.strandAt ε = some s) (h : Insertable b) {i : ℕ}
    (hi : i = if b.isOut (End.tangle 0) then 1 else 0) :
    let D := (insertJoin s i a b).mapEnds (insertShift a.ends a.loops.length)
    let D' := (D.setStrands (D.strands ++ insertPairs a b)).setLoops []
    D'.starts.Nodup ∧ D'.stops.Nodup := by
  intro D D'
  obtain ⟨hns, hnp, -, -, -, -, hlt⟩ := insertJoin_facts ha hb hs h hi
  set n := a.ends with hn
  set L := a.loops.length with hL
  set N := n + 2 * L with hN
  set lb := b.loops.map fun w => w.map (Mark.map (· + a.chords.length)) with hlb
  have hfi := insertShift_injective n L
  suffices ∀ p : Strand → End, ((p = fun t => t.1) ∨ (p = fun t => t.2.2)) →
      ((D.strands ++ insertPairs a b).map p).Nodup from
    ⟨this _ (Or.inl rfl), this _ (Or.inr rfl)⟩
  intro p hp
  have hDn : (D.strands.map p).Nodup := by
    rcases hp with rfl | rfl
    · show D.starts.Nodup
      simp only [D, starts_mapEnds]
      exact (List.nodup_map_iff hfi).2 hns
    · show D.stops.Nodup
      simp only [D, stops_mapEnds]
      exact (List.nodup_map_iff hfi).2 hnp
  have hXk : (insertPairs a b).map p = (((List.range L).map fun j => n + 2 * j) ++
      (List.range lb.length).map fun j => N + 4 + 2 * j).map fun q =>
        p (End.tangle (q + 1), [], End.tangle q) := by
    have hz : ∀ (m : ℕ) (Ls : List (List Mark)), (pairEdges m Ls).map p =
        ((List.range Ls.length).map fun j => m + 2 * j).map fun q =>
          p (End.tangle (q + 1), [], End.tangle q) := fun m Ls => by
      rw [List.map_map, List.range_eq_range', ← List.zipIdx_map_snd, pairEdges, List.map_map,
        List.map_map]
      refine List.map_congr_left fun u _ => ?_
      rcases hp with rfl | rfl <;> rfl
    rw [insertPairs, List.map_append, hz, hz, List.length_reverse, List.length_reverse,
      List.map_append]
  have hq : Function.Injective fun q => p (End.tangle (q + 1), [], End.tangle q) :=
    fun q q' e => by rcases hp with rfl | rfl <;> simpa [ChordRel.tangle_inj] using e
  rw [List.map_append, List.nodup_append, hXk, List.nodup_map_iff hq, List.nodup_append]
  refine ⟨hDn, ⟨(List.nodup_map_iff fun u v (e : n + 2 * u = n + 2 * v) => by omega).2
      List.nodup_range,
    (List.nodup_map_iff fun u v (e : N + 4 + 2 * u = N + 4 + 2 * v) => by omega).2
      List.nodup_range, fun u hu v hv e => ?_⟩, fun z hz w hw e => ?_⟩
  · simp only [List.mem_map, List.mem_range] at hu hv
    obtain ⟨j, hj, rfl⟩ := hu
    obtain ⟨j', -, rfl⟩ := hv
    omega
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    have hq2 : (n ≤ q ∧ q + 2 ≤ N) ∨ N + 4 ≤ q := by
      simp only [List.mem_append, List.mem_map, List.mem_range] at hq'
      rcases hq' with ⟨j, hj, rfl⟩ | ⟨j, -, rfl⟩ <;> omega
    have hk : ∀ e ∈ (insertJoin s i a b).starts ++ (insertJoin s i a b).stops, ∀ r,
        insertShift n L e = End.tangle r → r < n ∨ (N + 2 ≤ r ∧ r < N + 4) := by
      intro e he r hr
      rcases e with k | ⟨v, l⟩ | c
      · have h3 := hlt k he
        have h4 : (if k < n then k else k + (2 * L + 2)) = r := Sum.inl.inj hr
        split_ifs at h4 <;> omega
      · cases hr
      · cases hr
    rcases hp with rfl | rfl <;> simp only at e
    · rcases hk _ (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)) _ e with h3 | h3 <;>
        omega
    · rcases hk _ (List.mem_append_right _ (List.mem_map.2 ⟨t, ht, rfl⟩)) _ e with h3 | h3 <;>
        omega

/-- The joinings in the cut diagram are those of the insertion. -/
theorem foldr_fuse_insertPairs (ha : a.HasSkeleton) (hb : b.HasSkeleton) {s : Strand}
    (hs : a.strandAt ε = some s) (h : Insertable b) {i : ℕ}
    (hi : i = if b.isOut (End.tangle 0) then 1 else 0) (vs : List Bool) (M : ℕ) :
    let f := insertShift a.ends a.loops.length
    let D := (insertJoin s i a b).mapEnds f
    let R := fuse (End.tangle (a.ends + (1 - i)))
      (fuse (End.tangle (a.ends + i)) (insertJoin s i a b))
    (spliceClosing (a.ends + 2 * a.loops.length) M vs i).fused.foldr fuse
        ((D.setStrands (D.strands ++ insertPairs a b)).setLoops []) =
      ((R.mapEnds f).setStrands ((R.mapEnds f).strands ++ insertPairs a b)).setLoops [] := by
  intro f D R
  obtain ⟨hns, hnp, -, -, hxc, hyc, -⟩ := insertJoin_facts ha hb hs h hi
  have hi1 : i < 2 := by rw [hi]; split <;> omega
  have hfi : Function.Injective f := insertShift_injective _ _
  have harc : ∀ {d : Diagram σ} {e : End}, (e, e) ∉ d.arcs → (f e, f e) ∉ (d.mapEnds f).arcs :=
    fun {d e} hde hm => by
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simp only [Prod.mk.injEq, hfi.eq_iff] at he
    exact hde (List.mem_map.2 ⟨u, hu, Prod.ext he.1 he.2⟩)
  have hfx : f (End.tangle (a.ends + i)) = End.tangle (a.ends + 2 * a.loops.length + 2 + i) :=
    (insertShift_tangle (Nat.le_add_right _ _)).trans (congrArg End.tangle (by omega))
  have hfy : f (End.tangle (a.ends + (1 - i))) =
      End.tangle (a.ends + 2 * a.loops.length + 2 + (1 - i)) :=
    (insertShift_tangle (Nat.le_add_right _ _)).trans (congrArg End.tangle (by omega))
  have hX : ∀ k, a.ends + 2 * a.loops.length ≤ k → k < a.ends + 2 * a.loops.length + 4 →
      ∀ t ∈ insertPairs a b, t.1 ≠ End.tangle k ∧ t.2.2 ≠ End.tangle k := by
    intro k hk hk' t ht
    rcases List.mem_append.1 ht with ht | ht <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    · have h2 : u.2 < a.loops.length := by simpa using (List.mem_zipIdx' hu).1
      constructor <;> intro e <;> (have := ChordRel.tangle_inj.1 e; omega)
    · constructor <;> intro e <;> (have := ChordRel.tangle_inj.1 e; omega)
  show fuse _ (fuse _ _) = _
  rw [List.foldr_nil, fuse_setStrands_append (hfx ▸ harc hxc) (hX _ (by omega) (by omega)), ← hfx,
    fuse_mapEnds hfi, fuse_setStrands_append (hfy ▸ harc hyc) (hX _ (by omega) (by omega)),
    ← hfy, fuse_mapEnds hfi]

/-- The names of the edges of an insertion after the splice and the renumbering. -/
theorem perm_insertPerm (ha : a.HasSkeleton) (hb : b.HasSkeleton) {s : Strand}
    (hs : a.strandAt ε = some s) (h : Insertable b) {i : ℕ}
    (hi : i = if b.isOut (End.tangle 0) then 1 else 0) (vs : List Bool) :
    let f := insertShift a.ends a.loops.length
    let P := spliceClosing (a.ends + 2 * a.loops.length) b.loops.length vs i
    let π := End.map (insertPerm a.ends a.loops.length b.loops.length) id id
    let R := fuse (End.tangle (a.ends + (1 - i)))
      (fuse (End.tangle (a.ends + i)) (insertJoin s i a b))
    (((R.mapEnds f).strands ++ insertPairs a b).map fun t : Strand =>
        ((π (P.ren t.1), t.2.1, π (P.ren t.2.2)) : Strand)).Perm
      (R.strands ++ pairEdges a.ends
        ((b.loops.map fun w => w.map (Mark.map (· + a.chords.length))).reverse ++
          a.loops.reverse)) := by
  intro f P π R
  obtain ⟨hns, hnp, hx, hy, -, -, hlt⟩ := insertJoin_facts ha hb hs h hi
  have hi1 : i < 2 := by rw [hi]; split <;> omega
  set n := a.ends with hn
  set L := a.loops.length with hL
  set D := insertJoin s i a b
  have hns' : (fuse (End.tangle (n + i)) D).starts.Nodup :=
    (nodup_foldr_fuse [End.tangle (n + i)] hns hnp).1
  have hnp' : (fuse (End.tangle (n + i)) D).stops.Nodup :=
    (nodup_foldr_fuse [End.tangle (n + i)] hns hnp).2
  have hne' : End.tangle (n + (1 - i)) ≠ End.tangle (n + i) := fun e => by
    have := ChordRel.tangle_inj.1 e
    omega
  have hy' : End.tangle (n + (1 - i)) ∈ (fuse (End.tangle (n + i)) D).starts ∧
      End.tangle (n + (1 - i)) ∈ (fuse (End.tangle (n + i)) D).stops :=
    ⟨(mem_fuse hns hnp hx.2 hx.1 _).1.2 ⟨hy.1, hne'⟩,
      (mem_fuse hns hnp hx.2 hx.1 _).2.2 ⟨hy.2, hne'⟩⟩
  have hk : ∀ e, e ∈ R.starts ∨ e ∈ R.stops → π (P.ren (f e)) = e := by
    rintro (k | ⟨v, l⟩ | c) he
    · obtain ⟨hm, h1, h2⟩ : End.tangle k ∈ D.starts ++ D.stops ∧ k ≠ n + i ∧ k ≠ n + (1 - i) := by
        rcases he with he | he
        · obtain ⟨h4, h6⟩ := (mem_fuse hns' hnp' hy'.2 hy'.1 _).1.1 he
          obtain ⟨h4, h5⟩ := (mem_fuse hns hnp hx.2 hx.1 _).1.1 h4
          exact ⟨List.mem_append_left _ h4, fun e => h5 (congrArg End.tangle e),
            fun e => h6 (congrArg End.tangle e)⟩
        · obtain ⟨h4, h6⟩ := (mem_fuse hns' hnp' hy'.2 hy'.1 _).2.1 he
          obtain ⟨h4, h5⟩ := (mem_fuse hns hnp hx.2 hx.1 _).2.1 h4
          exact ⟨List.mem_append_right _ h4, fun e => h5 (congrArg End.tangle e),
            fun e => h6 (congrArg End.tangle e)⟩
      have hkn : k < n := by
        have := hlt k hm
        omega
      rw [show f (Sum.inl k) = End.tangle k from insertShift_old fun q hq => by
        cases hq; exact hkn]
      refine congrArg End.tangle ?_
      show insertPerm n L _ (if k < n + 2 * L then k else k - 4) = k
      rw [if_pos (by omega), insertPerm, if_pos hkn]
    · rfl
    · rfl
  set lb := b.loops.map fun w => w.map (Mark.map (· + a.chords.length)) with hlb
  have hla : lb.reverse.length = b.loops.length := by simp [hlb]
  have e1 : (pairEdges n a.loops.reverse).map (fun t : Strand =>
      ((π (P.ren t.1), t.2.1, π (P.ren t.2.2)) : Strand)) =
      pairEdges (n + 2 * b.loops.length) a.loops.reverse := by
    refine (map_pairEdges (r := fun e => π (P.ren e)) id fun q hq => ?_).trans
      (by rw [List.map_id])
    rw [List.length_reverse] at hq
    refine congrArg End.tangle ?_
    show insertPerm n L _ (if n + q < n + 2 * L then n + q else n + q - 4) = _
    rw [if_pos (by omega), insertPerm, if_neg (by omega), if_pos (by omega)]
    omega
  have e2 : (pairEdges (n + 2 * L + 4) lb.reverse).map (fun t : Strand =>
      ((π (P.ren t.1), t.2.1, π (P.ren t.2.2)) : Strand)) = pairEdges n lb.reverse := by
    refine (map_pairEdges (r := fun e => π (P.ren e)) id fun q hq => ?_).trans
      (by rw [List.map_id])
    rw [hla] at hq
    refine congrArg End.tangle ?_
    show insertPerm n L _ (if n + 2 * L + 4 + q < n + 2 * L then _ else n + 2 * L + 4 + q - 4) = _
    rw [if_neg (by omega), insertPerm, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  rw [List.map_append, insertPairs, List.map_append, pairEdges_append, hla, e1, e2]
  refine List.Perm.append (List.Perm.of_eq ?_) List.perm_append_comm
  show (R.strands.map fun t : Strand => ((f t.1, t.2.1, f t.2.2) : Strand)).map _ = R.strands
  rw [List.map_map]
  refine (List.map_congr_left fun t ht => ?_).trans (List.map_id' _)
  simp only [Function.comp_apply, hk _ (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)),
    hk _ (Or.inr (List.mem_map.2 ⟨t, ht, rfl⟩))]

/-- **An insertion with the closed components cut open**: the splice, with the pairs of the
second diagram moved first. -/
theorem same_openLoops_insert (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hε : (a.strandAt ε).isSome) (h : Insertable b) :
    Same (openLoops (SKTG.insert ε a b))
      ((Diagram.splice ε b.loops.length (if b.isOut (End.tangle 0) then 1 else 0) (openLoops a)
        (openLoops b)).mapEnds
          (End.map (insertPerm a.ends a.loops.length b.loops.length) id id)) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  set i := if b.isOut (End.tangle 0) then 1 else 0 with hi
  have hi1 : i < 2 := by rw [hi]; split <;> omega
  obtain ⟨-, -, -, -, hxc, hyc, -⟩ := insertJoin_facts ha hb hs h hi
  set R := fuse (End.tangle (a.ends + (1 - i)))
    (fuse (End.tangle (a.ends + i)) (insertJoin s i a b)) with hR
  set f := insertShift a.ends a.loops.length
  set lb := b.loops.map fun w => w.map (Mark.map (· + a.chords.length)) with hlb
  have hRl : R.loops = a.loops ++ lb := by
    rw [hR, loops_fuse_of_not_mem hyc, loops_fuse_of_not_mem hxc]
    rfl
  have hlhs : openLoops (SKTG.insert ε a b) =
      Diagram.mk (a.ends + 2 * (a.loops.length + b.loops.length)) R.vertices R.caps
        (R.strands ++ pairEdges a.ends (lb.reverse ++ a.loops.reverse)) [] R.chords := by
    rw [insert_eq_fuse hs h, ← hi, ← hR]
    unfold Diagram.openLoops
    rw [show (R.setEnds a.ends).loops = a.loops ++ lb from hRl, ← List.reverse_append]
    simp [Diagram.setEnds, pairEdges, hlb]
  rw [hlhs]
  set C := (juxt (openEdge ε (openLoops a)) (openLoops b)).mapEnds
    (spliceEnd (a.ends + 2 * a.loops.length) i) with hC
  have hCD := same_juxt_openEdge (b := b) ha h.1 hs i
  simp only [← hC] at hCD
  obtain ⟨hn1, hn2⟩ := nodup_insertJoin_pairs ha hb hs h hi
  have hfold := foldr_fuse_insertPairs ha hb hs h hi (a.vertices ++ b.vertices) b.loops.length
  set P := spliceClosing (a.ends + 2 * a.loops.length) b.loops.length (a.vertices ++ b.vertices) i
  set D' := (((insertJoin s i a b).mapEnds f).setStrands
    (((insertJoin s i a b).mapEnds f).strands ++ insertPairs a b)).setLoops [] with hD'
  have hfin : Same (P.fused.foldr fuse C) ((P.fused.foldr fuse D').setEnds C.ends) := by
    have key : ∀ εs : List End,
        Same (εs.foldr fuse C) ((εs.foldr fuse D').setEnds C.ends) := fun εs => by
      induction εs with
      | nil => exact hCD
      | cons e εs ih =>
        have hp := ih.2.2.2.2.1
        obtain ⟨h1, h2⟩ := nodup_foldr_fuse εs hn1 hn2
        rw [List.foldr_cons, List.foldr_cons, ← fuse_setEnds]
        exact ih.fuse ((hp.map fun t : Strand => t.1).nodup_iff.1 h1)
          ((hp.map fun t : Strand => t.2.2).nodup_iff.1 h2) e
    exact key _
  rw [show P.fused.foldr fuse D' = _ from hfold] at hfin
  have hspl : Diagram.splice ε b.loops.length i (openLoops a) (openLoops b) = P.finish C := rfl
  rw [hspl]
  have hcaps : ∀ (d : Diagram σ) (εs : List End), (εs.foldr fuse d).caps = d.caps :=
    fun d εs => by induction εs with
      | nil => rfl
      | cons e εs ih => rw [List.foldr_cons, caps_fuse, ih]
  obtain ⟨-, k2, k3, k4, k5, k6⟩ := hfin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show a.ends + 2 * a.loops.length + 2 * b.loops.length =
      a.ends + 2 * (a.loops.length + b.loops.length)
    omega
  · show a.vertices ++ b.vertices = R.vertices
    rw [hR, vertices_fuse, vertices_fuse]
    rfl
  · simp only [Diagram.mapEnds, Diagram.setStrands, caps_mk, Closing.caps_finish]
    rw [← hcaps C P.fused, ← k3]
    rfl
  · simp only [Diagram.mapEnds, Diagram.setStrands, chords_mk, Closing.chords_finish]
    rw [← Diagram.chords_foldr_fuse P.fused C, ← k4]
    rfl
  · have hperm := perm_insertPerm ha hb hs h hi (a.vertices ++ b.vertices)
    refine List.Perm.trans ?_ hperm
    show List.Perm (((P.fused.foldr fuse C).strands.map fun t : Strand =>
      ((P.ren t.1, t.2.1, P.ren t.2.2) : Strand)).map _) _
    rw [List.map_map]
    exact (k5.map _).symm
  · simp only [Diagram.mapEnds, Diagram.setStrands, Closing.finish, Diagram.setVertices,
      Diagram.setEnds, loops_mk]
    exact k6.symm

end SKTG

end WFoamB
