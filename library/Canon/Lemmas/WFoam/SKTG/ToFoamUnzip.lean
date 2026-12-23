import Canon.Lemmas.WFoam.SKTG.ToFoamSwitch
import Canon.Lemmas.WFoam.FuseComm
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue

/-!
# The unzip of knotted graphs read on foams

An edge of a knotted graph that can be unzipped runs between two vertices whose foam types are
their signs, so different, and is an edge that can be unzipped in foams. The map `a` carries the
unzip to the unzip of foams, the left copy of the edge becoming the outer one when the first
vertex has the type `true`.

## Main results

* `WFoamB.SKTG.foamType_unzippable`, `WFoamB.SKTG.edgeUnzippable_toFoam`.
* `WFoamB.SKTG.toFoam_unzipWith_eq`: the unzip of foams on the
  foam of the graph.
-/

namespace WFoamB

open Diagram
open IsFoamOf (toFoam foamType)

namespace SKTG

variable {σ : Type} {d : Diagram σ} {v v' : ℕ} {w : List Mark}

/-- The skeleton of a diagram with a skeleton is valid. -/
theorem valid_skeleton_of_hasSkeleton (hd : d.HasSkeleton) :
    (d.skeleton : Diagram Unit).Valid := by
  refine ⟨?_, List.Perm.of_eq ?_⟩
  · refine (List.Perm.of_eq ?_).trans hd
    simp [strandEnds, Diagram.skeleton, List.flatMap_map]
  · simp [Diagram.skeleton, marks, words, List.filter_flatten, List.map_map, Function.comp_def,
      List.filter_filter]

/-- The foam of a diagram with a skeleton has one. -/
theorem hasSkeleton_toFoam (hd : d.HasSkeleton) : (toFoam d).HasSkeleton := by
  have h := (valid_relabel (foamType d) (valid_skeleton_of_hasSkeleton hd)).1
  refine (List.Perm.of_eq ?_).trans (h.trans (List.Perm.of_eq ?_))
  · rw [toFoam_eq_relabel]
    simp [relabel, strandEnds, Diagram.skeleton, Diagram.mapEnds, setVertices, setStrands,
      List.flatMap_map]
  · rw [toFoam_eq_relabel]
    simp [relabel, skeletonEnds, Diagram.skeleton, Diagram.mapEnds, setVertices, setStrands]

/-- A leg `1` or `2` at which an edge stops is no start. -/
theorem isSome_strandFrom_of_isOut (hd : d.HasSkeleton) {e : End} (h : d.isOut e = true) :
    (d.strandFrom e).isSome = false :=
  Bool.eq_false_iff.2 fun h' =>
    hd.not_mem_stops (strandFrom_isSome_iff.1 h') (isOut_iff.1 h)

/-- The types of the two vertices of an edge that can be unzipped are their signs. -/
theorem foamType_unzippable (hd : d.HasSkeleton) (hu : Unzippable v v' d) :
    foamType d v = d.vertices.getD v true ∧ foamType d v' = d.vertices.getD v' true := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hu
  constructor
  · unfold IsFoamOf.foamType
    rw [isSome_strandFrom_of_isOut hd h1, isSome_strandFrom_of_isOut hd h2]
    simp
  · unfold IsFoamOf.foamType
    rw [h3, h4]
    simp

/-- A leg `0` does not move when legs are exchanged. -/
theorem flipEnd_zero (T : ℕ → Bool) (u : ℕ) : flipEnd T (End.leg u 0) = End.leg u 0 := by
  rw [flipEnd_leg]
  simp

/-- The edge at the leg `0` in the foam of a graph. -/
theorem strandFrom_toFoam_zero
    (h : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    (toFoam d).strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) := by
  have e := strandFrom_mapEnds (flipEnd_injective (foamType d)) (End.leg v 0) d
  rw [flipEnd_zero, h] at e
  refine (show (toFoam d).strandFrom _ = _ from e).trans ?_
  simp [flipEnd_zero]

/-- **An edge that can be unzipped can be unzipped in the foam**, when it carries no wen. -/
theorem edgeUnzippable_toFoam (hd : d.HasSkeleton) (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) : EdgeUnzippable v v' (toFoam d) := by
  obtain ⟨hT, hT'⟩ := foamType_unzippable hd hu
  obtain ⟨hne, hsign, h1, h2, h3, h4⟩ := hu
  have hm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_self ..⟩))
  have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
  have hout : ∀ u l, (toFoam d).isOut (flipEnd (foamType d) (End.leg u l)) =
      d.isOut (End.leg u l) := fun u l =>
    (congrArg Option.isSome (strandInto_mapEnds (flipEnd_injective _) (End.leg u l) d)).trans
      (Option.isSome_map ..)
  have hfrom : ∀ u l, ((toFoam d).strandFrom (flipEnd (foamType d) (End.leg u l))).isSome =
      (d.strandFrom (End.leg u l)).isSome := fun u l => isSome_strandFrom_relabel _ d _
  have o1 := hout v 1
  have o2 := hout v 2
  have f1 := hfrom v' 1
  have f2 := hfrom v' 2
  rw [flipEnd_leg] at o1 o2 f1 f2
  refine ⟨hne, ?_, ?_, ?_, ?_, w, strandFrom_toFoam_zero hs, iff_of_false ?_ ?_⟩
  · cases h : foamType d v <;> simp [h] at o1 o2
    · exact o1.trans h1
    · exact (show (toFoam d).isOut (End.leg v 1) = _ from o2).trans h2
  · cases h : foamType d v <;> simp [h] at o1 o2
    · exact o2.trans h2
    · exact (show (toFoam d).isOut (End.leg v 2) = _ from o1).trans h1
  · cases h : foamType d v' <;> simp [h] at f1 f2
    · exact f1.trans h3
    · exact (show ((toFoam d).strandFrom (End.leg v' 1)).isSome = _ from f2).trans h4
  · cases h : foamType d v' <;> simp [h] at f1 f2
    · exact f2.trans h4
    · exact (show ((toFoam d).strandFrom (End.leg v' 2)).isSome = _ from f1).trans h3
  · show ((List.range d.vertices.length).map (foamType d)).getD v true ≠
      ((List.range d.vertices.length).map (foamType d)).getD v' true
    simpa [List.getD_eq_getElem?_getD, hv, hv', hT, hT'] using hsign
  · simp [wenCount, List.count_eq_zero.2 hw]

/-- The opposite of the leg `1`. -/
theorem leg_neg_one : (-1 : Leg) = 2 :=
  rfl

/-- The opposite of the leg `2`. -/
theorem leg_neg_two : (-2 : Leg) = 1 :=
  rfl

/-- Joining edges commutes with exchanging legs. -/
theorem foldr_fuse_flipEnd (T : ℕ → Bool) (εs : List End) (d : Diagram σ) :
    (εs.foldr fuse d).mapEnds (flipEnd T) =
      (εs.map (flipEnd T)).foldr fuse (d.mapEnds (flipEnd T)) := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih, fuse_mapEnds (flipEnd_injective T)]

/-- The left copy of an unzipped edge is the outer one in the foam when the first vertex has
the type `true`. -/
theorem same_fused_flip {T : ℕ → Bool} (hT : T v ≠ T v') {Z : Diagram σ}
    (hZ : EdgeCut v v' (Z.mapEnds (flipEnd T))) (ww we : List Mark) :
    Same
      (([End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1].foldr fuse (Z.setStrands
        ((End.leg v 1, ww, End.leg v' 2) :: (End.leg v 2, we, End.leg v' 1) :: Z.strands))).mapEnds
          (flipEnd T))
      ((edgeLegs v v').foldr fuse (edgePre v v' (if T v then we else ww)
        (if T v then ww else we) (Z.mapEnds (flipEnd T)))) := by
  obtain ⟨hs, ht, hn, -⟩ := hZ.pre (if T v then we else ww) (if T v then ww else we)
  have hperm : ([End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1].map (flipEnd T)).Perm
      (edgeLegs v v') := by
    rw [edgeLegs_eq]
    cases h : T v <;> cases h' : T v' <;> simp [h, h'] at hT <;>
      simp [flipEnd_leg, h, h', List.perm_iff_count, List.count_cons, leg_neg_one, leg_neg_two]
    all_goals intros; omega
  have hS : Same ((Z.setStrands ((End.leg v 1, ww, End.leg v' 2) ::
      (End.leg v 2, we, End.leg v' 1) :: Z.strands)).mapEnds (flipEnd T))
      (edgePre v v' (if T v then we else ww) (if T v then ww else we)
        (Z.mapEnds (flipEnd T))) := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, List.Perm.refl _⟩
    cases h : T v <;> cases h' : T v' <;> simp [h, h'] at hT
    · simp [edgePre, Diagram.mapEnds, setStrands, flipEnd_leg, h, h', leg_neg_one, leg_neg_two]
    · simp [edgePre, Diagram.mapEnds, setStrands, flipEnd_leg, h, h', leg_neg_one, leg_neg_two,
        List.Perm.swap]
  rw [foldr_fuse_flipEnd]
  have hnd := And.intro ((hS.2.2.2.2.1.map _).nodup_iff.1 hs) ((hS.2.2.2.2.1.map _).nodup_iff.1 ht)
  exact (same_foldr_fuse_of_perm hnd.1 hnd.2 (hperm.nodup_iff.2 hn) hperm).trans
    (hS.foldr_fuse hnd.1 hnd.2 _)

/-- The rest of a foam of a graph without the edge that is unzipped. -/
theorem edgeRest_toFoam (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    edgeRest v (toFoam d) = ((d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0))).mapEnds
      (flipEnd (foamType d))).setVertices ((List.range d.vertices.length).map (foamType d)) := by
  unfold edgeRest
  rw [strandFrom_toFoam_zero hs]
  have e : ((d.strands.map fun t : Strand =>
      (flipEnd (foamType d) t.1, t.2.1, flipEnd (foamType d) t.2.2)).erase
        (End.leg v 0, w, End.leg v' 0)) =
      (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map fun t : Strand =>
        (flipEnd (foamType d) t.1, t.2.1, flipEnd (foamType d) t.2.2) := by
    rw [map_erase_of_forall fun t _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (flipEnd_injective _ h.1) (Prod.ext h.2.1 (flipEnd_injective _ h.2.2))]
    simp [flipEnd_zero]
  show (toFoam d).setStrands ((d.strands.map fun t : Strand =>
    (flipEnd (foamType d) t.1, t.2.1, flipEnd (foamType d) t.2.2)).erase
      (End.leg v 0, w, End.leg v' 0)) = _
  rw [e]
  rfl

/-- The foam of a graph in which two vertices are removed and the others renumbered: the
remaining vertices keep their types. -/
theorem toFoam_shiftDown {X : Diagram σ} (hv : v < d.vertices.length)
    (hv' : v' < d.vertices.length) (hne : v ≠ v')
    (hX : ∀ u l, End.leg u l ∈ X.starts ∨ End.leg u l ∈ X.stops → u ≠ v ∧ u ≠ v')
    (hst : ∀ u, u ≠ v → u ≠ v' → ∀ l, End.leg u l ∈ X.starts ↔ End.leg u l ∈ d.starts) :
    toFoam ((X.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
        ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))) =
      ((X.mapEnds (flipEnd (foamType d))).mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
        ((((List.range d.vertices.length).map (foamType d)).eraseIdx (max v v')).eraseIdx
          (min v v')) := by
  generalize hR : (X.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
    ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')) = R
  have hRs : R.starts = X.starts.map (End.map id (shiftDown [v, v']) id) := by
    rw [← hR, ← starts_mapEnds]
    rfl
  have hRv : R.vertices = (d.vertices.eraseIdx (max v v')).eraseIdx (min v v') := by
    rw [← hR]
    rfl
  have hf0 : ∀ u, u ≠ v → u ≠ v' → ∀ l, (R.strandFrom (End.leg (shiftDown [v, v'] u) l)).isSome =
      (d.strandFrom (End.leg u l)).isSome := fun u h h' l => by
    rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, hRs, List.mem_map,
      ← hst u h h' l]
    refine ⟨?_, fun he => ⟨_, he, rfl⟩⟩
    rintro ⟨e, he, e'⟩
    have h0 : ∀ l', End.leg u l ≠ End.leg v l' ∧ End.leg u l ≠ End.leg v' l' := fun l' =>
      ⟨fun e => h (leg_inj.1 e).1, fun e => h' (leg_inj.1 e).1⟩
    have hn' : ∀ l', e ≠ End.leg v l' ∧ e ≠ End.leg v' l' := fun l' =>
      ⟨fun e'' => (hX v l' (Or.inl (e'' ▸ he))).1 rfl,
        fun e'' => (hX v' l' (Or.inl (e'' ▸ he))).2 rfl⟩
    exact map_shiftDown_pair_inj hne hn' h0 (e'.trans rfl) ▸ he
  have hT' : ∀ u, u ≠ v → u ≠ v' → foamType R (shiftDown [v, v'] u) = foamType d u :=
    fun u h h' => by
      unfold IsFoamOf.foamType
      rw [hf0 u h h', hf0 u h h', hRv, ArrowFlow.getD_eraseIdx_pair _ hne h h']
  have hvs : (List.range R.vertices.length).map (foamType R) =
      (((List.range d.vertices.length).map (foamType d)).eraseIdx (max v v')).eraseIdx
        (min v v') := by
    have hl : R.vertices.length = d.vertices.length - 2 := by
      simp only [hRv, List.length_eraseIdx]
      split_ifs <;> omega
    have hl' : ((((List.range d.vertices.length).map (foamType d)).eraseIdx (max v v')).eraseIdx
        (min v v')).length = d.vertices.length - 2 := by
      simp only [List.length_eraseIdx, List.length_map, List.length_range]
      split_ifs <;> omega
    refine List.ext_getElem (by simp [hl, hl']) fun i h₁ h₂ => ?_
    have hi : i ∈ List.range (d.vertices.length - 2) := List.mem_range.2 (hl' ▸ h₂)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((map_shiftDown_pair_perm hv hv' hne).symm.subset hi)
    have hu1 := (List.nodup_range.erase v).mem_erase_iff.1 hu
    have hu2 := List.nodup_range.mem_erase_iff.1 hu1.2
    rw [List.getElem_map, List.getElem_range, hT' u hu2.1 hu1.1,
      ← (List.getD_eq_getElem _ true h₂), ArrowFlow.getD_eraseIdx_pair _ hne hu2.1 hu1.1]
    simp [List.getD_eq_getElem?_getD, List.mem_range.1 hu2.2]
  show (R.mapEnds (flipEnd (foamType R))).setVertices _ = _
  rw [hvs, ← hR]
  show ((X.mapEnds _).mapEnds _).setVertices _ = _
  rw [hR, mapEnds_mapEnds, mapEnds_mapEnds]
  refine congrArg (fun Y : Diagram σ => Y.setVertices _) ?_
  have he : ∀ e, e ∈ X.starts ∨ e ∈ X.stops →
      flipEnd (foamType R) (End.map id (shiftDown [v, v']) id e) =
        End.map id (shiftDown [v, v']) id (flipEnd (foamType d) e) := fun e he => by
    rcases e with i | ⟨u, l⟩ | c
    · rfl
    · obtain ⟨h, h'⟩ := hX u l he
      show End.leg (shiftDown [v, v'] u) _ = End.leg (shiftDown [v, v'] u) _
      rw [hT' u h h']
    · rfl
  simp only [Diagram.mapEnds, setStrands]
  congr 1
  exact List.map_congr_left fun t ht => by
    simp only [Function.comp_apply]
    rw [he _ (Or.inl (List.mem_map_of_mem ht)), he _ (Or.inr (List.mem_map_of_mem ht))]

/-- The foam of an unzipped graph: the edges of the foam of the graph with the two copies added,
joined in the order of the unzip of graphs. -/
theorem toFoam_unzipWith_eq (hd : d.HasSkeleton) (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (ww we : List Mark) :
    toFoam (unzipWith v v' ww we d) =
      ((([End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1].map (flipEnd (foamType d))).foldr
        fuse ((d.setStrands ((End.leg v 1, ww, End.leg v' 2) :: (End.leg v 2, we, End.leg v' 1) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).mapEnds (flipEnd (foamType d)))).mapEnds
            (End.map id (shiftDown [v, v']) id)).setVertices
        ((((List.range d.vertices.length).map (foamType d)).eraseIdx (max v v')).eraseIdx
          (min v v')) := by
  have hE := edgeUnzippable_toFoam hd hu hs hw
  have hd' : (toFoam d).HasSkeleton := hasSkeleton_toFoam hd
  obtain ⟨hT1, hT2⟩ := foamType_unzippable hd hu
  obtain ⟨hne, hsign, -⟩ := hu
  have hm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_self ..⟩))
  have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
  have hTne : foamType d v ≠ foamType d v' := by
    rw [hT1, hT2]
    exact hsign
  have hrest := edgeRest_toFoam hs
  have hZ₀ : EdgeCut v v' (edgeRest v (toFoam d)) := EdgeCut.of_edgeUnzippable hd' hE
  generalize hZd : d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) = Z at hrest
  have hZ : EdgeCut v v' (Z.mapEnds (flipEnd (foamType d))) :=
    hZ₀.congr (by rw [hrest]; rfl) (by rw [hrest]; rfl)
  have hX := same_fused_flip hTne hZ ww we
  generalize hXd : [End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1].foldr fuse
    (Z.setStrands ((End.leg v 1, ww, End.leg v' 2) :: (End.leg v 2, we, End.leg v' 1) ::
      Z.strands)) = X at hX
  have hXs : ∀ e, (e ∈ X.starts ↔ e ∈ Z.starts ∧ flipEnd (foamType d) e ∉ edgeLegs v v') ∧
      (e ∈ X.stops ↔ e ∈ Z.stops ∧ flipEnd (foamType d) e ∉ edgeLegs v v') := fun e => by
    obtain ⟨m1, m2⟩ := hZ.mem_fused (if foamType d v then we else ww)
      (if foamType d v then ww else we) (flipEnd (foamType d) e)
    have i : ∀ {l : List End}, flipEnd (foamType d) e ∈ l.map (flipEnd (foamType d)) ↔ e ∈ l :=
      List.mem_map_of_injective (flipEnd_injective _)
    refine ⟨Iff.trans ?_ (m1.trans (and_congr_left' ?_)),
      Iff.trans ?_ (m2.trans (and_congr_left' ?_))⟩
    · rw [← i (l := X.starts), ← starts_mapEnds]
      exact (hX.2.2.2.2.1.map _).symm.mem_iff
    · rw [starts_mapEnds]
      exact i
    · rw [← i (l := X.stops), ← stops_mapEnds]
      exact (hX.2.2.2.2.1.map _).symm.mem_iff
    · rw [stops_mapEnds]
      exact i
  have hlv : ∀ u l, End.leg u l ∈ X.starts ∨ End.leg u l ∈ X.stops → u ≠ v ∧ u ≠ v' := by
    intro u l he
    have h := hZ.ne_leg
      (he.imp (fun h => by rw [starts_mapEnds]; exact List.mem_map_of_mem ((hXs _).1.1 h).1)
        fun h => by rw [stops_mapEnds]; exact List.mem_map_of_mem ((hXs _).2.1 h).1)
      (he.elim (fun h => ((hXs _).1.1 h).2) fun h => ((hXs _).2.1 h).2)
    exact ⟨fun e => (h _).1 ((flipEnd_leg _ u l).trans (congrArg (End.leg · _) e)),
      fun e => (h _).2 ((flipEnd_leg _ u l).trans (congrArg (End.leg · _) e))⟩
  have hst : ∀ u, u ≠ v → u ≠ v' → ∀ l, End.leg u l ∈ X.starts ↔ End.leg u l ∈ d.starts := by
    intro u h h' l
    have hnl : flipEnd (foamType d) (End.leg u l) ∉ edgeLegs v v' := not_mem_edgeLegs fun l' => by
      rw [flipEnd_leg]
      exact ⟨fun e => h (leg_inj.1 e).1, fun e => h' (leg_inj.1 e).1⟩
    rw [(hXs _).1, and_iff_left hnl, ← hZd]
    exact ((mem_erase_ends hd hm _).1.trans
      (and_iff_left fun e => h (leg_inj.1 e).1) :)
  have hR : unzipWith v v' ww we d = (X.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
      ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')) := by
    rw [← hXd, ← hZd]
    simp only [unzipWith, hs]
    rfl
  rw [hR, toFoam_shiftDown hv hv' hne hlv hst, ← foldr_fuse_flipEnd, ← hXd, ← hZd]
  rfl

end SKTG

end WFoamB
