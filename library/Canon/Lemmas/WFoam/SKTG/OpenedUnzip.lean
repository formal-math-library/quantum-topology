import Canon.Lemmas.WFoam.SKTG.OpenedFuse
import Canon.Lemmas.WFoam.SKTG.ToFoamUnzip
import Canon.Lemmas.WFoam.SKTG.OpenedSkeleton
import Canon.Lemmas.WFoam.SKTG.OpenedCut

/-!
# The unzip of a graph in the foams with the closed components cut open

The foam of an unzipped graph with the closed components cut open is the foam of the graph with
the components and some edges at the second vertex cut open, unzipped. The edges to cut depend
only on the skeleton of the graph: they are those that the unzip closes up.

## Main definitions

* `WFoamB.SKTG.unzipClosings`: the ends to cut at.

## Main results

* `WFoamB.SKTG.same_openLoops_toFoam_unzipWith`.
* `WFoamB.SKTG.unzipClosings_congr`.
-/

namespace WFoamB

open Diagram
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- An arc away from an end stays when edges are joined there. -/
theorem mem_fuseArcs_of_ne {ε a b : End} {l : List (End × End)} (h : (a, b) ∈ l) (ha : a ≠ ε)
    (hb : b ≠ ε) : (a, b) ∈ fuseArcs ε l := by
  unfold fuseArcs
  cases hx : l.find? (fun p => decide (p.2 = ε)) with
  | none => exact h
  | some x =>
    cases hy : l.find? (fun p => decide (p.1 = ε)) with
    | none => exact h
    | some y =>
      have h1 : (a, b) ≠ x := fun e => hb (by
        have := of_decide_eq_true (List.find?_some (p := fun p : End × End => decide (p.2 = ε)) hx)
        rw [← e] at this
        exact this)
      have h2 : (a, b) ≠ y := fun e => ha (by
        have := of_decide_eq_true (List.find?_some (p := fun p : End × End => decide (p.1 = ε)) hy)
        rw [← e] at this
        exact this)
      dsimp only
      split_ifs
      · exact (List.mem_erase_of_ne h1).2 h
      · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h2).2 ((List.mem_erase_of_ne h1).2 h))

/-- An edge between two ends at which no edges are joined is never closed up. -/
theorem not_mem_foldr_fuseArcs {P : Diagram σ} (hs : P.starts.Nodup) (ht : P.stops.Nodup)
    {a b : End} (h : (a, b) ∈ P.arcs) (hab : a ≠ b) {εs : List End} (ha : a ∉ εs)
    (hb : b ∉ εs) : (a, a) ∉ εs.foldr fuseArcs P.arcs := fun he => by
  have hm : ∀ l : List End, a ∉ l → b ∉ l → (a, b) ∈ l.foldr fuseArcs P.arcs := fun l => by
    induction l with
    | nil => exact fun _ _ => h
    | cons e l ih =>
      intro h1 h2
      rw [List.mem_cons, not_or] at h1 h2
      exact mem_fuseArcs_of_ne (ih h1.2 h2.2) h1.1 h2.1
  have hn : ((εs.foldr fuseArcs P.arcs).map Prod.fst).Nodup := by
    rw [← arcs_foldr_fuse εs hs ht, map_fst_arcs]
    exact (nodup_foldr_fuse εs hs ht).1
  exact hab (Prod.mk.inj (List.inj_on_of_nodup_map hn he (hm εs ha hb) rfl)).2

/-- Cutting the closed components open commutes with renumbering the vertices. -/
theorem openLoops_mapEnds_setVertices (f : ℕ → ℕ) (vs : List Bool) (d : Diagram σ) :
    openLoops ((d.mapEnds (End.map id f id)).setVertices vs) =
      ((openLoops d).mapEnds (End.map id f id)).setVertices vs := by
  simp only [openLoops, Diagram.mapEnds, setVertices, setStrands, strands_mk, loops_mk, ends_mk,
    vertices_mk, caps_mk, chords_mk, List.map_append, List.map_map]
  congr 2

/-- Cutting the closed components open commutes with taking an edge away. -/
theorem openLoops_edgeRest {v : ℕ} {d : Diagram σ}
    (h : (d.strandFrom (End.leg v 0)).isSome) :
    openLoops (edgeRest v d) = edgeRest v (openLoops d) ∧
      (openLoops d).strandFrom (End.leg v 0) = d.strandFrom (End.leg v 0) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  have hs' : (openLoops d).strandFrom (End.leg v 0) = some s := by
    unfold strandFrom at hs ⊢
    simp only [openLoops, strands_mk, List.find?_append, hs, Option.some_or]
  refine ⟨?_, hs'.trans hs.symm⟩
  unfold edgeRest
  rw [hs, hs']
  simp only [openLoops, setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    chords_mk]
  rw [List.erase_append_left _ (List.mem_of_find?_eq_some hs)]

/-- An edge that can be unzipped can be unzipped in the diagram cut open. -/
theorem EdgeUnzippable.openLoops {v v' : ℕ} {d : Diagram σ} (h : EdgeUnzippable v v' d) :
    EdgeUnzippable v v' (openLoops d) := by
  obtain ⟨h0, h1, h2, h3, h4, w, hw, hp⟩ := h
  have hout : ∀ e, d.isOut e = true → (Diagram.openLoops d).isOut e = true := fun e he =>
    isOut_iff.2 (by
      simp only [stops, Diagram.openLoops, strands_mk, List.map_append]
      exact List.mem_append_left _ (isOut_iff.1 he))
  have hfrom : ∀ e, (d.strandFrom e).isSome → ((Diagram.openLoops d).strandFrom e).isSome :=
    fun e he => strandFrom_isSome_iff.2 (by
      simp only [starts, Diagram.openLoops, strands_mk, List.map_append]
      exact List.mem_append_left _ (strandFrom_isSome_iff.1 he))
  exact ⟨h0, hout _ h1, hout _ h2, hfrom _ h3, hfrom _ h4, w,
    ((openLoops_edgeRest (by rw [hw]; rfl)).2.trans hw), hp⟩

/-- Diagrams on one skeleton have their skeleton together. -/
theorem SameEdges.hasSkeleton {τ : Type} {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d')
    (hd : d.HasSkeleton) : d'.HasSkeleton := by
  have e : d'.strandEnds.Perm d.strandEnds := by
    have := h.2.2.2.1.flatMap_right fun p : End × End => [p.1, p.2]
    simpa [strandEnds, List.flatMap_map] using this
  refine e.trans (hd.trans (List.Perm.of_eq ?_))
  simp only [skeletonEnds, h.1, h.2.1, h.2.2.1]

/-- A diagram with a skeleton has one after the closed components are cut open. -/
theorem hasSkeleton_openLoops {d : Diagram σ} (hd : d.HasSkeleton) : (openLoops d).HasSkeleton :=
  ((sameEdges_skeleton (τ := Unit) d).openLoops.symm).hasSkeleton
    (valid_openLoops (SKTG.valid_skeleton_of_hasSkeleton hd)).1

/-- A diagram with a skeleton has one after an edge is cut open. -/
theorem hasSkeleton_openEdge {D : Diagram σ} (hD : D.HasSkeleton) {ε : End}
    (hε : (D.strandAt ε).isSome) : (openEdge ε D).HasSkeleton :=
  ((sameEdges_skeleton (τ := Unit) D).symm.openEdge hD ε).hasSkeleton
    ((SKTG.valid_skeleton_of_hasSkeleton hD).openEdge
      (((sameEdges_skeleton D).isSome_strandAt ε).trans hε)).1.1

/-- Cutting open the edges from the inner or the outer leg of the second vertex keeps the edge
to unzip and commutes with taking it away and adding the copies. -/
theorem same_foldr_openStart_edgePre {D : Diagram σ} (hD : D.HasSkeleton) {v v' : ℕ}
    (hu : EdgeUnzippable v v' D) {C : List End}
    (hC : ∀ δ ∈ C, δ = End.leg v' 1 ∨ δ = End.leg v' 2) (wi wo : List Mark) :
    (C.foldr openEdge D).HasSkeleton ∧ EdgeUnzippable v v' (C.foldr openEdge D) ∧
      (C.foldr openEdge D).ends = D.ends + 2 * C.length ∧
      (C.foldr openEdge D).vertices = D.vertices ∧
      (C.foldr openEdge D).strandFrom (End.leg v 0) = D.strandFrom (End.leg v 0) ∧
      Same (C.foldr openStart (edgePre v v' wi wo (edgeRest v D)))
        (edgePre v v' wi wo (edgeRest v (C.foldr openEdge D))) := by
  induction C with
  | nil => exact ⟨hD, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | cons δ C ih =>
    obtain ⟨hV, hU, hn, hvs, hst, hS⟩ := ih fun a ha => hC a (List.mem_cons_of_mem _ ha)
    simp only [List.foldr_cons]
    set X := C.foldr openEdge D with hX
    obtain ⟨hvv, h1, h2, h3, h4, w, hw, hp⟩ := id hU
    have hδs : δ ∈ X.starts := by
      rcases hC δ List.mem_cons_self with rfl | rfl
      exacts [strandFrom_isSome_iff.1 h3, strandFrom_isSome_iff.1 h4]
    have hne : δ ≠ End.leg v 0 ∧ δ ≠ End.leg v 1 ∧ δ ≠ End.leg v 2 := by
      rcases hC δ List.mem_cons_self with rfl | rfl <;>
        simp [leg_inj, Ne.symm hvv]
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 hδs)
    have hsm : s ∈ X.strands := List.mem_of_find?_eq_some hs
    have hsδ : s.1 = δ :=
      of_decide_eq_true (List.find?_some (p := fun t : Strand => decide (t.1 = δ)) hs)
    have hat : X.strandAt δ = some s := by
      cases ha : X.strandAt δ with
      | none => exact absurd (Or.inl hsδ) (not_end_of_strandAt_eq_none ha hsm)
      | some t =>
        rw [eq_of_common_end (HasSkeleton.nodup_strandEnds hV) (ArrowFlow.strandAt_some ha).1 hsm
          (ArrowFlow.strandAt_some ha).2 (Or.inl hsδ)]
    have heq : openEdge δ X = openStart δ X := by
      unfold openEdge openStart
      rw [hat, hs]
    have hV' := hasSkeleton_openEdge hV (ε := δ) (by rw [hat]; rfl)
    obtain ⟨p1, p2⟩ := starts_openStart_perm hδs
    rw [← heq] at p1 p2
    have hwm : (End.leg v 0, w, End.leg v' 0) ∈ X.strands := List.mem_of_find?_eq_some hw
    have hsw : s ≠ (End.leg v 0, w, End.leg v' 0) := fun e => hne.1 (by rw [← hsδ, e])
    have hstr : (openEdge δ X).strands = (s.1, [], End.tangle X.ends) ::
        (End.tangle (X.ends + 1), s.2.1, s.2.2) :: X.strands.erase s := by
      unfold openEdge
      rw [hat]
      rfl
    have hw' : (openEdge δ X).strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) :=
      strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts hV') (hstr ▸ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hsw.symm).2 hwm)))
    have hu' : EdgeUnzippable v v' (openEdge δ X) := by
      refine ⟨hvv, ?_, ?_, ?_, ?_, w, hw', ?_⟩
      · exact isOut_iff.2 (p2.mem_iff.2 (List.mem_cons_of_mem _ (isOut_iff.1 h1)))
      · exact isOut_iff.2 (p2.mem_iff.2 (List.mem_cons_of_mem _ (isOut_iff.1 h2)))
      · exact strandFrom_isSome_iff.2
          (p1.mem_iff.2 (List.mem_cons_of_mem _ (strandFrom_isSome_iff.1 h3)))
      · exact strandFrom_isSome_iff.2
          (p1.mem_iff.2 (List.mem_cons_of_mem _ (strandFrom_isSome_iff.1 h4)))
      · rw [vertices_openEdge]
        exact hp
    refine ⟨hV', hu', ?_, (vertices_openEdge δ X).trans hvs, hw'.trans (hw.symm.trans hst), ?_⟩
    · rw [heq, ends_openStart, hn, List.length_cons]
      omega
    have hZ := EdgeCut.of_edgeUnzippable hV hU
    have hnd := hZ.pre wi wo
    refine (Same.openStart hS ((hS.2.2.2.2.1.map _).nodup_iff.1 hnd.1) δ).trans ?_
    have hrest : (edgeRest v X).strands = X.strands.erase (End.leg v 0, w, End.leg v' 0) := by
      unfold edgeRest
      rw [hw]
      rfl
    refine (same_openStart_of_perm (w := s.2.1) (b := s.2.2) hnd.1 (R := (End.leg v 1, wi,
      End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
        (X.strands.erase (End.leg v 0, w, End.leg v' 0)).erase s) ?_).trans ?_
    · show (_ :: _ :: (edgeRest v X).strands).Perm _
      rw [hrest, show ((δ, s.2.1, s.2.2) : Strand) = s from Prod.ext hsδ.symm rfl]
      exact (((List.perm_cons_erase ((List.mem_erase_of_ne hsw).2 hsm)).cons _).trans
        (List.Perm.swap ..)).cons _ |>.trans (List.Perm.swap ..)
    · have e : edgeRest v (openEdge δ X) = (openEdge δ X).setStrands
          ((openEdge δ X).strands.erase (End.leg v 0, w, End.leg v' 0)) := by
        unfold edgeRest
        rw [hw']
      have e' : edgeRest v X = X.setStrands (X.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
        unfold edgeRest
        rw [hw]
      rw [e, e', hstr, List.erase_cons_tail, List.erase_cons_tail, List.erase_comm, hsδ]
      · refine ⟨?_, vertices_openEdge δ X, caps_openEdge δ X, chords_openEdge δ X, ?_,
          List.Perm.of_eq ?_⟩
        · simp [edgePre, setStrands, heq, ends_openStart]
        · simp [edgePre, setStrands, List.perm_iff_count, List.count_cons]
          intros
          omega
        · rw [heq]
          unfold openStart
          rw [hs]
          rfl
      · simp only [beq_iff_eq]
        intro e
        cases congrArg Prod.fst e
      · simp [hsδ, hne.1]

end Diagram

namespace SKTG

variable {σ τ : Type} {d : Diagram σ} {g : Diagram τ} {v v' : ℕ} {w : List Mark}

/-- The legs at which the unzip of graphs joins edges, in its order, read on the foam. -/
def unzipOrder (t : Bool) (v v' : ℕ) : List End :=
  if t then [End.leg v' 1, End.leg v 1, End.leg v' 2, End.leg v 2] else edgeLegs v v'

/-- The ends at which the unzip of a graph closes edges up, read on the foam. -/
def unzipClosings (v v' : ℕ) (g : Diagram σ) : List End :=
  closings (unzipOrder (foamType g v) v v') (edgePre v v' [] [] (edgeRest v (toFoam g))).arcs

/-- The order of the unzip is one of the four legs. -/
theorem unzipOrder_perm (t : Bool) (v v' : ℕ) : (unzipOrder t v v').Perm (edgeLegs v v') := by
  cases t
  · exact List.Perm.refl _
  · simp [unzipOrder, edgeLegs_eq, List.perm_iff_count, List.count_cons]
    intros
    omega

/-- The order of the unzip of graphs read on the foam. -/
theorem map_flipEnd_order {T : ℕ → Bool} (hT : T v ≠ T v') :
    [End.leg v' 1, End.leg v 2, End.leg v' 2, End.leg v 1].map (flipEnd T) =
      unzipOrder (T v) v v' := by
  cases h : T v <;> cases h' : T v' <;> simp [h, h'] at hT <;>
    simp [unzipOrder, edgeLegs_eq, flipEnd_leg, h, h', leg_neg_one, leg_neg_two]

/-- A component closes up only at a leg of the second vertex. -/
theorem mem_unzipClosings (hZ : EdgeCut v v' (edgeRest v (toFoam d))) {δ : End}
    (hδ : δ ∈ unzipClosings v v' d) : δ = End.leg v' 1 ∨ δ = End.leg v' 2 := by
  obtain ⟨hs, ht, -, -⟩ := hZ.pre [] []
  have hne : ∀ a b : Leg, End.leg v a ≠ End.leg v' b := fun a b e => hZ.1 (leg_inj.1 e).1
  have key : ∀ a b : Leg, a ≠ b →
      (End.leg v a, End.leg v' a) ∈ (edgePre v v' [] [] (edgeRest v (toFoam d))).arcs →
      ∀ l ⊆ [End.leg v' b, End.leg v b],
        (End.leg v a, End.leg v a) ∉ l.foldr fuseArcs
          (edgePre v v' [] [] (edgeRest v (toFoam d))).arcs := fun a b hab hm l hl =>
    not_mem_foldr_fuseArcs hs ht hm (hne a a)
      (fun h => by rcases List.mem_cons.1 (hl h) with e | e <;> simp [leg_inj, hab, hZ.1] at e)
      fun h => by
        rcases List.mem_cons.1 (hl h) with e | e <;> simp [leg_inj, hab, Ne.symm hZ.1] at e
  have m1 : (End.leg v 1, End.leg v' 1) ∈ (edgePre v v' [] [] (edgeRest v (toFoam d))).arcs :=
    List.mem_cons_self
  have m2 : (End.leg v 2, End.leg v' 2) ∈ (edgePre v v' [] [] (edgeRest v (toFoam d))).arcs :=
    List.mem_cons_of_mem _ List.mem_cons_self
  unfold unzipClosings unzipOrder at hδ
  have k1 := key 1 2 (by decide) m1
  have k2 := key 2 1 (by decide) m2
  split_ifs at hδ
  · simp only [closings, if_neg (k2 [] (List.nil_subset _)),
      if_neg (k1 _ (List.Subset.refl _))] at hδ
    split_ifs at hδ <;> simp at hδ <;> tauto
  · simp only [edgeLegs_eq, closings, if_neg (k1 [] (List.nil_subset _)),
      if_neg (k2 _ (List.Subset.refl _))] at hδ
    split_ifs at hδ <;> simp at hδ <;> tauto

/-- The ends of the copies and of the rest of the foam do not depend on the marks. -/
theorem arcs_edgePre_perm (h : SameEdges g d) (hd : d.HasSkeleton)
    (hs : g.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    (edgePre v v' [] [] (edgeRest v (toFoam d))).arcs.Perm
      (edgePre v v' [] [] (edgeRest v (toFoam g))).arcs := by
  obtain ⟨w', hs'⟩ := h.exists_strandFrom hd hs
  have key : ∀ {υ : Type} {x : Diagram υ} {u : List Mark},
      x.strandFrom (End.leg v 0) = some (End.leg v 0, u, End.leg v' 0) →
      (toFoam x).arcs.Perm ((End.leg v 0, End.leg v' 0) :: (edgeRest v (toFoam x)).arcs) :=
    fun {υ x u} hx => by
      unfold edgeRest
      rw [strandFrom_toFoam_zero hx]
      exact (List.perm_cons_erase (List.mem_of_find?_eq_some (strandFrom_toFoam_zero hx))).map
        fun s : Strand => (s.1, s.2.2)
  exact (((key hs').symm.trans (h.toFoam.2.2.2.1.trans (key hs))).cons_inv.cons _).cons _

/-- **The ends to cut at depend only on the skeleton.** -/
theorem unzipClosings_congr (h : SameEdges g d) (hd : d.HasSkeleton)
    (hs : g.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hZ : EdgeCut v v' (edgeRest v (toFoam d))) :
    unzipClosings v v' d = unzipClosings v v' g := by
  obtain ⟨hn1, hn2, -, -⟩ := hZ.pre [] []
  unfold unzipClosings
  rw [h.foamType_eq]
  exact closings_perm _ hn1 hn2 (arcs_edgePre_perm h hd hs)

/-- **The unzip of a graph in the foams cut open.** -/
theorem same_openLoops_toFoam_unzipWith (hd : d.HasSkeleton) (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (ww we : List Mark) :
    Same (openLoops (toFoam (unzipWith v v' ww we d)))
      (edgeUnzipWith v v' (if foamType d v then we else ww) (if foamType d v then ww else we)
        ((unzipClosings v v' d).foldr openEdge (openLoops (toFoam d)))) := by
  have hF := hasSkeleton_toFoam hd
  have hE := edgeUnzippable_toFoam hd hu hs hw
  have hsF := strandFrom_toFoam_zero hs
  have hsome : ((toFoam d).strandFrom (End.leg v 0)).isSome := by rw [hsF]; rfl
  have hFO := hasSkeleton_openLoops hF
  obtain ⟨hrest, hsO⟩ := openLoops_edgeRest hsome
  obtain ⟨hT1, hT2⟩ := foamType_unzippable hd hu
  have hT : foamType d v ≠ foamType d v' := by rw [hT1, hT2]; exact hu.2.1
  have hZ := EdgeCut.of_edgeUnzippable hF hE
  set wi := if foamType d v then we else ww with hwi
  set wo := if foamType d v then ww else we with hwo
  set C := unzipClosings v v' d with hC
  obtain ⟨hV, hU, -, hvs, hst, hS⟩ := same_foldr_openStart_edgePre hFO hE.openLoops (C := C)
    (fun δ hδ => mem_unzipClosings hZ hδ) wi wo
  set P := (d.setStrands ((End.leg v 1, ww, End.leg v' 2) :: (End.leg v 2, we, End.leg v' 1) ::
    d.strands.erase (End.leg v 0, w, End.leg v' 0))).mapEnds (flipEnd (foamType d)) with hP
  have hperm : P.strands.Perm (edgePre v v' wi wo (edgeRest v (toFoam d))).strands := by
    rw [edgeRest_toFoam hs, hP, hwi, hwo]
    cases h : foamType d v <;> cases h' : foamType d v' <;> simp [h, h'] at hT
    · simp [edgePre, Diagram.mapEnds, setStrands, setVertices, flipEnd_leg, h, h', leg_neg_one,
        leg_neg_two]
    · simp [edgePre, Diagram.mapEnds, setStrands, setVertices, flipEnd_leg, h, h', leg_neg_one,
        leg_neg_two, List.Perm.swap]
  have hloops : P.loops = (edgePre v v' wi wo (edgeRest v (toFoam d))).loops := by
    rw [edgeRest_toFoam hs, hP]
    rfl
  have hO : Same (openLoops P) ((edgePre v v' wi wo (edgeRest v (openLoops (toFoam d)))).setVertices
      P.vertices) := by
    rw [← hrest]
    refine ⟨?_, rfl, ?_, ?_, ?_, List.Perm.refl _⟩
    · simp only [openLoops, edgePre, setVertices, setStrands, ends_mk, hloops]
      rw [edgeRest_toFoam hs, hP]
      rfl
    · rw [edgeRest_toFoam hs, hP]
      rfl
    · rw [edgeRest_toFoam hs, hP]
      rfl
    · have e := hperm.symm.append_right (P.loops.reverse.zipIdx.map fun a : List Mark × ℕ =>
        ((End.tangle (P.ends + 2 * a.2 + 1), a.1, End.tangle (P.ends + 2 * a.2)) : Strand))
      refine List.Perm.trans (List.Perm.of_eq ?_) e
      simp only [openLoops, edgePre, setVertices, setStrands, strands_mk, hloops]
      rw [edgeRest_toFoam hs, hP]
      rfl
  have hZO := EdgeCut.of_edgeUnzippable hFO hE.openLoops
  obtain ⟨hn1, hn2, hn3, -⟩ := hZO.pre wi wo
  have hOs : (openLoops P).starts.Nodup := (hO.2.2.2.2.1.map _).nodup_iff.1 hn1
  have hOt : (openLoops P).stops.Nodup := (hO.2.2.2.2.1.map _).nodup_iff.1 hn2
  have hends : (openLoops (toFoam d)).ends = (openLoops P).ends := by
    simp only [openLoops, ends_mk, hP]
    rfl
  have hfresh : Fresh (openLoops P) := fun k hk => by
    obtain ⟨k1, k2⟩ := HasSkeleton.tangle_not_mem hFO (hends.le.trans hk)
    have hsub : ∀ {x : Strand}, x ∈ (edgeRest v (openLoops (toFoam d))).strands →
        x ∈ (openLoops (toFoam d)).strands := fun {x} hx => by
      unfold edgeRest at hx
      rw [hsO, hsF] at hx
      exact List.mem_of_mem_erase hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := (hO.2.2.2.2.1.map fun x : Strand => x.1).mem_iff.2 h
      simp only [edgePre, setVertices, setStrands, strands_mk, List.map_cons, List.mem_cons] at h'
      rcases h' with e | e | e
      · cases e
      · cases e
      · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 e
        exact k1 (List.mem_map.2 ⟨x, hsub hx, hxe⟩)
    · have h' := (hO.2.2.2.2.1.map fun x : Strand => x.2.2).mem_iff.2 h
      simp only [edgePre, setVertices, setStrands, strands_mk, List.map_cons, List.mem_cons] at h'
      rcases h' with e | e | e
      · cases e
      · cases e
      · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 e
        exact k2 (List.mem_map.2 ⟨x, hsub hx, hxe⟩)
  have hnd : (unzipOrder (foamType d v) v v').Nodup :=
    (unzipOrder_perm _ v v').nodup_iff.2 hn3
  have hnt : ∀ e ∈ unzipOrder (foamType d v) v v', ∀ k, e ≠ End.tangle k := fun e he k => by
    have := (unzipOrder_perm (foamType d v) v v').mem_iff.1 he
    simp [edgeLegs_eq] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact fun e => by cases e
  have hCeq : closings (unzipOrder (foamType d v) v v') P.arcs = C := by
    obtain ⟨m1, m2, -, -⟩ := hZ.pre [] []
    rw [hC]
    refine (closings_perm _ m1 m2 ?_).symm
    have e : (edgePre v v' wi wo (edgeRest v (toFoam d))).arcs =
        (edgePre v v' [] [] (edgeRest v (toFoam d))).arcs := rfl
    rw [← e]
    exact (hperm.map fun s : Strand => (s.1, s.2.2)).symm
  rw [toFoam_unzipWith_eq hd hu hs hw, map_flipEnd_order hT, ← hP, openLoops_mapEnds_setVertices,
    edgeUnzipWith_eq_edgeGlue (by rw [hst, hsO, hsF]; rfl)]
  have hfold := same_openLoops_foldr_fuse hfresh hOs hOt hnd hnt
  rw [hCeq] at hfold
  have hCs : ∀ {A B : Diagram σ}, Same A B → Fresh A → A.starts.Nodup → A.stops.Nodup →
      Same (C.foldr openStart A) (C.foldr openStart B) := fun {A B} h hf hs' ht' => by
    induction C with
    | nil => exact h
    | cons a l ih => exact ih.openStart (hf.foldr_openStart hs' ht' l).2.1 a
  have hvert : ∀ (vs : List Bool) (l : List End) (A : Diagram σ),
      l.foldr openStart (A.setVertices vs) = (l.foldr openStart A).setVertices vs :=
    fun vs l A => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      generalize l.foldr openStart A = B
      unfold openStart
      show (match (B.setVertices vs).strandFrom a with | none => _ | some s => _) = _
      rw [show (B.setVertices vs).strandFrom a = B.strandFrom a from rfl]
      cases B.strandFrom a <;> rfl
  have h1 := hCs hO hfresh hOs hOt
  rw [hvert] at h1
  obtain ⟨-, q1, q2⟩ := hfresh.foldr_openStart hOs hOt C
  have hF2 := hfold.trans ((h1.foldr_fuse q1 q2 _))
  rw [foldr_fuse_setVertices] at hF2
  have hp1 : (edgePre v v' wi wo 
      (edgeRest v (C.foldr openEdge (openLoops (toFoam d))))).starts.Nodup :=
    ((EdgeCut.of_edgeUnzippable hV hU).pre wi wo).1
  have hp2 : (edgePre v v' wi wo 
      (edgeRest v (C.foldr openEdge (openLoops (toFoam d))))).stops.Nodup :=
    ((EdgeCut.of_edgeUnzippable hV hU).pre wi wo).2.1
  have hS' := (hS.foldr_fuse ((hS.2.2.2.2.1.map _).nodup_iff.1 hp1)
    ((hS.2.2.2.2.1.map _).nodup_iff.1 hp2) (unzipOrder (foamType d v) v v')).trans
    (same_foldr_fuse_of_perm hp1 hp2 hnd (unzipOrder_perm _ v v'))
  have hF3 := hF2.trans (hS'.setVertices _)
  have hkey : ∀ (A : Diagram σ) (f : End → End) (a b : List Bool),
      ((A.setVertices a).mapEnds f).setVertices b = (A.mapEnds f).setVertices b :=
    fun _ _ _ _ => rfl
  have hres := (hF3.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
    ((((List.range d.vertices.length).map (foamType d)).eraseIdx (max v v')).eraseIdx (min v v'))
  rw [hkey] at hres
  refine hres.trans ?_
  unfold edgeGlue
  have hvR : (edgeRest v (C.foldr openEdge (openLoops (toFoam d)))).vertices =
      (List.range d.vertices.length).map (foamType d) := by
    unfold edgeRest
    rw [hst, hsO, hsF]
    exact hvs
  rw [hvR]
  exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩

/-- When the unzip makes no closed component, nothing is cut. -/
theorem unzipClosings_eq_nil (hd : d.HasSkeleton) (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (h : (unzipWith v v' [] [] d).loops.length = d.loops.length) :
    unzipClosings v v' d = [] := by
  have hE := edgeUnzippable_toFoam hd hu hs hw
  have hF := hasSkeleton_toFoam hd
  have hS := same_openLoops_toFoam_unzipWith hd hu hs hw [] []
  obtain ⟨-, -, hn, -, hst, -⟩ :=
    same_foldr_openStart_edgePre (hasSkeleton_openLoops hF) hE.openLoops
    (C := unzipClosings v v' d)
    (fun δ hδ => mem_unzipClosings (EdgeCut.of_edgeUnzippable hF hE) hδ) [] []
  have e := hS.1
  rw [(counts_edgeUnzipWith (hst.trans ((openLoops_edgeRest (by
    rw [strandFrom_toFoam_zero hs]; rfl)).2.trans (strandFrom_toFoam_zero hs))) _ _ _).1, hn] at e
  have e1 : (openLoops (toFoam (unzipWith v v' [] [] d))).ends =
      (unzipWith v v' [] [] d).ends + 2 * (unzipWith v v' [] [] d).loops.length := rfl
  have e2 : (openLoops (toFoam d)).ends = d.ends + 2 * d.loops.length := rfl
  have e3 : (unzipWith v v' [] [] d).ends = d.ends := by
    unfold unzipWith
    rw [hs]
    dsimp only
    simp only [setVertices, Diagram.mapEnds, setStrands, ends_mk, ends_fuse]
  rw [e1, e2, e3, h] at e
  exact List.length_eq_zero_iff.1 (by omega)

end SKTG

end WFoamB
