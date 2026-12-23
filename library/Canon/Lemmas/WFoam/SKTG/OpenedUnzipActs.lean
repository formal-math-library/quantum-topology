import Canon.Lemmas.WFoam.SKTG.OpenedUnary
import Canon.Lemmas.WFoam.SKTG.OpenedUnzip
import Canon.Lemmas.WFoam.SKTG.OpenedUnzipArrow
import Canon.Lemmas.WFoam.SKTG.Skeleton
import Canon.Lemmas.WFoam.ChordRel.Unzip
import Canon.Lemmas.WFoam.Eval.UnzipClear

/-!
# The unzips on the diagrams with the closed components cut open

On the diagrams on one graph the unzip of an edge acts by one linear map of the arrow diagrams
with the closed components cut open: the edges that it closes up are cut open first, then the
edge is unzipped as in foams. It turns `α` of a chord diagram into that of the unzipped one and
the values of the boxes of one vertex series into those of the unzipped Gauss diagram.

## Main results

* `WFoamB.SKTG.exists_actsAs_unzip`: the maps for all unzips.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace ArrowOp

/-- The ways to split a word are symmetric in the two copies. -/
theorem splitWord_swap_perm : ∀ w : List Mark,
    ((splitWord w).map Prod.swap).Perm (splitWord w)
  | [] => by simp [splitWord]
  | x :: t => by
    unfold splitWord
    split_ifs
    · refine List.Perm.trans (List.Perm.of_eq ?_) ((splitWord_swap_perm t).map _)
      simp [Function.comp_def]
    · refine List.Perm.trans ?_ ((splitWord_swap_perm t).flatMap_right _)
      rw [List.map_flatMap, List.flatMap_map]
      refine List.Perm.flatMap_left _ fun p _ => ?_
      simp only [List.map_cons, List.map_nil, Prod.swap]
      exact List.Perm.swap _ _ _

end ArrowOp

namespace Diagram

variable {σ τ : Type}

/-- Cutting open commutes with rewording. -/
theorem openEdge_reword {φ : List Mark → List Mark} (h : φ [] = []) (cs : List τ) (ε : End)
    (d : Diagram σ) : openEdge ε (d.reword φ cs) = (openEdge ε d).reword φ cs := by
  unfold openEdge
  rw [strandAt_reword]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Diagram.reword, strands_mk, loops_mk, ends_mk, vertices_mk,
      caps_mk, chords_mk, List.map_cons, h]
    rw [map_erase_of_find? (fun t : Strand => (t.1, φ t.2.1, t.2.2))
      (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) d.strands s hs]

/-- Cutting several edges open commutes with rewording. -/
theorem foldr_openEdge_reword {φ : List Mark → List Mark} (h : φ [] = []) (cs : List τ)
    (C : List End) (d : Diagram σ) :
    C.foldr openEdge (d.reword φ cs) = (C.foldr openEdge d).reword φ cs := by
  induction C with
  | nil => rfl
  | cons a C ih => rw [List.foldr_cons, List.foldr_cons, ih, openEdge_reword h]

/-- Cutting edges open keeps the chords. -/
theorem chords_foldr_openEdge (C : List End) (d : Diagram σ) :
    (C.foldr openEdge d).chords = d.chords := by
  induction C with
  | nil => rfl
  | cons a C ih => rw [List.foldr_cons, chords_openEdge, ih]

/-- Cutting the closed components open commutes with dropping the unused chords. -/
theorem openLoops_compact (d : Diagram σ) : openLoops (compact d) = compact (openLoops d) := by
  have hu : ((List.range d.chords.length).filter fun c =>
      decide (Mark.over c ∉ (openLoops d).marks ∧ Mark.under c ∉ (openLoops d).marks)) =
      (List.range d.chords.length).filter fun c =>
        decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks) :=
    List.filter_congr fun c _ => by simp only [(marks_openLoops_perm d).mem_iff]
  unfold compact
  rw [show (openLoops d).chords = d.chords from rfl, hu]
  dsimp only
  rw [← openLoops_mapMarks]
  rfl

end Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf ChordRel ChordSpace

variable {σ τ : Type}

/-- The foam of a reworded diagram is the reworded foam. -/
theorem toFoam_reword (φ : List Mark → List Mark) (cs : List τ) (d : Diagram σ) :
    toFoam (d.reword φ cs) = (toFoam d).reword φ cs := by
  have hT : foamType (d.reword φ cs) = foamType d := by
    funext v
    unfold IsFoamOf.foamType
    rw [vertices_reword, strandFrom_reword, strandFrom_reword, Option.isSome_map,
      Option.isSome_map]
  rw [toFoam_eq_relabel, toFoam_eq_relabel, hT]
  unfold relabel
  rw [mapEnds_reword]
  rfl

/-- The foam of a diagram without its unused chords. -/
theorem toFoam_compact (d : Diagram σ) : toFoam (compact d) = compact (toFoam d) := by
  have hm : (toFoam d).marks = d.marks := by
    rw [toFoam_eq_relabel]
    exact congrArg List.flatten (words_mapEnds _ d)
  unfold compact
  rw [hm, show (toFoam d).chords = d.chords from rfl]
  dsimp only
  rw [mapMarks_eq_reword, mapMarks_eq_reword]
  exact toFoam_reword _ _ d

/-- An edge of a graph that can be unzipped can be unzipped on each diagram on the graph. -/
theorem unzippable_of_sameEdges {g : Diagram σ} {d : Diagram τ} (h : SameEdges g d) {v v' : ℕ}
    (hu : Unzippable v v' g) : Unzippable v v' d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  exact ⟨h1, by rw [h.2.1]; exact h2, (h.isOut_eq _).trans h3, (h.isOut_eq _).trans h4,
    (h.isSome_strandFrom _).trans h5, (h.isSome_strandFrom _).trans h6⟩

/-- The foam type at the start of an edge that can be unzipped, read on the foam. -/
theorem getD_toFoam {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ} {w : List Mark}
    (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) :
    (toFoam d).vertices.getD v true = d.vertices.getD v true := by
  have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds (hd.subset
    (mem_strandEnds_of_mem_starts (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)))
  show ((List.range d.vertices.length).map (foamType d)).getD v true = _
  rw [← (foamType_unzippable hd hu).1]
  simp [List.getD_eq_getElem?_getD, hv]

/-- A Gauss diagram unzipped with any words has its skeleton. -/
theorem hasSkeleton_unzipWith_gauss {d : Diagram Bool} (hd : d.HasSkeleton) (hc : d.caps = 0)
    {v v' : ℕ} {w : List Mark} (hu : Unzippable v v' d)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) (a b : List Mark) :
    (unzipWith v v' a b d).HasSkeleton := by
  have hd' := (valid_skeleton_of_hasSkeleton hd).1
  have hs' : (d.skeleton : Diagram Unit).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.filter fun x => decide (x = Mark.wen), End.leg v' 0) := by
    rw [skeleton_eq_reword, strandFrom_reword, hs]
    rfl
  have hU : UnzipAt v v' (d.skeleton : Diagram Unit) :=
    ⟨(unzippable_skeleton v v' d).2 hu,
      List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs', rfl⟩⟩
  have hww : Mark.wen ∉ edgeWord v (d.skeleton : Diagram Unit) := fun h => by
    unfold edgeWord at h
    rw [hs'] at h
    exact hw (List.mem_of_mem_filter h)
  refine (sameEdges_skeleton (τ := Unit) (unzipWith v v' a b d)).symm.hasSkeleton ?_
  rw [skeleton_unzipWith]
  exact ChordRel.hasSkeleton_unzipWith hU hd' hc hww _ _

variable {K : Type*} [Field K] [CharZero K]

/-- **The unzip of one edge acts** on the diagrams on a graph. -/
theorem exists_actsAs_unzipFrom {V : Series K 2} (hV : IsVertexSeries V) (C : Series K 1)
    {g : Diagram Unit} (hg : IsChordDiagram g) {v v' : ℕ} {w₀ : List Mark}
    (hs₀ : g.strandFrom (End.leg v 0) = some (End.leg v 0, w₀, End.leg v' 0))
    (hu₀ : Unzippable v v' g) :
    ∃ U : Opened K →ₗ[K] Opened K,
      (∀ d, IsChordDiagram d → SameEdges g d → U (openedAlphaMap K (ChordSpace.of K d)) =
        openedAlphaMap K (ChordSpace.mk K (chordSum K (chordUnzipFrom v d)))) ∧
      (∀ d : Diagram Bool, d.Valid → d.WenFree → SameEdges g d → ∀ m,
        U (openedValue K (BoxValues.standard (fun _ => V) C) d m) =
          openedValue K (BoxValues.standard (fun _ => V) C) (properOp (SKTG.unzipFrom v) d) m) ∧
      ((SKTG.unzipWith v v' [] [] g).loops.length = g.loops.length →
        ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openLoops (toFoam g)) D →
          U (toOpened K (ArrowSpace.of K true D)) = toOpened K
            (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
              (ArrowSpace.of K true D))) := by
  classical
  have hgw : g.WenFree := hg.2.2.1
  have hw₀ : Mark.wen ∉ w₀ := fun h =>
    hgw (mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs₀) h)
  set F := openLoops (toFoam g) with hFdef
  have hFv : F.Valid := valid_openLoops_toFoam hg.1
  have hFw : F.WenFree := wenFree_openLoops (wenFree_toFoam hgw)
  have hFn : 0 < F.ends := by
    show 0 < g.ends + 2 * _
    rcases hg.2.2.2 with h | h <;> omega
  have hZ₀ := EdgeCut.of_edgeUnzippable (hasSkeleton_toFoam hg.1.1)
    (edgeUnzippable_toFoam hg.1.1 hu₀ hs₀ hw₀)
  set Cl := unzipClosings v v' g with hCl
  obtain ⟨-, hEc, -, -, hstc, -⟩ := same_foldr_openStart_edgePre hFv.1
    (edgeUnzippable_toFoam hg.1.1 hu₀ hs₀ hw₀).openLoops (C := Cl)
    (fun δ hδ => mem_unzipClosings hZ₀ hδ) [] []
  have hClF : ∀ δ ∈ Cl, (F.strandAt δ).isSome := fun δ hδ => by
    obtain ⟨-, -, -, h3, h4, -⟩ := (edgeUnzippable_toFoam hg.1.1 hu₀ hs₀ hw₀).openLoops
    have : (F.strandFrom δ).isSome := by
      rcases mem_unzipClosings hZ₀ hδ with rfl | rfl <;> assumption
    obtain ⟨t, ht, e⟩ := List.find?_isSome.1 this
    exact List.find?_isSome.2 ⟨t, ht, decide_eq_true (Or.inl (of_decide_eq_true e))⟩
  obtain ⟨-, hFcw, -⟩ := SameEdges.foldr_openEdge Cl hClF hFv hFw (SameEdges.refl F)
  obtain ⟨U₁, hU₁, hU₁v⟩ := exists_openedCuts (K := K) hFn Cl hClF
  obtain ⟨U₂, hU₂⟩ := exists_openedEdgeUnzip (K := K) hFcw hEc
  -- a diagram on the graph, cut open
  have hcut : ∀ {σ : Type} (d : Diagram σ), d.Valid → d.WenFree → SameEdges g d →
      ∃ w, d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) ∧ Mark.wen ∉ w ∧
        Unzippable v v' d ∧ SameEdges F (openLoops (toFoam d)) ∧
        (Cl.foldr openEdge (openLoops (toFoam d))).Valid ∧
        (Cl.foldr openEdge (openLoops (toFoam d))).WenFree ∧
        SameEdges (Cl.foldr openEdge F) (Cl.foldr openEdge (openLoops (toFoam d))) ∧
        EdgeUnzippable v v' (Cl.foldr openEdge (openLoops (toFoam d))) ∧
        (Cl.foldr openEdge (openLoops (toFoam d))).strandFrom (End.leg v 0) =
          some (End.leg v 0, w, End.leg v' 0) ∧
        unzipClosings v v' d = Cl := fun {σ} d hd hw h => by
    obtain ⟨w, hs⟩ := h.exists_strandFrom hd.1 hs₀
    have hww : Mark.wen ∉ w := fun hm =>
      hw (mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hm)
    have hu := unzippable_of_sameEdges h hu₀
    have hE := edgeUnzippable_toFoam hd.1 hu hs hww
    have hZ := EdgeCut.of_edgeUnzippable (hasSkeleton_toFoam hd.1) hE
    have hF : SameEdges F (openLoops (toFoam d)) := h.toFoam.openLoops
    obtain ⟨hV, hW, hS⟩ := SameEdges.foldr_openEdge Cl hClF (valid_openLoops_toFoam hd)
      (wenFree_openLoops (wenFree_toFoam hw)) hF
    obtain ⟨-, hE', -, -, hst, -⟩ := same_foldr_openStart_edgePre
      (valid_openLoops_toFoam hd).1 hE.openLoops (C := Cl)
      (fun δ hδ => mem_unzipClosings hZ₀ hδ) [] []
    exact ⟨w, hs, hww, hu, hF, hV, hW, hS, hE', hst.trans ((openLoops_edgeRest (by
      rw [strandFrom_toFoam_zero hs]; rfl)).2.trans (strandFrom_toFoam_zero hs)),
      unzipClosings_congr h hd.1 hs₀ hZ⟩
  refine ⟨U₂ ∘ₗ U₁, fun d hd he => ?_, fun d hd hw he m => ?_, fun hlen D hD hDw hDe => ?_⟩
  · obtain ⟨w, hs, hww, hu, hF, hDcV, hDcw, hDcS, hE, hst, hC⟩ := hcut d hd.1 hd.2.2.1 he
    set Dc := Cl.foldr openEdge (openLoops (toFoam d)) with hDc
    set N := d.chords.length with hN
    have hch : Dc.chords = d.chords := chords_foldr_openEdge Cl _
    -- the arrow diagrams of one split
    let G : List Mark × List Mark → Opened K := fun p =>
      ∑ T ∈ (Finset.range N).powerset,
        toOpened K (ArrowSpace.of K true ((edgeUnzipWith v v' p.1 p.2 Dc).mapMarks (flipMark T)))
    have hswap : ∀ (L : List (List Mark × List Mark)) (S : Finset (Finset ℕ))
        (H : Finset ℕ → List Mark × List Mark → Opened K),
        (L.map fun p => ∑ T ∈ S, H T p).sum = ∑ T ∈ S, (L.map (H T)).sum := fun L S H => by
      induction L with
      | nil => simp
      | cons a L ih => simp [Finset.sum_add_distrib, ih]
    have hL : (U₂ ∘ₗ U₁) (openedAlphaMap K (ChordSpace.of K d)) =
        ((ArrowOp.splitWord w).map G).sum := by
      rw [openedAlphaMap_of hd, Orientation.mk_orientSum, map_sum, map_sum, hswap,
        show (openLoops (toFoam d)).chords.length = N from rfl]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hDv := valid_openLoops_toFoam hd.1
      have hfz : ∀ {z : Mark}, z ≠ Mark.wen → flipMark T z ≠ Mark.wen :=
        fun hz => Orientation.flipMark_ne_wen T hz
      have hTw : ((openLoops (toFoam d)).mapMarks (flipMark T)).WenFree := fun hm => by
        rw [marks_mapMarks] at hm
        obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
        exact hfz (fun e' : z = Mark.wen =>
          wenFree_openLoops (wenFree_toFoam hd.2.2.1) (e' ▸ hz)) e
      rw [LinearMap.comp_apply, hU₁ _ (Orientation.valid_flip hDv T) hTw
        (hF.trans (sameEdges_mapMarks _ _))]
      have hmap : Cl.foldr openEdge ((openLoops (toFoam d)).mapMarks (flipMark T)) =
          Dc.mapMarks (flipMark T) := by
        rw [mapMarks_eq_reword, foldr_openEdge_reword rfl, mapMarks_eq_reword, hch]
        rfl
      have hv₂ : (Dc.mapMarks (flipMark T)).Valid := Orientation.valid_flip hDcV T
      have hw₂ : (Dc.mapMarks (flipMark T)).WenFree := fun hm => by
        rw [marks_mapMarks] at hm
        obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
        exact hfz (fun e' : z = Mark.wen => hDcw (e' ▸ hz)) e
      have hs₂ : (Dc.mapMarks (flipMark T)).strandFrom (End.leg v 0) =
          some (End.leg v 0, w.map (flipMark T), End.leg v' 0) := by
        rw [mapMarks_eq_reword, strandFrom_reword, hst]
        rfl
      rw [hmap, hU₂ _ hv₂ hw₂ (hDcS.trans (sameEdges_mapMarks _ _)),
        aux_unzip_of_edge hv₂ ((sameEdges_mapMarks _ Dc).edgeUnzippable hv₂.1 hDcw hw₂ hE) hs₂,
        map_list_sum, List.map_map]
      refine (ChordRel.splitSum_map_of_ne_wen (flipMark T) hww
        (fun z hz => hfz fun e : z = Mark.wen => hww (e ▸ hz)) fun a b => toOpened K
          (ArrowSpace.of K true
            (edgeUnzipWith v v' a b (Dc.mapMarks (flipMark T))))).trans ?_
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      beta_reduce
      rw [mapMarks_eq_reword, edgeUnzipWith_reword (fun u => u.map (flipMark T)) _
        (fun _ _ => List.map_append), mapMarks_eq_reword, chords_edgeUnzipWith]
    have hR : openedAlphaMap K (ChordSpace.mk K (chordSum K (chordUnzipFrom v d))) =
        ((ArrowOp.splitWord w).map fun p => G (if foamType d v then p.swap else p)).sum := by
      have hU : UnzipAt v v' d := ⟨hu, List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩⟩
      have hew : edgeWord v d = w := by
        unfold edgeWord
        rw [hs]
      have hterms : chordUnzipFrom v d =
          (ArrowOp.splitWord w).map fun p => (1, SKTG.unzipWith v v' p.1 p.2 d) := by
        rw [chordUnzipFrom_of_unzipAt hU hd.1.1, hew]
      have hcd : ∀ p ∈ ArrowOp.splitWord w, IsChordDiagram (SKTG.unzipWith v v' p.1 p.2 d) :=
        fun p hp => isChordDiagram_unzipWith hU hd (hew ▸ perm_of_mem_splitWord hww hp)
      rw [openedAlphaMap_mk_chordSum fun t ht => by
        rw [hterms] at ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        exact hcd p hp, hterms, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      have hS := same_openLoops_toFoam_unzipWith hd.1.1 hu hs hww p.1 p.2
      rw [hC, ← hDc] at hS
      have hXv := valid_openLoops_toFoam (hcd p hp).1
      simp only [Function.comp_apply, Int.cast_one, one_smul]
      rw [Orientation.mk_orientSum_same hXv (hS.valid hXv) hS, Orientation.mk_orientSum, map_sum,
        chords_edgeUnzipWith, hch]
      cases foamType d v <;> rfl
    rw [hL, hR]
    cases foamType d v
    · rfl
    · simp only [if_true]
      refine List.Perm.sum_eq ?_
      rw [show (fun p => G p.swap) = G ∘ Prod.swap from rfl, ← List.map_map]
      exact ((ArrowOp.splitWord_swap_perm w).map G).symm
  · obtain ⟨w, hs, hww, hu, hF, hDcV, hDcw, hDcS, hE, hst, hC⟩ := hcut d hd hw he
    set X := BoxValues.standard (fun _ => V) C with hX
    set Dc := Cl.foldr openEdge (openLoops (toFoam d)) with hDc
    have hch : Dc.chords = d.chords := chords_foldr_openEdge Cl _
    set t := d.vertices.getD v true with ht
    set f := unzipMark d.chords t w with hf
    set cs := d.chords ++ d.chords ++ d.chords ++ d.chords with hcs
    have hdbl : ∀ far, doubleMark d.chords t w far = f far := fun far => funext fun z => by
      have h0 : ∀ q : Mark → Bool, wenCount (w.takeWhile q) = 0 := fun q =>
        List.count_eq_zero.2 fun hm => hww ((List.takeWhile_sublist q).subset hm)
      rcases z with (c | c) | _
      · simp [hf, doubleMark, unzipMark, h0, Mark.over, Mark.under]
      · simp [hf, doubleMark, unzipMark, h0, Mark.over, Mark.under]
      · rfl
    set φ : List Mark → List Mark := fun u => u.flatMap (f false) with hφ
    have hd₁ : SameEdges g (d.reword φ cs) := he.trans
      ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [Diagram.reword, Function.comp_def]),
        by simp [Diagram.reword]⟩
    have hd₁s : (d.reword φ cs).HasSkeleton :=
      (show SameEdges d (d.reword φ cs) from he.symm.trans hd₁).hasSkeleton hd.1
    have hs₁ : (d.reword φ cs).strandFrom (End.leg v 0) =
        some (End.leg v 0, φ w, End.leg v' 0) := by
      rw [strandFrom_reword, hs]
      rfl
    have hφw : Mark.wen ∉ φ w := fun h => by
      obtain ⟨z, hz, hz'⟩ := List.mem_flatMap.1 h
      rcases z with (c | c) | u
      · simp only [hf, unzipMark, Mark.over] at hz'
        split_ifs at hz' <;> rcases hz' with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · simp only [hf, unzipMark, Mark.under] at hz'
        split_ifs at hz' <;> rcases hz' with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · exact hww hz
    set near := w.flatMap (f false) with hnear
    set far := w.flatMap (f true) with hfar
    have hunz : SKTG.unzipFrom v d = compact (SKTG.unzipWith v v' (if t then far else near)
        (if t then near else far) (d.reword φ cs)) := by
      have hde : doubleEdge v w d = (d.reword φ cs, near, far) := by
        unfold doubleEdge
        rw [← ht, hdbl, hdbl, bindMarks_eq_reword]
        rfl
      unfold SKTG.unzipFrom
      rw [hs]
      dsimp only
      rw [if_pos ⟨rfl, hu⟩, hde, ← ht]
    have hprop : properOp (SKTG.unzipFrom v) d = SKTG.unzipFrom v d := by
      unfold properOp
      have hsk : (SKTG.unzipFrom v d).HasSkeleton := by
        rw [hunz, hasSkeleton_compact]
        exact hasSkeleton_unzipWith_gauss hd₁s (he.2.2.1.trans hg.2.1)
          (unzippable_of_sameEdges hd₁ hu₀) hs₁ hφw _ _
      rw [proper_eq hd, if_pos ⟨hsk, hasChords_unzipFrom v hd.2⟩]
    have hS := same_openLoops_toFoam_unzipWith hd₁s (unzippable_of_sameEdges hd₁ hu₀) hs₁ hφw
      (if t then far else near) (if t then near else far)
    have hZ₁ := EdgeCut.of_edgeUnzippable (hasSkeleton_toFoam hd₁s)
      (edgeUnzippable_toFoam hd₁s (unzippable_of_sameEdges hd₁ hu₀) hs₁ hφw)
    have hT : foamType (d.reword φ cs) v = t := by
      rw [(foamType_unzippable hd₁s (unzippable_of_sameEdges hd₁ hu₀)).1]
      rfl
    rw [unzipClosings_congr hd₁ hd₁s hs₀ hZ₁, ← hCl, hT, toFoam_reword, openLoops_reword,
      foldr_openEdge_reword (φ := φ) rfl, ← hDc] at hS
    have hwi : (if t then (if t then near else far) else if t then far else near) = near := by
      cases t <;> rfl
    have hwo : (if t then (if t then far else near) else if t then near else far) = far := by
      cases t <;> rfl
    rw [hwi, hwo] at hS
    have hU2 : edgeUnzipFrom v Dc = compact (edgeUnzipWith v v' near far (Dc.reword φ cs)) := by
      have hvt : Dc.vertices.getD v true = t := by
        rw [hDcS.2.1, show (Cl.foldr openEdge F).vertices = F.vertices from
          (same_foldr_openStart_edgePre hFv.1 (edgeUnzippable_toFoam hg.1.1 hu₀ hs₀ hw₀).openLoops
            (C := Cl) (fun δ hδ => mem_unzipClosings hZ₀ hδ) [] []).2.2.2.1, ht,
          ← getD_toFoam hd.1 hu hs, show (toFoam d).vertices = (openLoops (toFoam d)).vertices
            from rfl, hF.2.1]
      rw [edgeUnzipFrom_of hst hE]
      unfold doubled
      rw [hvt, hch, ← hf]
      dsimp only
      rw [bindMarks_eq_reword]
      rfl
    have hval : (SKTG.unzipFrom v d).Valid := by
      rw [← hprop]
      exact valid_properOp _ _
    have hSc : Same (openLoops (toFoam (SKTG.unzipFrom v d))) (edgeUnzipFrom v Dc) := by
      rw [hunz, toFoam_compact, openLoops_compact, hU2]
      exact hS.compact
    have hUv := congrFun (value_edgeUnzipFrom_of_wenFree (K := K) (o := true) (W := fun _ => V)
      (W' := fun _ => V) C (fun _ => hV) hDcV hst hww hE rfl fun _ _ _ => rfl) m
    rw [openedValue, LinearMap.comp_apply, hU₁v _ _ (valid_openLoops_toFoam hd)
      (wenFree_openLoops (wenFree_toFoam hw)) hF m, ← hDc]
    refine (map_value_eq _ hDcV hDcw m (f := U₂ ∘ₗ toOpened K)
      (g := toOpened K ∘ₗ ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg v 0)))))
      fun D hD hDw hDe => hU₂ D hD hDw (hDcS.trans hDe)).trans ?_
    rw [LinearMap.comp_apply, ← hUv, hprop, openedValue,
      value_same K true _ (valid_openLoops_toFoam hval) (valid_edgeUnzipFrom hDcV v) hSc]
  · have hnil : Cl = [] := unzipClosings_eq_nil hg.1.1 hu₀ hs₀ hw₀ hlen
    rw [LinearMap.comp_apply, hU₁ D hD hDw hDe, hnil]
    exact hU₂ D hD hDw (by rw [hnil]; exact hDe)

/-- The edge into an end is the same in two diagrams on one skeleton. -/
theorem exists_strandInto_of_sameEdges {g : Diagram σ} {d : Diagram τ} (h : SameEdges g d)
    (hd : d.HasSkeleton) {b : End} {s : Strand} (hs : g.strandInto b = some s) :
    ∃ w, d.strandInto b = some (s.1, w, b) := by
  obtain ⟨t, ht, e⟩ := List.mem_map.1 (h.2.2.2.1.mem_iff.2
    (List.mem_map.2 ⟨s, List.mem_of_find?_eq_some hs, rfl⟩))
  simp only [Prod.mk.injEq] at e
  have hb : s.2.2 = b := of_decide_eq_true
    (List.find?_some (p := fun u : Strand => decide (u.2.2 = b)) hs)
  refine ⟨t.2.1, ?_⟩
  have := strandInto_of_mem_of_nodup hd.nodup_stops ht
  rw [e.2, hb] at this
  rw [this, ← e.1, ← hb, ← e.2]

/-- The unzip of the edge that starts at a vertex acts on the diagrams on a graph, also where it
changes nothing. -/
theorem exists_actsAs_unzipAt {V : Series K 2} (hV : IsVertexSeries V) (C : Series K 1)
    {g : Diagram Unit} (hg : IsChordDiagram g) (u : ℕ) :
    ∃ U : Opened K →ₗ[K] Opened K,
      (∀ d, IsChordDiagram d → SameEdges g d → U (openedAlphaMap K (ChordSpace.of K d)) =
        openedAlphaMap K (ChordSpace.mk K (chordSum K (chordUnzipFrom u d)))) ∧
      (∀ d : Diagram Bool, d.Valid → d.WenFree → SameEdges g d → ∀ m,
        U (openedValue K (BoxValues.standard (fun _ => V) C) d m) =
          openedValue K (BoxValues.standard (fun _ => V) C) (properOp (SKTG.unzipFrom u) d) m) ∧
      ∀ (v' : ℕ) (w : List Mark),
        g.strandFrom (End.leg u 0) = some (End.leg u 0, w, End.leg v' 0) → Unzippable u v' g →
        (SKTG.unzipWith u v' [] [] g).loops.length = g.loops.length →
        ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openLoops (toFoam g)) D →
          U (toOpened K (ArrowSpace.of K true D)) = toOpened K
            (ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl (End.leg u 0))))
              (ArrowSpace.of K true D)) := by
  by_cases hx : ∃ v' w, g.strandFrom (End.leg u 0) = some (End.leg u 0, w, End.leg v' 0) ∧
      Unzippable u v' g
  · obtain ⟨v', w, hs, hu⟩ := hx
    obtain ⟨U, h1, h2, h3⟩ := exists_actsAs_unzipFrom hV C hg hs hu
    refine ⟨U, h1, h2, fun v'' w' hs' _ => ?_⟩
    rw [hs] at hs'
    obtain rfl : v' = v'' := by
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hs'
      exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hs'.2))
    exact h3
  · have hx' : ∀ {σ : Type} (d : Diagram σ), SameEdges g d → ∀ x w v',
        d.strandFrom (End.leg u 0) = some (x, w, End.leg v' 0) → ¬Unzippable u v' d :=
      fun {σ} d he x w v' hs hu => by
        obtain rfl : x = End.leg u 0 := of_decide_eq_true
          (List.find?_some (p := fun t : Strand => decide (t.1 = End.leg u 0)) hs)
        obtain ⟨w', hs'⟩ := he.symm.exists_strandFrom hg.1.1 hs
        exact hx ⟨v', w', hs', unzippable_of_sameEdges he.symm hu⟩
    refine ⟨LinearMap.id, fun d hd he => ?_, fun d hd hw he m => ?_,
      fun v' w hs hu => absurd ⟨v', w, hs, hu⟩ hx⟩
    · have e : chordUnzipFrom u d = [(1, d)] := by
        unfold chordUnzipFrom
        split
        · rename_i x w v' l hs
          rw [if_neg]
          rintro ⟨rfl, hu⟩
          exact hx' d he x w v' hs hu
        · rfl
      simp [e, ChordSpace.of]
    · have e : SKTG.unzipFrom u d = d := by
        unfold SKTG.unzipFrom
        split
        · rename_i x w v' l hs
          rw [if_neg]
          rintro ⟨rfl, hu⟩
          exact hx' d he x w v' hs hu
        · rfl
      unfold properOp
      rw [proper_eq hd, e, if_pos hd]
      rfl

/-- The maps for an unzip that is, on the diagrams on a graph, the unzip from one vertex. -/
theorem exists_actsAs_unzip_aux {V : Series K 2} (hV : IsVertexSeries V) (C : Series K 1)
    {g : Diagram Unit} (hg : IsChordDiagram g) {ε : End} (u : ℕ)
    (hc : ∀ d : Diagram Unit, d.HasSkeleton → SameEdges g d →
      chordUnzip ε d = chordUnzipFrom u d)
    (hk : ∀ d : Diagram Bool, d.HasSkeleton → SameEdges g d →
      SKTG.unzip ε d = SKTG.unzipFrom u d)
    (hu : ∀ v, ε = End.leg v 0 → (g.strandFrom ε).isSome → v = u) :
    ∃ U : Opened K →ₗ[K] Opened K,
      ActsAs (BoxValues.standard (fun _ => V) C) U (Sum.inr ε) g := by
  obtain ⟨U, h1, h2, h3⟩ := exists_actsAs_unzipAt hV C hg u
  refine ⟨U, fun d hd he => ?_, fun d hd hw he m => ?_, fun v v' w hε hs hun hlen => ?_⟩
  · rw [show chordUnary (Sum.inr ε) d = chordUnzip ε d from rfl, hc d hd.1.1 he]
    exact h1 d hd he
  · rw [h2 d hd hw he m]
    unfold properOp
    rw [proper_eq hd, show gaussUnary (Sum.inr ε) d = SKTG.unzip ε d from rfl, hk d hd.1 he]
  · obtain rfl : v = u := hu v hε (by rw [hs]; rfl)
    subst hε
    exact h3 v' w hs hun hlen

/-- **The unzips act** on the diagrams on a graph, with one vertex series in all the boxes. -/
theorem exists_actsAs_unzip {V : Series K 2} (hV : IsVertexSeries V) (C : Series K 1) (ε : End)
    {g : Diagram Unit} (hg : IsChordDiagram g) :
    ∃ U : Opened K →ₗ[K] Opened K,
      ActsAs (BoxValues.standard (fun _ => V) C) U (Sum.inr ε) g := by
  have hid : (∀ d : Diagram Unit, d.HasSkeleton → SameEdges g d → chordUnzip ε d = [(1, d)]) →
      (∀ d : Diagram Bool, d.HasSkeleton → SameEdges g d → SKTG.unzip ε d = d) →
      (∀ v, ε = End.leg v 0 → (g.strandFrom ε).isSome → False) →
      ∃ U : Opened K →ₗ[K] Opened K,
        ActsAs (BoxValues.standard (fun _ => V) C) U (Sum.inr ε) g := fun hc hk hn => by
    refine ⟨LinearMap.id, fun d hd he => ?_, fun d hd hw he m => ?_,
      fun v v' w hε hs => (hn v hε (by rw [hs]; rfl)).elim⟩
    · rw [show chordUnary (Sum.inr ε) d = chordUnzip ε d from rfl, hc d hd.1.1 he]
      simp [ChordSpace.of]
    · unfold properOp
      rw [proper_eq hd, show gaussUnary (Sum.inr ε) d = SKTG.unzip ε d from rfl, hk d hd.1 he,
        if_pos hd]
      rfl
  rcases ε with i | ⟨v, l⟩ | c
  · exact hid (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => by cases h)
  rotate_left
  · exact hid (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ h => by cases h)
  change ∃ U : Opened K →ₗ[K] Opened K,
    ActsAs (BoxValues.standard (fun _ => V) C) U (Sum.inr (End.leg v l)) g
  by_cases hl : l = 0
  swap
  · exact hid (fun _ _ _ => if_neg hl) (fun _ _ _ => if_neg hl)
      (fun _ h _ => hl (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))))
  subst hl
  rcases hf : g.strandFrom (End.leg v 0) with _ | s
  swap
  · have hsome : ∀ {σ : Type} (d : Diagram σ), SameEdges g d →
        ∃ t, d.strandFrom (End.leg v 0) = some t := fun {σ} d he =>
      Option.isSome_iff_exists.1 ((he.isSome_strandFrom _).trans (by rw [hf]; rfl))
    refine exists_actsAs_unzip_aux hV C hg v (fun d _ he => ?_) (fun d _ he => ?_)
      (fun _ h _ => (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))).symm)
    · obtain ⟨t, ht⟩ := hsome d he
      simp [chordUnzip, ht]
    · obtain ⟨t, ht⟩ := hsome d he
      simp [SKTG.unzip, ht]
  have hn : ∀ w, End.leg v 0 = End.leg w 0 → (g.strandFrom (End.leg v 0)).isSome → False :=
    fun _ _ h => by rw [hf] at h; exact Bool.false_ne_true h
  have hnone : ∀ {σ : Type} (d : Diagram σ), SameEdges g d →
      d.strandFrom (End.leg v 0) = none := fun {σ} d he =>
    Option.not_isSome_iff_eq_none.1 (by rw [he.isSome_strandFrom, hf]; exact Bool.false_ne_true)
  by_cases hi : ∃ v' w, g.strandInto (End.leg v 0) = some (End.leg v' 0, w, End.leg v 0)
  · obtain ⟨v', w, hi⟩ := hi
    refine exists_actsAs_unzip_aux hV C hg v' (fun d hd he => ?_) (fun d hd he => ?_)
      (fun x h hs => (hn x h hs).elim)
    · obtain ⟨w', ht⟩ := exists_strandInto_of_sameEdges he hd hi
      simp [chordUnzip, hnone d he, ht]
    · obtain ⟨w', ht⟩ := exists_strandInto_of_sameEdges he hd hi
      simp [SKTG.unzip, hnone d he, ht]
  · have hno : ∀ {σ : Type} (d : Diagram σ), SameEdges g d → ∀ v' w x,
        d.strandInto (End.leg v 0) ≠ some (End.leg v' 0, w, x) := fun {σ} d he v' w x ht => by
      obtain ⟨w', h⟩ := exists_strandInto_of_sameEdges he.symm hg.1.1 ht
      exact hi ⟨v', w', h⟩
    refine hid (fun d _ he => ?_) (fun d _ he => ?_) hn
    · simp only [chordUnzip, if_true, hnone d he]
      split
      · rename_i h
        simp at h
      · rename_i x v' l' w y h1 h2
        rw [if_neg]
        rintro rfl
        exact hno d he _ _ _ h2
      · rfl
    · simp only [SKTG.unzip, if_true, hnone d he]
      split
      · rename_i h
        simp at h
      · rename_i x v' l' w y h1 h2
        rw [if_neg]
        rintro rfl
        exact hno d he _ _ _ h2
      · rfl

end SKTG

end WFoamB
