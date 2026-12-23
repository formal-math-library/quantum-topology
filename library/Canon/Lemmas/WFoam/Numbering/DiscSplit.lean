import Canon.Lemmas.WFoam.Numbering.SplitStep
import Canon.Lemmas.WFoam.FuseComm

/-!
# The disc unzip is an unzip after the cap is split

Unzipping a capped edge gives, up to the order of the edges, what unzipping it as an edge
between two vertices gives after its cap is split by a vertex of the fitting type
(`WFoamB.same_edgeUnzipFrom_capSplit`). As splitting a cap and the unzip of an edge between two
vertices respect the congruence without disc unzips, so does the disc unzip
(`WFoamB.EdgeCong.discUnzipFrom`).
-/

namespace WFoamB

open Diagram

/-- Forgetting the chords without marks respects equality on a skeleton. -/
theorem Diagram.Same.compact_congr {σ : Type} {X Y : Diagram σ} (h : Same X Y) :
    Same X.compact Y.compact := by
  have hm := h.marks_perm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hu : ((List.range Y.chords.length).filter fun c =>
      decide (Mark.over c ∉ Y.marks ∧ Mark.under c ∉ Y.marks)) =
      (List.range X.chords.length).filter fun c =>
        decide (Mark.over c ∉ X.marks ∧ Mark.under c ∉ X.marks) := by
    rw [h4]
    exact List.filter_congr fun c _ => decide_eq_decide.2 (by rw [hm.mem_iff, hm.mem_iff])
  unfold Diagram.compact
  simp only [hu]
  rw [h4]
  refine ⟨h1, h2, h3, rfl, h5.map _, ?_⟩
  simp only [List.map_id', List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at h6 ⊢
  have key : ∀ (f : Mark → Mark) (L : List (List Mark)),
      (L.map (List.map f)).map (Cycle.ofList : List Mark → Cycle Mark) =
        (L.map (Cycle.ofList : List Mark → Cycle Mark)).map (Cycle.map f) := fun f L => by
    rw [List.map_map, List.map_map]
    rfl
  change ((Y.loops.map (List.map _)).map Cycle.ofList).Perm
    ((X.loops.map (List.map _)).map Cycle.ofList)
  rw [key, key]
  exact h6.map _

/-- The edges left by a joining start and stop where edges did. -/
theorem ends_mem_fuse {σ : Type} {d : Diagram σ} {ε : End} {s : Strand}
    (h : s ∈ (fuse ε d).strands) : s.1 ∈ d.starts ∧ s.2.2 ∈ d.stops := by
  have keep : ∀ t ∈ d.strands, t.1 ∈ d.starts ∧ t.2.2 ∈ d.stops := fun t ht =>
    ⟨List.mem_map.2 ⟨t, ht, rfl⟩, List.mem_map.2 ⟨t, ht, rfl⟩⟩
  unfold fuse at h
  cases hx : d.strandInto ε with
  | none => rw [hx] at h; exact keep s h
  | some x =>
    cases hy : d.strandFrom ε with
    | none => rw [hx, hy] at h; exact keep s h
    | some y =>
      rw [hx, hy] at h
      dsimp only at h
      split_ifs at h
      · exact keep s (List.mem_of_mem_erase h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨(keep x (List.mem_of_find?_eq_some hx)).1, (keep y (List.mem_of_find?_eq_some hy)).2⟩
        · exact keep s (List.mem_of_mem_erase (List.mem_of_mem_erase h))

/-- Doubling an edge commutes with the splitting of a cap. -/
theorem doubled_capSplit {d : Diagram Bool} {v : ℕ} (hv : v < d.vertices.length) (t : Bool)
    (c : ℕ) (w : List Mark) :
    doubled v w (d.capSplit t c) =
      ((doubled v w d).1.capSplit t c, (doubled v w d).2.1, (doubled v w d).2.2) := by
  have hf : (splitPiece [] t : Diagram Bool).IsBlank := isBlank_splitPiece t
  have hC : (d.capSplit t c).chords = d.chords := chords_juxt_blank hf d
  have hV : (d.capSplit t c).vertices.getD v true = d.vertices.getD v true := by
    change (d.vertices ++ [t]).getD v true = _
    rw [List.getD_append _ _ _ _ hv]
  unfold doubled
  dsimp only
  rw [hC, hV]
  refine Prod.ext ?_ rfl
  change (((juxt d (splitPiece [] t)).mapEnds _).bindMarks _).setChords _ = _
  rw [bindMarks_mapEnds, ← juxt_bindMarks_blank hf]
  refine Eq.trans ?_ (congrArg (mapEnds (capStemSwap d.vertices.length c))
    (juxt_setChords_blank hf _ _).symm)
  rfl

/-- The two unzips of one edge, before the chords without marks are forgotten. -/
theorem same_edgeUnzipWith_capSplit {X : Diagram Bool} (hX : X.HasSkeleton) {v c : ℕ}
    {w : List Mark} (ho1 : X.isOut (End.leg v 1) = true) (ho2 : X.isOut (End.leg v 2) = true)
    (hs : X.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) (t : Bool)
    (wi wo : List Mark) :
    Same (edgeUnzipWith v X.vertices.length wi wo (X.capSplit t c))
      (discUnzipWith v c wi wo X) := by
  obtain ⟨N, hN⟩ : ∃ N, N = X.vertices.length := ⟨_, rfl⟩
  have hsm : (End.leg v 0, w, End.cap c) ∈ X.strands := List.mem_of_find?_eq_some hs
  have hmem : ∀ s ∈ X.strands, s.1 ∈ X.skeletonEnds ∧ s.2.2 ∈ X.skeletonEnds := fun s hs =>
    ⟨hX.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩),
      hX.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  have hv : v < N := hN ▸ lt_of_leg_mem_skeletonEnds (hmem _ hsm).1
  have hc : c < X.caps := cap_mem_skeletonEnds.1 (hmem _ hsm).2
  obtain ⟨R, hR⟩ : ∃ R, R = X.strands.erase (End.leg v 0, w, End.cap c) := ⟨_, rfl⟩
  have m1 : End.leg v 1 ∈ X.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ X.stops := isOut_iff.1 ho2
  have k1 : End.leg v 1 ∉ X.starts := fun h => hX.not_mem_stops h m1
  have k2 : End.leg v 2 ∉ X.starts := fun h => hX.not_mem_stops h m2
  have kc : End.cap c ∉ X.starts := fun h =>
    hX.not_mem_stops h (List.mem_map.2 ⟨_, hsm, rfl⟩)
  have hRm : ∀ s ∈ R, s.1 ≠ End.cap c ∧ s.2.2 ≠ End.cap c := by
    intro s hs'
    rw [hR] at hs'
    refine ⟨fun e => kc (List.mem_map.2 ⟨s, List.mem_of_mem_erase hs', e⟩), fun e => ?_⟩
    exact ((mem_erase_ends hX hsm s.2.2).2.1 (List.mem_map.2 ⟨s, hs', rfl⟩)).2 e
  have hfix : R.map (fun s => (capStemSwap N c s.1, s.2.1, capStemSwap N c s.2.2)) = R := by
    conv_rhs => rw [← List.map_id R]
    refine List.map_congr_left fun s hs' => ?_
    have hx := hmem s (List.mem_of_mem_erase (hR ▸ hs'))
    rw [hN, capStemSwap_of_mem hx.1 (hRm s hs').1, capStemSwap_of_mem hx.2 (hRm s hs').2]
    rfl
  have hv0 : capStemSwap N c (End.leg v 0) = End.leg v 0 :=
    capStemSwap_leg N c fun h => Nat.ne_of_lt hv h.1
  have hsB : (X.capSplit t c).strands = (X.strands.map fun s =>
      (capStemSwap N c s.1, s.2.1, capStemSwap N c s.2.2)) ++
        [(End.leg N 1, [], End.cap c), (End.leg N 2, [], End.cap X.caps)] := by
    rw [hN]
    exact strands_capSplitWith (fun _ => rfl) t hc
  have hsF : (X.capSplit t c).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.leg N 0) := by
    have := strandFrom_mapEnds (capStemSwap N c).injective (End.leg v 0)
      (juxt X (splitPiece [] t))
    rw [hv0, strandFrom_juxt_blank (isBlank_splitPiece t) (leg_mem_skeletonEnds (hN ▸ hv) 0), hs,
      Option.map_some, hv0, capStemSwap_left] at this
    rw [hN] at this ⊢
    exact this
  rw [← hN, edgeUnzipWith_of hsF, discUnzipWith_of hs, ← hR]
  have hinj : Function.Injective fun s : Strand =>
      (capStemSwap N c s.1, s.2.1, capStemSwap N c s.2.2) :=
    strandMap_injective (capStemSwap N c).injective
  have e1 : (X.capSplit t c).strands.erase (End.leg v 0, w, End.leg N 0) =
      R ++ [(End.leg N 1, [], End.cap c), (End.leg N 2, [], End.cap X.caps)] := by
    rw [hsB]
    have hm : ((End.leg v 0, w, End.leg N 0) : Strand) ∈ X.strands.map fun s =>
        (capStemSwap N c s.1, s.2.1, capStemSwap N c s.2.2) :=
      List.mem_map.2 ⟨_, hsm, by rw [hv0, capStemSwap_left]⟩
    rw [List.erase_append_left _ hm]
    have := List.map_erase hinj (a := (End.leg v 0, w, End.cap c)) X.strands
    rw [hv0, capStemSwap_left] at this
    rw [← this, ← hR, hfix]
  rw [e1]
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = (X.capSplit t c).setStrands ((End.leg v 1, wi, End.leg N 1) ::
      (End.leg v 2, wo, End.leg N 2) ::
        (R ++ [(End.leg N 1, [], End.cap c), (End.leg N 2, [], End.cap X.caps)])) := ⟨_, rfl⟩
  rw [← hd₁]
  have hp : d₁.strands.Perm ((End.leg v 1, wi, End.leg N 1) :: (End.leg N 1, [], End.cap c) ::
      (End.leg v 2, wo, End.leg N 2) :: (End.leg N 2, [], End.cap X.caps) :: R) := by
    rw [hd₁]
    refine List.Perm.cons _ ?_
    refine ((List.perm_append_comm).cons _).trans ?_
    exact List.Perm.swap _ _ _
  have hNst : ∀ l, End.leg N l ∉ R.map (fun s => s.1) ∧ End.leg N l ∉ R.map (fun s => s.2.2) := by
    intro l
    constructor <;> intro h <;> obtain ⟨s, hs', e⟩ := List.mem_map.1 h <;>
      have hx := hmem s (List.mem_of_mem_erase (hR ▸ hs'))
    · have h1 := hx.1
      rw [show s.1 = End.leg N l from e] at h1
      have h2 := lt_of_leg_mem_skeletonEnds h1
      omega
    · have h1 := hx.2
      rw [show s.2.2 = End.leg N l from e] at h1
      have h2 := lt_of_leg_mem_skeletonEnds h1
      omega
  have nSR : (R.map fun s => s.1).Nodup :=
    hX.nodup_starts.sublist (hR ▸ List.erase_sublist.map _)
  have nTR : (R.map fun s => s.2.2).Nodup :=
    hX.nodup_stops.sublist (hR ▸ List.erase_sublist.map _)
  have hkC : End.cap X.caps ∉ R.map (fun s => s.2.2) := fun h => by
    obtain ⟨s, hs', e⟩ := List.mem_map.1 h
    exact cap_caps_not_mem_skeletonEnds X
      (e ▸ (hmem s (List.mem_of_mem_erase (hR ▸ hs'))).2)
  have hkc : End.cap c ∉ R.map (fun s => s.2.2) := fun h => by
    obtain ⟨s, hs', e⟩ := List.mem_map.1 h
    exact (hRm s hs').2 e
  have hk1 : ∀ l : Leg, (l = 1 ∨ l = 2) → End.leg v l ∉ R.map (fun s => s.1) := by
    intro l hl h
    have : End.leg v l ∈ X.starts := (List.erase_sublist.map _).subset (hR ▸ h)
    rcases hl with rfl | rfl
    · exact k1 this
    · exact k2 this
  have hcC : (End.cap c : End) ≠ End.cap X.caps := fun e => by
    have := Sum.inr.inj (Sum.inr.inj e); omega
  have nS : d₁.starts.Nodup := by
    rw [starts, (hp.map _).nodup_iff]
    change (End.leg v 1 :: End.leg N 1 :: End.leg v 2 :: End.leg N 2 ::
      R.map fun s => s.1).Nodup
    simp [leg_inj, hk1, (hNst 1).1, (hNst 2).1, nSR, Nat.ne_of_lt hv, (Nat.ne_of_lt hv).symm]
  have nT : d₁.stops.Nodup := by
    rw [stops, (hp.map _).nodup_iff]
    change (End.leg N 1 :: End.cap c :: End.leg N 2 :: End.cap X.caps ::
      R.map fun s => s.2.2).Nodup
    simp [leg_inj, leg_ne_cap, (leg_ne_cap _ _ _).symm, (hNst 1).2, (hNst 2).2, nTR, hkC, hkc,
      hcC]
  have hord : List.Perm [End.leg N 2, End.leg v 2, End.leg N 1, End.leg v 1]
      [End.leg v 2, End.leg v 1, End.leg N 2, End.leg N 1] := by
    refine List.perm_iff_count.2 fun x => ?_
    simp only [List.count_cons, List.count_nil]
    omega
  have hnd : [End.leg N 2, End.leg v 2, End.leg N 1, End.leg v 1].Nodup := by
    simp [leg_inj, Nat.ne_of_lt hv, (Nat.ne_of_lt hv).symm]
  have s1 := same_foldr_fuse_of_perm nS nT hnd hord
  simp only [List.foldr_cons, List.foldr_nil] at s1 ⊢
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = d₁.setStrands ((End.leg v 2, wo ++ [], End.cap X.caps) ::
      (End.leg v 1, wi ++ [], End.cap c) :: R) := ⟨_, rfl⟩
  have s2 : Same (fuse (End.leg N 2) (fuse (End.leg N 1) d₁)) d₂ := by
    refine same_fuse_fuse nS nT (same_fuse_of_perm nS nT hp rfl rfl) fun n1 n2 => ?_
    rw [hd₂]
    refine (same_fuse_of_perm (x := (End.leg v 2, wo, End.leg N 2))
      (y := (End.leg N 2, [], End.cap X.caps)) (R := (End.leg v 1, wi ++ [], End.cap c) :: R)
      n1 n2 ?_ rfl rfl)
    exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  obtain ⟨D, hD⟩ : ∃ D, D = Diagram.mk X.ends X.vertices (X.caps + 1)
      ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap X.caps) :: R) X.loops X.chords :=
    ⟨_, rfl⟩
  rw [← hD]
  have s3 : Same d₂ (D.setVertices (X.vertices ++ [t])) := by
    rw [hd₂, hd₁, hD, List.append_nil, List.append_nil]
    have eL : (X.capSplit t c).loops = X.loops := by
      change X.loops ++ _ = X.loops
      exact List.append_nil _
    refine ⟨rfl, rfl, rfl, (chords_juxt_blank (isBlank_splitPiece t) X).symm, List.Perm.swap _ _ _,
      List.Perm.of_eq ?_⟩
    rw [show ∀ (S : List Strand) (Z : Diagram Bool), (Z.setStrands S).loops = Z.loops from
      fun _ _ => rfl, show ∀ (S : List Strand) (Z : Diagram Bool),
      (Z.setStrands S).loops = Z.loops from fun _ _ => rfl, eL]
    rfl
  have n2' := nodup_fuse (ε := End.leg N 1) nS nT
  have n3 := nodup_fuse (ε := End.leg N 2) n2'.1 n2'.2
  have s4 : Same (fuse (End.leg v 1) (fuse (End.leg N 2) (fuse (End.leg N 1) d₁)))
      (fuse (End.leg v 1) (D.setVertices (X.vertices ++ [t]))) :=
    (s2.trans s3).fuse n3.1 n3.2 _
  have n4 := nodup_fuse (ε := End.leg v 1) n3.1 n3.2
  have s5 := s1.trans (s4.fuse n4.1 n4.2 (End.leg v 2))
  rw [fuse_setVertices, fuse_setVertices] at s5
  obtain ⟨G, hG⟩ : ∃ G, G = fuse (End.leg v 2) (fuse (End.leg v 1) D) := ⟨_, rfl⟩
  rw [← hG] at s5 ⊢
  have s6 := (s5.mapEnds (End.map id (shiftDown [v, N]) id)).setVertices
    (((X.vertices ++ [t]).eraseIdx (max v N)).eraseIdx (min v N))
  have hval : ((X.vertices ++ [t]).eraseIdx (max v N)).eraseIdx (min v N) =
      X.vertices.eraseIdx v := by
    rw [max_eq_right hv.le, min_eq_left hv.le, hN,
      List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self]
    simp
  have key : (G.setVertices (X.vertices ++ [t])).mapEnds (End.map id (shiftDown [v, N]) id) =
      (G.mapEnds (End.map id (shiftDown [v]) id)).setVertices (X.vertices ++ [t]) := by
    refine eq_of_parts rfl rfl rfl ?_ rfl rfl
    change G.strands.map _ = G.strands.map _
    refine List.map_congr_left fun s hs' => ?_
    have hk : ∀ e, e ∈ D.starts ∨ e ∈ D.stops →
        End.map id (shiftDown [v, N]) id e = End.map id (shiftDown [v]) id e := by
      intro e he
      have hle : ∀ (u : ℕ) (l : Leg), e = End.leg u l → u ≤ N := by
        intro u l hul
        subst hul
        have hsk : End.leg u l ∈ X.skeletonEnds ∨ u = v := by
          rw [hD] at he
          rcases he with he | he <;> obtain ⟨r, hr, e⟩ := List.mem_map.1 he <;>
            rcases List.mem_cons.1 hr with rfl | hr
          · exact Or.inr (leg_inj.1 e).1.symm
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact Or.inr (leg_inj.1 e).1.symm
            · exact Or.inl (e ▸ (hmem r (List.mem_of_mem_erase (hR ▸ hr))).1)
          · exact absurd e.symm (leg_ne_cap _ _ _)
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact absurd e.symm (leg_ne_cap _ _ _)
            · exact Or.inl (e ▸ (hmem r (List.mem_of_mem_erase (hR ▸ hr))).2)
        rcases hsk with h | rfl
        · exact hN ▸ (lt_of_leg_mem_skeletonEnds h).le
        · exact hv.le
      rcases e with i | ⟨u, l⟩ | k
      · rfl
      · refine congrArg (fun x => End.leg x l) ?_
        have := hle u l rfl
        rw [shiftDown_pair, shiftDown_single]
        split_ifs <;> omega
      · rfl
    rw [hG] at hs'
    have h2 := ends_mem_fuse hs'
    obtain ⟨r, hr, er⟩ := List.mem_map.1 h2.1
    obtain ⟨r', hr', er'⟩ := List.mem_map.1 h2.2
    exact Prod.ext (hk _ (Or.inl (er ▸ (ends_mem_fuse hr).1)))
      (Prod.ext rfl (hk _ (Or.inr (er' ▸ (ends_mem_fuse hr').2))))
  rw [key, hval] at s6
  have eV : (X.capSplit t c).vertices = X.vertices ++ [t] := rfl
  rw [eV, hval]
  exact s6

/-- The disc unzip of a capped edge is, up to the order of the edges, the unzip of the edge
after the cap is split by a vertex of the fitting type. -/
theorem same_edgeUnzipFrom_capSplit {d : Diagram Bool} (hd : d.Valid) {v c : ℕ}
    (hu : DiscUnzippable v c d) {t : Bool}
    (ht : ∀ w, d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) →
      ((d.vertices.getD v true = t) ↔ wenCount w % 2 = 1)) :
    EdgeUnzippable v d.vertices.length (d.capSplit t c) ∧
      Same (edgeUnzipFrom v (d.capSplit t c)) (discUnzipFrom v d) := by
  obtain ⟨ho1, ho2, w, hs⟩ := id hu
  obtain ⟨N, hN⟩ : ∃ N, N = d.vertices.length := ⟨_, rfl⟩
  have hsm := hd.ends_mem (List.mem_of_find?_eq_some hs)
  have hv : v < N := hN ▸ lt_of_leg_mem_skeletonEnds hsm.1
  have hc : c < d.caps := cap_mem_skeletonEnds.1 hsm.2
  have hf : (splitPiece [] t : Diagram Bool).IsBlank := isBlank_splitPiece t
  have hl : ∀ l, capStemSwap N c (End.leg v l) = End.leg v l := fun l =>
    capStemSwap_leg N c fun h => Nat.ne_of_lt hv h.1
  have hsF : (d.capSplit t c).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.leg N 0) := by
    have := strandFrom_mapEnds (capStemSwap N c).injective (End.leg v 0)
      (juxt d (splitPiece [] t))
    rw [hl, strandFrom_juxt_blank hf (leg_mem_skeletonEnds (hN ▸ hv) 0), hs, Option.map_some, hl,
      capStemSwap_left] at this
    rw [hN] at this ⊢
    exact this
  have hout : ∀ l, d.isOut (End.leg v l) = true →
      (d.capSplit t c).isOut (End.leg v l) = true := fun l h => by
    have := isOut_mapEnds (capStemSwap N c).injective (End.leg v l) (juxt d (splitPiece [] t))
    rw [hl] at this
    rw [hN] at this
    refine this.trans (Eq.trans ?_ h)
    unfold isOut
    rw [strandInto_juxt_blank hf (leg_mem_skeletonEnds (hN ▸ hv) l)]
  have hB : (d.capSplit t c).strands = _ := strands_capSplitWith (u := []) (fun _ => rfl) t hc
  have hfrom : ∀ l : Leg, (l = 1 ∨ l = 2) →
      ((d.capSplit t c).strandFrom (End.leg N l)).isSome := by
    intro l hl'
    refine List.find?_isSome.2 ?_
    rcases hl' with rfl | rfl
    · exact ⟨_, hB ▸ List.mem_append_right _ (List.mem_cons_self ..), by simp [hN]⟩
    · exact ⟨_, hB ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        by simp [hN]⟩
  have hpar : ((d.capSplit t c).vertices.getD v true = (d.capSplit t c).vertices.getD N true) ↔
      wenCount w % 2 = 1 := by
    change ((d.vertices ++ [t]).getD v true = (d.vertices ++ [t]).getD N true) ↔ _
    rw [List.getD_append _ _ _ _ (hN ▸ hv), List.getD_append_right _ _ _ _ hN.ge, hN, Nat.sub_self]
    exact ht w hs
  have huB : EdgeUnzippable v N (d.capSplit t c) :=
    ⟨Nat.ne_of_lt hv, hout 1 ho1, hout 2 ho2, hfrom 1 (Or.inl rfl), hfrom 2 (Or.inr rfl), w, hsF,
      hpar⟩
  rw [← hN]
  refine ⟨huB, ?_⟩
  rw [edgeUnzipFrom_of hsF huB, discUnzipFrom_of hs hu,
    doubled_capSplit (hN ▸ hv) t c w]
  obtain ⟨X, hX⟩ : ∃ X, X = (doubled v w d).1 := ⟨_, rfl⟩
  have hXd : X.HasSkeleton := hX ▸ (hasSkeleton_doubled v w d).2 hd.1
  have hXN : X.vertices.length = N := by rw [hX, hN]; rfl
  have x1 : X.isOut (End.leg v 1) = true := by rw [hX, isOut_doubled, ho1]
  have x2 : X.isOut (End.leg v 2) = true := by rw [hX, isOut_doubled, ho2]
  obtain ⟨w', hs₁⟩ : ∃ w', X.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c) := by
    rw [hX, strandFrom_doubled, hs]
    exact ⟨_, rfl⟩
  rw [← hX]
  have hsame := same_edgeUnzipWith_capSplit hXd x1 x2 hs₁ t (doubled v w d).2.1
    (doubled v w d).2.2
  rw [hXN] at hsame
  exact hsame.compact_congr

/-- The disc unzip respects the congruence without disc unzips. -/
theorem EdgeCong.discUnzipFrom {M : Diagram Bool → Diagram Bool → Prop} {o : Bool}
    (hM : IsMoves M) (hS : SplitSteps M o) {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : EdgeCong M o a b) (v : ℕ) :
    EdgeCong M o (WFoamB.discUnzipFrom v a) (WFoamB.discUnzipFrom v b) := by
  have hp : ParityEq a b := (EdgeCong.steady hM ha h).2.2.1
  by_cases hu : ∃ c, DiscUnzippable v c a
  swap
  · rw [discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩, discUnzipFrom_of_not fun c hc =>
      hu ⟨c, (hp.discUnzippable_iff ha.1 hb.1 v c).2 hc⟩]
    exact h
  obtain ⟨c, hu⟩ := hu
  have hu' := (hp.discUnzippable_iff ha.1 hb.1 v c).1 hu
  obtain ⟨-, -, w, hs⟩ := id hu
  have hsm := ha.ends_mem (List.mem_of_find?_eq_some hs)
  have hc : c < a.caps := cap_mem_skeletonEnds.1 hsm.2
  obtain ⟨δ, hδ⟩ := EdgeCong.capSplit hM hS ha h hc
  obtain ⟨t, ht⟩ : ∃ t, t = if wenCount w % 2 = 1 then a.vertices.getD v true
      else !a.vertices.getD v true := ⟨_, rfl⟩
  have hta : ∀ w', a.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c) →
      ((a.vertices.getD v true = t) ↔ wenCount w' % 2 = 1) := by
    intro w' hw'
    rw [hs] at hw'
    cases hw'
    rw [ht]
    split_ifs with h <;> simp [h]
  obtain ⟨huA, sA⟩ := same_edgeUnzipFrom_capSplit ha hu hta
  have vA := ha.capSplit t hc
  have vB := hb.capSplit (t != δ) (hp.2.2.1 ▸ hc)
  have hpB : ParityEq (a.capSplit t c) (b.capSplit (t != δ) c) :=
    (EdgeCong.steady hM vA (hδ t)).2.2.1
  have huB : EdgeUnzippable v b.vertices.length (b.capSplit (t != δ) c) :=
    hp.2.1 ▸ (hpB.edgeUnzippable_iff vA.1 vB.1 v _).1 huA
  have htb : ∀ w', b.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.cap c) →
      ((b.vertices.getD v true = (t != δ)) ↔ wenCount w' % 2 = 1) := by
    intro w' hw'
    obtain ⟨-, -, -, -, -, w'', hs'', hpar⟩ := huB
    have hvb : v < b.vertices.length :=
      lt_of_leg_mem_skeletonEnds (hb.ends_mem (List.mem_of_find?_eq_some hw')).1
    have := strandFrom_mapEnds (capStemSwap b.vertices.length c).injective (End.leg v 0)
      (juxt b (splitPiece [] (t != δ)))
    rw [capStemSwap_leg _ _ (fun h => Nat.ne_of_lt hvb h.1),
      strandFrom_juxt_blank (isBlank_splitPiece _) (leg_mem_skeletonEnds hvb 0), hw'] at this
    have hs3 := hs''.symm.trans this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs3
    rw [hs3.2.1] at hpar
    change ((b.vertices ++ [t != δ]).getD v true =
      (b.vertices ++ [t != δ]).getD b.vertices.length true) ↔ _ at hpar
    rwa [List.getD_append _ _ _ _ hvb, List.getD_append_right _ _ _ _ le_rfl,
      Nat.sub_self] at hpar
  obtain ⟨-, sB⟩ := same_edgeUnzipFrom_capSplit hb hu' htb
  have uA := valid_edgeUnzipFrom vA v
  have uB := valid_edgeUnzipFrom vB v
  exact ((Cong.of_same hM.ofORel uA (valid_discUnzipFrom ha v) sA).symm M _).trans M _
    ((Cong.aux_of_valid (u := WFoamB.edgeAux o) (Sum.inl (Sum.inr (Sum.inl v))) vA vB uA uB
      (hδ t)).trans M _ (Cong.of_same hM.ofORel uB (valid_discUnzipFrom hb v) sB))

end WFoamB
