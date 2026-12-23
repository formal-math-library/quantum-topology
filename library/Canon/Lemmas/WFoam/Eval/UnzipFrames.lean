import Canon.Lemmas.WFoam.Eval.MoveFrames
import Canon.Lemmas.WFoam.RelSpan.EdgeGlue
import Canon.Lemmas.WFoam.CongParity

/-!
# Frames of unzipped diagrams

Taking the frame of sites commutes with the gluing that unzips an edge, as long as the legs of
the two vertices that disappear carry no slots; an edge with wens only is doubled by doing
nothing to the marks.

## Main results

* `WFoamB.Diagram.frameWith_edgeGlue`: the frame of a glued diagram.
* `WFoamB.Diagram.edgeUnzipFrom_of_wens`: the unzip of an edge with wens only.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type} {n : ℕ}

theorem fuse_setChords (ε : End) (cs : List τ) (d : Diagram σ) :
    fuse ε (d.setChords cs) = (fuse ε d).setChords cs := by
  unfold fuse
  rw [show (d.setChords cs).strandInto ε = d.strandInto ε from rfl,
    show (d.setChords cs).strandFrom ε = d.strandFrom ε from rfl]
  split
  · split_ifs <;> rfl
  · rfl
  · rfl

theorem foldr_fuse_setChords (εs : List End) (cs : List τ) (d : Diagram σ) :
    εs.foldr fuse (d.setChords cs) = (εs.foldr fuse d).setChords cs := by
  induction εs with
  | nil => rfl
  | cons ε εs ih => rw [List.foldr_cons, List.foldr_cons, ih, fuse_setChords]

/-- Unzipping does not look at the chords. -/
theorem edgeUnzipWith_setChords {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) (wi wo : List Mark) (cs : List τ) :
    edgeUnzipWith v v' wi wo (d.setChords cs) = (edgeUnzipWith v v' wi wo d).setChords cs := by
  rw [edgeUnzipWith_of hs, edgeUnzipWith_of (d := d.setChords cs) hs]
  have e : (d.setChords cs).setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) :: (d.setChords cs).strands.erase s) =
      (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s)).setChords cs := rfl
  rw [e, foldr_fuse_setChords]
  rfl

/-- Joining edges at an end without slots commutes with taking the frame of sites. -/
theorem fuse_frameWith {ψ : Site → List (Fin n)} {ε : End} (hε : ψ (Sum.inr ε) = [])
    (d : Diagram σ) : fuse ε (d.frameWith ψ) = (fuse ε d).frameWith ψ := by
  let g : Strand → Strand := fun s => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2)
  let G : List Mark → List Mark := fun w => (w.map Sum.inl).flatMap (siteWord ψ)
  have he : ∀ x : Diagram σ, x.frameWith ψ = (x.edit g G).setChords (List.replicate n ()) :=
    fun _ => rfl
  rw [he, he, fuse_setChords]
  refine congrArg (fun x => setChords x _) ?_
  have hε' : siteWord ψ (Sum.inr ε) = [] := by simp [siteWord, hε]
  have h := edit_fuse_edit (g := g) (g' := id) (g'' := g) (G := G) (G' := id) (G'' := G)
    (ε := ε) (d := d) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y hx hy _ => ?_) fun x hx hy => ?_
  · exact (edit_eq_self (fun _ _ => rfl) fun _ _ => rfl).symm.trans h
  · have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
    have hy1 : y.1 = ε := by simpa using List.find?_some hy
    simp [g, strandSites, hx2, hy1, hε']
  · have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
    have hx1 : x.1 = ε := by simpa using List.find?_some hy
    simp [g, G, strandSites, hx1, hx2, hε']

theorem foldr_fuse_frameWith {ψ : Site → List (Fin n)} (εs : List End)
    (hε : ∀ ε ∈ εs, ψ (Sum.inr ε) = []) (d : Diagram σ) :
    εs.foldr fuse (d.frameWith ψ) = (εs.foldr fuse d).frameWith ψ := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun e he => hε e (List.mem_cons_of_mem _ he),
      fuse_frameWith (hε ε List.mem_cons_self)]

/-- The rest of a frame of sites is the frame of the rest. -/
theorem edgeRest_frameWith (ψ : Site → List (Fin n)) (v : ℕ) (d : Diagram σ) :
    edgeRest v (d.frameWith ψ) = (edgeRest v d).frameWith ψ := by
  have he : ∀ x : Diagram σ, x.frameWith ψ = (x.edit
      (fun s => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2))
      fun w => (w.map Sum.inl).flatMap (siteWord ψ)).setChords (List.replicate n ()) :=
    fun _ => rfl
  have hc : ∀ (x : Diagram σ) (cs : List Unit),
      edgeRest v (x.setChords cs) = (edgeRest v x).setChords cs := by
    intro x cs
    unfold edgeRest
    rw [show (x.setChords cs).strandFrom (End.leg v 0) = x.strandFrom (End.leg v 0) from rfl]
    cases h : x.strandFrom (End.leg v 0) <;> rfl
  rw [he, he, hc, edgeRest_edit (E := fun s => (s.1, (strandSites s).flatMap (siteWord ψ), s.2.2))
    fun _ => ⟨rfl, rfl⟩]

/-- Renumbering ends commutes with taking the frame of sites. -/
theorem frameWith_mapEnds {f : End → End} {ψ ψ' : Site → List (Fin n)} {d : Diagram σ}
    (he : ∀ e, e ∈ d.starts ∨ e ∈ d.stops → ψ' (Sum.inr (f e)) = ψ (Sum.inr e))
    (hm : ∀ x, ψ' (Sum.inl x) = ψ (Sum.inl x)) :
    (d.mapEnds f).frameWith ψ' = (d.frameWith ψ).mapEnds f := by
  have hl : ∀ y, siteWord ψ' (Sum.inl y) = siteWord ψ (Sum.inl y) := fun y => by
    simp only [siteWord, hm]
  unfold frameWith mapEnds setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  refine congrArg₂ (fun a b => Diagram.mk _ _ _ a b _) ?_ ?_
  · refine List.map_congr_left fun s hs => ?_
    have h1 := he s.1 (Or.inl (List.mem_map_of_mem hs))
    have h2 := he s.2.2 (Or.inr (List.mem_map_of_mem hs))
    simp only [Function.comp_apply, strandSites, List.cons_append, List.flatMap_cons,
      List.flatMap_append, List.flatMap_nil, List.flatMap_map, hl]
    simp only [siteWord, h1, h2]
  · exact List.map_congr_left fun w _ => List.flatMap_congr fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      exact hl y

/-- **The frame of a glued diagram.** The slots `ψ'` of the glued diagram are those of `ψ`
before the renumbering of the vertices, and the legs of the two vertices have none. -/
theorem frameWith_edgeGlue {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {wi wo : List Mark}
    (hi : ∀ x ∈ wi, x = Mark.wen) (ho : ∀ x ∈ wo, x = Mark.wen) {ψ ψ' : Site → List (Fin n)}
    (h0 : ∀ l : Leg, ψ (Sum.inr (End.leg v l)) = [] ∧ ψ (Sum.inr (End.leg v' l)) = [])
    (he : ∀ e, e ∈ Z.starts ∨ e ∈ Z.stops → (∀ l, e ≠ End.leg v l ∧ e ≠ End.leg v' l) →
      ψ' (Sum.inr (End.map id (shiftDown [v, v']) id e)) = ψ (Sum.inr e))
    (hm : ∀ x, ψ' (Sum.inl x) = ψ (Sum.inl x)) :
    (edgeGlue v v' wi wo Z).frameWith ψ' = edgeGlue v v' wi wo (Z.frameWith ψ) := by
  have hw : ∀ w : List Mark, (∀ x ∈ w, x = Mark.wen) →
      (w.map Sum.inl).flatMap (siteWord ψ) = w := fun w hw => by
    conv_rhs => rw [← List.flatMap_singleton' w]
    rw [List.flatMap_map]
    exact List.flatMap_congr fun x hx => by simp [siteWord, hw x hx]
  have hP : edgePre v v' wi wo (Z.frameWith ψ) = (edgePre v v' wi wo Z).frameWith ψ := by
    unfold edgePre frameWith setStrands
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_cons,
      strandSites, List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
      hw wi hi, hw wo ho]
    simp [siteWord, (h0 1).1, (h0 1).2, (h0 2).1, (h0 2).2]
  have hlegs : ∀ ε ∈ edgeLegs v v', ψ (Sum.inr ε) = [] := fun ε h => by
    rw [edgeLegs_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [(h0 2).2, (h0 2).1, (h0 1).2, (h0 1).1]
  have hV : ∀ (x : Diagram σ) (vs : List Bool),
      (x.setVertices vs).frameWith ψ' = (x.frameWith ψ').setVertices vs := fun _ _ => rfl
  unfold edgeGlue
  rw [hV, hP, foldr_fuse_frameWith _ hlegs, frameWith_mapEnds (fun e h => ?_) hm]
  · rfl
  · have hz : (e ∈ Z.starts ∨ e ∈ Z.stops) ∧ e ∉ edgeLegs v v' := by
      rcases h with h | h
      · exact ⟨Or.inl ((hZ.mem_fused wi wo e).1.1 h).1, ((hZ.mem_fused wi wo e).1.1 h).2⟩
      · exact ⟨Or.inr ((hZ.mem_fused wi wo e).2.1 h).1, ((hZ.mem_fused wi wo e).2.1 h).2⟩
    exact he e hz.1 fun l => hZ.ne_leg hz.1 hz.2 l

theorem starts_insertAt_eq (ε : End) (x : Mark) (d : Diagram σ) :
    (insertAt ε x d).starts = d.starts := by
  unfold starts insertAt setStrands
  rw [strands_mk, List.map_map]
  exact List.map_congr_left fun s _ => by
    simp only [Function.comp_apply]
    split_ifs <;> rfl

/-- A mark inserted next to an end keeps a diagram ready for the gluing. -/
theorem EdgeCut.insertAt {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) (ε : End) (x : Mark) :
    EdgeCut v v' (Diagram.insertAt ε x Z) :=
  hZ.congr (starts_insertAt_eq ε x Z) (stops_insertAt ε x Z)

/-- The two new numbers of the vertices that stay are below the new number of vertices. -/
theorem shiftDown_pair_lt {n v v' u : ℕ} (hv : v < n) (hv' : v' < n) (hu : u < n) (hvv : v ≠ v')
    (h : u ≠ v) (h' : u ≠ v') : shiftDown [v, v'] u < n - 2 := by
  rw [shiftDown_pair]
  split_ifs <;> omega

/-- Forgetting chords without marks undoes adding chords to a valid diagram. -/
theorem Valid.compact_setChords_append {D : Diagram σ} (hD : D.Valid) (M : List σ) :
    compact (D.setChords (D.chords ++ M)) = D := by
  have hmem : ∀ c, (Mark.over c ∈ D.marks ↔ c < D.chords.length) ∧
      (Mark.under c ∈ D.marks ↔ c < D.chords.length) := fun c => by
    refine ⟨⟨fun h => hD.chord_lt h rfl, fun h => ?_⟩,
      ⟨fun h => hD.chord_lt h rfl, fun h => ?_⟩⟩ <;>
      refine (List.mem_filter.1 (hD.2.mem_iff.2 (List.mem_flatMap.2
        ⟨c, List.mem_range.2 h, by simp⟩))).1
  unfold compact
  simp only [show (D.setChords (D.chords ++ M)).marks = D.marks from rfl,
    show (D.setChords (D.chords ++ M)).chords = D.chords ++ M from rfl]
  set un := (List.range (D.chords ++ M).length).filter fun c =>
    decide (Mark.over c ∉ D.marks ∧ Mark.under c ∉ D.marks) with hun
  have hun' : ∀ c, c ∈ un ↔ c < (D.chords ++ M).length ∧ D.chords.length ≤ c := fun c => by
    simp [hun, (hmem c).1, (hmem c).2]
  have hsh : ∀ c, c < D.chords.length → shiftDown un c = c := fun c hc => by
    have : un.filter (fun r => r < c) = [] := List.filter_eq_nil_iff.2 fun r hr => by
      have := ((hun' r).1 hr).2
      simp only [decide_eq_true_eq]
      omega
    simp [shiftDown, this]
  have hmk : ∀ x ∈ D.marks, Mark.map (shiftDown un) x = x := fun x hx => by
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact congrArg Mark.over (hsh c ((hmem c).1.1 hx))
    · exact congrArg Mark.under (hsh c ((hmem c).2.1 hx))
    · rfl
  have hcs : ((D.chords ++ M).zipIdx.filter fun a => decide (a.2 ∉ un)).map Prod.fst =
      D.chords := by
    rw [List.zipIdx_append, List.filter_append, List.map_append,
      List.filter_eq_self.2 (show ∀ a ∈ D.chords.zipIdx 0, decide (a.2 ∉ un) = true from
        fun a ha => ?_),
      List.filter_eq_nil_iff.2 fun a ha => ?_, List.map_nil, List.append_nil,
      List.zipIdx_map_fst]
    · obtain ⟨x, i⟩ := a
      obtain ⟨h1, h2, -⟩ := List.mem_zipIdx ha
      simp only [decide_eq_true_eq, Decidable.not_not, hun', List.length_append]
      omega
    · have := List.snd_lt_of_mem_zipIdx ha
      simp only [Nat.add_zero] at this
      simp only [decide_eq_true_eq, hun', not_and, Nat.not_le]
      omega
  rw [hcs]
  have hw : ∀ w ∈ D.words, w.map (Mark.map (shiftDown un)) = w := fun w hw =>
    (List.map_congr_left fun x hx => hmk x (List.mem_flatten.2 ⟨w, hw, hx⟩)).trans (List.map_id' w)
  have hS : (D.strands.map fun s =>
      (s.1, s.2.1.map (Mark.map (shiftDown un)), s.2.2)) = D.strands :=
    (List.map_congr_left fun s hs => by
      rw [hw _ (List.mem_append_left _ (List.mem_map_of_mem hs))]).trans (List.map_id' _)
  have hLo : D.loops.map (fun w => w.map (Mark.map (shiftDown un))) = D.loops :=
    (List.map_congr_left fun w h => hw w (List.mem_append_right _ h)).trans (List.map_id' _)
  unfold mapMarks
  simp only [setStrands, setLoops, setChords, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    hS]
  change Diagram.mk D.ends D.vertices D.caps D.strands
    (D.loops.map fun w => w.map (Mark.map (shiftDown un))) D.chords = D
  rw [hLo]
  rfl

/-- An edge with wens only is doubled by adding chords without marks. -/
theorem doubled_of_wens (v : ℕ) {w : List Mark} (hw : ∀ x ∈ w, x = Mark.wen) (d : Diagram Bool) :
    doubled v w d =
      (d.setChords (d.chords ++ (d.chords ++ (d.chords ++ d.chords))), w, w) := by
  have hn : ∀ c, Mark.over c ∉ w ∧ Mark.under c ∉ w := fun c =>
    ⟨fun h => (by cases hw _ h), fun h => (by cases hw _ h)⟩
  have hf : ∀ x : Mark, unzipMark d.chords (d.vertices.getD v true) w false x = [x] := fun x => by
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl <;> simp [unzipMark, hn]
  have hb : d.bindMarks (unzipMark d.chords (d.vertices.getD v true) w false) = d := by
    rw [show unzipMark d.chords (d.vertices.getD v true) w false = fun x => [x] from funext hf]
    simp [bindMarks, setStrands, setLoops]
  have hww : ∀ o, w.flatMap (unzipMark d.chords (d.vertices.getD v true) w o) = w := fun o => by
    refine (List.flatMap_congr (g := fun x => [x]) fun x hx => ?_).trans (List.flatMap_singleton' w)
    rw [hw x hx]
    rfl
  unfold doubled
  simp only [hb, hww, List.append_assoc]

/-- The unzip of an edge with wens only copies the wens. -/
theorem edgeUnzipFrom_of_wens {d : Diagram Bool} (hd : d.Valid) {v v' : ℕ} {w : List Mark}
    (hw : ∀ x ∈ w, x = Mark.wen)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' d) : edgeUnzipFrom v d = edgeUnzipWith v v' w w d := by
  have hnil : w.filter (fun x => decide (x ≠ Mark.wen)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [hw x hx]
  rw [edgeUnzipFrom_of hs hu, doubled_of_wens v hw, edgeUnzipWith_setChords hs,
    ← chords_edgeUnzipWith v v' w w d]
  exact Valid.compact_setChords_append (D := edgeUnzipWith v v' w w d)
    ⟨HasSkeleton.edgeUnzipWith hd.1 hu w w, (hasChords_edgeUnzipWith hs v'
      (List.Perm.of_eq (by rw [List.filter_append, hnil, List.nil_append]))).2 hd.2⟩ _

end Diagram

end WFoamB
