import Canon.Lemmas.WFoam.RelSpan.Fuse
import Canon.Lemmas.WFoam.RelSpan.SplitSum
import Canon.Lemmas.WFoam.RelSpan.UnzipBasic

/-!
# The unzip of an edge between two vertices, as a gluing

The unzip of the edge from the stem of a vertex `v` to the stem of a vertex `v'`
(`WFoamB.Diagram.edgeUnzipWith`) removes the edge (`WFoamB.Diagram.edgeRest`), adds its two
copies with their words and joins them to the edges at the inner and the outer legs of the two
vertices (`WFoamB.Diagram.edgeGlue`). This file shows how the gluing behaves when the rest of
the diagram is changed: its words changed by a map that respects concatenation, its wens
cancelled, a mark put next to an end away from the two vertices or next to one of their legs,
the types of the vertices changed, the edges permuted. It ends with the unzip of a valid
diagram as a sum over the distributions of the marks of the edge
(`WFoamB.ArrowSpace.opLin_edgeTerms_single`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- The legs at which edges are joined when the edge from the stem of the vertex `v` to the stem
of the vertex `v'` is unzipped, the leg of the last joining first. -/
def edgeLegs (v v' : ℕ) : List End :=
  [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]

/-- The four legs at which edges are joined. -/
theorem edgeLegs_eq (v v' : ℕ) :
    edgeLegs v v' = [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1] :=
  rfl

/-- The diagram `Z` with two more edges: one from the inner leg of the vertex `v` to the inner
leg of the vertex `v'` with the word `wi`, one from the outer leg of `v` to the outer leg of
`v'` with the word `wo`. -/
def edgePre (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) : Diagram σ :=
  Z.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: Z.strands)

/-- The diagram `Z` with two more edges with the words `wi` and `wo`, between the inner legs
and between the outer legs of the vertices `v` and `v'`, joined to the edges of `Z` at these
four legs; the two vertices are removed and the others renumbered. -/
def edgeGlue (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) : Diagram σ :=
  (((edgeLegs v v').foldr fuse (edgePre v v' wi wo Z)).mapEnds
      (End.map id (shiftDown [v, v']) id)).setVertices
    ((Z.vertices.eraseIdx (max v v')).eraseIdx (min v v'))

/-- The diagram without the edge that starts at the stem of the vertex `v`. -/
def edgeRest (v : ℕ) (d : Diagram σ) : Diagram σ :=
  match d.strandFrom (End.leg v 0) with
  | some s => d.setStrands (d.strands.erase s)
  | none => d

/-- The word of the edge that starts at the stem of the vertex `v`. -/
def edgeWord (v : ℕ) (d : Diagram σ) : List Mark :=
  match d.strandFrom (End.leg v 0) with
  | some s => s.2.1
  | none => []

/-- The diagram `Z` is a diagram from which an edge between the stems of the vertices `v` and
`v'` has been removed and in which its two copies can be glued: its edges start at different
ends and stop at different ends, no end is a start and a stop, an edge stops at the inner and at
the outer leg of `v`, an edge starts at the inner and at the outer leg of `v'`, and no edge
starts or stops at the two stems. -/
def EdgeCut (v v' : ℕ) (Z : Diagram σ) : Prop :=
  v ≠ v' ∧ Z.starts.Nodup ∧ Z.stops.Nodup ∧ (∀ e ∈ Z.starts, e ∉ Z.stops) ∧
    End.leg v 1 ∈ Z.stops ∧ End.leg v 2 ∈ Z.stops ∧
    End.leg v' 1 ∈ Z.starts ∧ End.leg v' 2 ∈ Z.starts ∧
    End.leg v 0 ∉ Z.starts ∧ End.leg v 0 ∉ Z.stops ∧
    End.leg v' 0 ∉ Z.starts ∧ End.leg v' 0 ∉ Z.stops

/-! ### The unzip as a gluing -/

/-- The unzip of the edge that starts at the stem of `v` glues its two copies into the rest of
the diagram. -/
theorem edgeUnzipWith_eq_edgeGlue {d : Diagram σ} {v : ℕ}
    (h : (d.strandFrom (End.leg v 0)).isSome) (v' : ℕ) (wi wo : List Mark) :
    edgeUnzipWith v v' wi wo d = edgeGlue v v' wi wo (edgeRest v d) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  rw [edgeUnzipWith_of hs]
  unfold edgeRest edgeGlue edgePre
  rw [hs, edgeLegs_eq]
  rfl

/-- The rest of a diagram with its skeleton in which an edge between two vertices can be
unzipped is ready for the gluing. -/
theorem EdgeCut.of_edgeUnzippable {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) : EdgeCut v v' (edgeRest v d) := by
  obtain ⟨hvv, h1, h2, h1', h2', w, hw, -⟩ := hu
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hw
  have hR : edgeRest v d = d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
    unfold edgeRest
    rw [hw]
  have hst : ∀ e, (e ∈ (edgeRest v d).starts ↔ e ∈ d.starts ∧ e ≠ End.leg v 0) ∧
      (e ∈ (edgeRest v d).stops ↔ e ∈ d.stops ∧ e ≠ End.leg v' 0) := fun e => by
    rw [hR]
    exact mem_erase_ends hd hsm e
  have h0s : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have h0t : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have hne : ∀ (a b : ℕ) {l l' : Leg}, l ≠ l' → End.leg a l ≠ End.leg b l' :=
    fun a b _ _ hl e => hl (leg_inj.1 e).2
  refine ⟨hvv, ?_, ?_, fun e he => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    exact hd.nodup_starts.sublist (List.erase_sublist.map _)
  · rw [hR]
    exact hd.nodup_stops.sublist (List.erase_sublist.map _)
  · exact fun h => hd.not_mem_stops ((hst e).1.1 he).1 ((hst e).2.1 h).1
  · exact (hst _).2.2 ⟨isOut_iff.1 h1, hne v v' (by decide)⟩
  · exact (hst _).2.2 ⟨isOut_iff.1 h2, hne v v' (by decide)⟩
  · exact (hst _).1.2 ⟨strandFrom_isSome_iff.1 h1', hne v' v (by decide)⟩
  · exact (hst _).1.2 ⟨strandFrom_isSome_iff.1 h2', hne v' v (by decide)⟩
  · exact fun h => ((hst _).1.1 h).2 rfl
  · exact fun h => hd.not_mem_stops h0s ((hst _).2.1 h).1
  · exact fun h => hd.not_mem_stops ((hst _).1.1 h).1 h0t
  · exact fun h => ((hst _).2.1 h).2 rfl

/-- Being ready for the gluing depends on the starts and the stops of the edges only. -/
theorem EdgeCut.congr {Z Z' : Diagram σ} {v v' : ℕ} (h : EdgeCut v v' Z)
    (hs : Z'.starts = Z.starts) (ht : Z'.stops = Z.stops) : EdgeCut v v' Z' := by
  unfold EdgeCut at h ⊢
  rw [hs, ht]
  exact h

/-- A change of the edges that keeps their ends keeps a diagram ready for the gluing. -/
theorem EdgeCut.edit {Z : Diagram σ} {v v' : ℕ} (h : EdgeCut v v' Z) {E : Strand → Strand}
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) (φ : List Mark → List Mark) :
    EdgeCut v v' (Z.edit E φ) :=
  h.congr (starts_edit φ hE Z) (stops_edit φ hE Z)

/-- The number of caps of a glued diagram. -/
theorem caps_edgeGlue (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) :
    (edgeGlue v v' wi wo Z).caps = Z.caps := by
  have key : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).caps = X.caps := fun _ _ _ => rfl
  unfold edgeGlue
  rw [key]
  exact (counts_foldr_fuse _ _).2.2

/-- The vertices of a glued diagram. -/
theorem vertices_edgeGlue (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) :
    (edgeGlue v v' wi wo Z).vertices = (Z.vertices.eraseIdx (max v v')).eraseIdx (min v v') :=
  rfl

/-- Joining edges at several ends keeps the chords. -/
theorem chords_foldr_fuse (εs : List End) (d : Diagram σ) :
    (εs.foldr fuse d).chords = d.chords := by
  induction εs with
  | nil => rfl
  | cons ε εs ih => rw [List.foldr_cons, chords_fuse, ih]

/-- Joining edges at several ends keeps the marks, up to their order. -/
theorem marks_foldr_fuse_perm (εs : List End) (d : Diagram σ) :
    (εs.foldr fuse d).marks.Perm d.marks := by
  induction εs with
  | nil => exact List.Perm.refl _
  | cons ε εs ih =>
    rw [List.foldr_cons]
    exact (marks_fuse_perm ε _).trans ih

/-- The chords of a glued diagram. -/
theorem chords_edgeGlue (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) :
    (edgeGlue v v' wi wo Z).chords = Z.chords := by
  have key : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).chords = X.chords := fun _ _ _ => rfl
  unfold edgeGlue
  rw [key]
  exact chords_foldr_fuse _ _

/-- The marks of a glued diagram: those of the two words and those of the diagram. -/
theorem marks_edgeGlue_perm (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) :
    (edgeGlue v v' wi wo Z).marks.Perm (wi ++ (wo ++ Z.marks)) := by
  have key : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).marks = X.marks := fun X f _ => marks_mapEnds' f X
  unfold edgeGlue
  rw [key]
  refine (marks_foldr_fuse_perm _ _).trans (List.Perm.of_eq ?_)
  unfold edgePre marks words setStrands
  simp only [strands_mk, loops_mk, List.map_cons, List.cons_append, List.flatten_cons]

/-- Joining two edges at an end and cancelling the wens gives the same diagram whether or not
the wens are cancelled first. -/
theorem mapWords_cancelWens_fuse (ε : End) (d : Diagram σ) :
    (fuse ε (d.mapWords Mark.cancelWens)).mapWords Mark.cancelWens =
      (fuse ε d).mapWords Mark.cancelWens :=
  edit_fuse_edit (g := fun s => (s.1, Mark.cancelWens s.2.1, s.2.2)) (G := Mark.cancelWens)
    (g' := fun s => (s.1, Mark.cancelWens s.2.1, s.2.2)) (G' := Mark.cancelWens)
    (g'' := fun s => (s.1, Mark.cancelWens s.2.1, s.2.2)) (G'' := Mark.cancelWens)
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ => by simp only [Mark.cancelWens_cancelWens])
    (fun w _ => Mark.cancelWens_cancelWens w)
    (fun x y _ _ _ => by simp only [Mark.cancelWens_append_cancelWens])
    (fun x _ _ => Mark.cancelWens_cancelWens _)

/-- Joining edges at several ends and cancelling the wens gives the same diagram whether or not
the wens are cancelled first. -/
theorem mapWords_cancelWens_foldr_fuse (εs : List End) (d : Diagram σ) :
    (εs.foldr fuse (d.mapWords Mark.cancelWens)).mapWords Mark.cancelWens =
      (εs.foldr fuse d).mapWords Mark.cancelWens := by
  induction εs with
  | nil =>
    exact edit_edit_of (d := d) (g := fun s => (s.1, Mark.cancelWens s.2.1, s.2.2))
      (G := Mark.cancelWens) (g' := fun s => (s.1, Mark.cancelWens s.2.1, s.2.2))
      (G' := Mark.cancelWens) (g'' := fun s => (s.1, Mark.cancelWens s.2.1, s.2.2))
      (G'' := Mark.cancelWens) (fun s _ => by simp only [Mark.cancelWens_cancelWens])
      (fun w _ => Mark.cancelWens_cancelWens w)
  | cons ε εs ih =>
    rw [List.foldr_cons, List.foldr_cons, ← mapWords_cancelWens_fuse, ih,
      mapWords_cancelWens_fuse]

/-- The glued diagram with its wens cancelled is obtained from the words and the diagram with
their wens cancelled. -/
theorem mapWords_cancelWens_edgeGlue (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) :
    (edgeGlue v v' wi wo Z).mapWords Mark.cancelWens =
      (edgeGlue v v' (Mark.cancelWens wi) (Mark.cancelWens wo)
        (Z.mapWords Mark.cancelWens)).mapWords Mark.cancelWens := by
  have h : edgePre v v' (Mark.cancelWens wi) (Mark.cancelWens wo)
      (Z.mapWords Mark.cancelWens) = (edgePre v v' wi wo Z).mapWords Mark.cancelWens := rfl
  have hc : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).mapWords Mark.cancelWens =
        ((X.mapWords Mark.cancelWens).mapEnds f).setVertices vs := fun X f vs => by
    rw [← mapWords_mapEnds]
    rfl
  unfold edgeGlue
  rw [hc, hc, h, mapWords_cancelWens_foldr_fuse]
  rfl

/-! ### The gluing and the rest of the diagram -/

/-- In a diagram that is ready for the gluing, with the two copies of the edge added, the edges
start at different ends and stop at different ends, the four legs of the joinings are different,
and at each of them an edge starts and an edge stops. -/
theorem EdgeCut.pre {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) (wi wo : List Mark) :
    (edgePre v v' wi wo Z).starts.Nodup ∧ (edgePre v v' wi wo Z).stops.Nodup ∧
      (edgeLegs v v').Nodup ∧ ∀ e ∈ edgeLegs v v',
        e ∈ (edgePre v v' wi wo Z).starts ∧ e ∈ (edgePre v v' wi wo Z).stops := by
  obtain ⟨hvv, hs, ht, hst, a1, a2, b1, b2, -, -, -, -⟩ := hZ
  have hS : (edgePre v v' wi wo Z).starts = End.leg v 1 :: End.leg v 2 :: Z.starts := rfl
  have hT : (edgePre v v' wi wo Z).stops = End.leg v' 1 :: End.leg v' 2 :: Z.stops := rfl
  have hne : ∀ a : ℕ, End.leg a 1 ≠ End.leg a 2 := fun a e => absurd (leg_inj.1 e).2 (by decide)
  rw [hS, hT, edgeLegs_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.nodup_cons.2 ⟨fun h => (List.mem_cons.1 h).elim (hne v) fun h' => hst _ h' a1,
      List.nodup_cons.2 ⟨fun h' => hst _ h' a2, hs⟩⟩
  · exact List.nodup_cons.2 ⟨fun h => (List.mem_cons.1 h).elim (hne v') fun h' => hst _ b1 h',
      List.nodup_cons.2 ⟨fun h' => hst _ b2 h', ht⟩⟩
  · simp [leg_inj, hvv, Ne.symm hvv]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b2),
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a2)⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b1), List.mem_cons_self⟩
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a1)⟩

/-- Joining edges at several ends does not look at the types of the vertices. -/
theorem foldr_fuse_setVertices (εs : List End) (vs : List Bool) (d : Diagram σ) :
    εs.foldr fuse (d.setVertices vs) = (εs.foldr fuse d).setVertices vs := by
  induction εs with
  | nil => rfl
  | cons ε εs ih => rw [List.foldr_cons, List.foldr_cons, ih, fuse_setVertices]

/-- The gluing of two diagrams that are equal as diagrams on a skeleton gives diagrams that are
equal as diagrams on a skeleton. -/
theorem Same.edgeGlue {Z Z' : Diagram σ} (h : Same Z Z') {v v' : ℕ} (hZ : EdgeCut v v' Z)
    (wi wo : List Mark) : Same (edgeGlue v v' wi wo Z) (edgeGlue v v' wi wo Z') := by
  obtain ⟨hs, ht, -, -⟩ := hZ.pre wi wo
  have hP : Same (edgePre v v' wi wo Z) (edgePre v v' wi wo Z') :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2.1.cons _).cons _, h.2.2.2.2.2⟩
  have hF := (hP.foldr_fuse hs ht (edgeLegs v v')).mapEnds (End.map id (shiftDown [v, v']) id)
  unfold Diagram.edgeGlue
  rw [h.2.1]
  exact Diagram.Same.setVertices _ hF

/-- The gluing commutes with the change of the types of the vertices. -/
theorem edgeGlue_setVertices (v v' : ℕ) (wi wo : List Mark) (Z : Diagram σ) (vs : List Bool) :
    edgeGlue v v' wi wo (Z.setVertices vs) =
      (edgeGlue v v' wi wo Z).setVertices ((vs.eraseIdx (max v v')).eraseIdx (min v v')) := by
  have h : edgePre v v' wi wo (Z.setVertices vs) = (edgePre v v' wi wo Z).setVertices vs := rfl
  have key : ∀ (X : Diagram σ) (f : End → End) (a b c : List Bool),
      ((X.setVertices a).mapEnds f).setVertices c =
        ((X.mapEnds f).setVertices b).setVertices c := fun _ _ _ _ _ => rfl
  unfold edgeGlue
  rw [h, foldr_fuse_setVertices]
  exact key _ _ _ _ _

/-- After the joinings, the edges start at the starts of the edges of `Z` that are none of the
four legs, and stop at the stops of the edges of `Z` that are none of the four legs. -/
theorem EdgeCut.mem_fused {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) (wi wo : List Mark)
    (e : End) :
    (e ∈ ((edgeLegs v v').foldr fuse (edgePre v v' wi wo Z)).starts ↔
        e ∈ Z.starts ∧ e ∉ edgeLegs v v') ∧
      (e ∈ ((edgeLegs v v').foldr fuse (edgePre v v' wi wo Z)).stops ↔
        e ∈ Z.stops ∧ e ∉ edgeLegs v v') := by
  obtain ⟨hs, ht, hn, hm⟩ := hZ.pre wi wo
  have h := mem_foldr_fuse hn hs ht hm e
  have hS : (edgePre v v' wi wo Z).starts = End.leg v 1 :: End.leg v 2 :: Z.starts := rfl
  have hT : (edgePre v v' wi wo Z).stops = End.leg v' 1 :: End.leg v' 2 :: Z.stops := rfl
  rw [h.1, h.2, hS, hT, edgeLegs_eq]
  clear h hS hT hm hn hs ht
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- An end of an edge of a diagram that is ready for the gluing, other than the four legs of
the joinings, is not a leg of one of the two vertices. -/
theorem EdgeCut.ne_leg {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {e : End}
    (he : e ∈ Z.starts ∨ e ∈ Z.stops) (hl : e ∉ edgeLegs v v') (l : Leg) :
    e ≠ End.leg v l ∧ e ≠ End.leg v' l := by
  obtain ⟨-, -, -, -, -, -, -, -, c1, c2, c3, c4⟩ := hZ
  rw [edgeLegs_eq] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  have h0 : l = 0 ∨ l = 1 ∨ l = 2 := by
    revert l
    decide
  rcases h0 with rfl | rfl | rfl
  · exact ⟨fun h => he.elim (fun h' => c1 (h ▸ h')) fun h' => c2 (h ▸ h'),
      fun h => he.elim (fun h' => c3 (h ▸ h')) fun h' => c4 (h ▸ h')⟩
  · exact ⟨hl.2.2.2, hl.2.2.1⟩
  · exact ⟨hl.2.1, hl.1⟩

/-- An end that is not a leg of one of the two vertices is none of the four legs of the
joinings. -/
theorem not_mem_edgeLegs {v v' : ℕ} {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) : ε ∉ edgeLegs v v' := by
  rw [edgeLegs_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(hε 2).2, (hε 2).1, (hε 1).2, (hε 1).1⟩

/-- The renumbering of the vertices after the removal of two of them is injective on the ends
that are not legs of these two vertices. -/
theorem map_shiftDown_pair_inj {v v' : ℕ} (hvv : v ≠ v') {e e' : End}
    (he : ∀ l : Leg, e ≠ End.leg v l ∧ e ≠ End.leg v' l)
    (he' : ∀ l : Leg, e' ≠ End.leg v l ∧ e' ≠ End.leg v' l)
    (h : End.map id (shiftDown [v, v']) id e = End.map id (shiftDown [v, v']) id e') :
    e = e' := by
  rcases e with i | ⟨u, l⟩ | c <;> rcases e' with i' | ⟨u', l'⟩ | c'
  all_goals simp only [End.map] at h
  · exact h
  · cases h
  · cases h
  · cases h
  · have h1 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
    have hu : u ≠ v := fun e => (he l).1 (by rw [e]; rfl)
    have hu' : u ≠ v' := fun e => (he l).2 (by rw [e]; rfl)
    have hw : u' ≠ v := fun e => (he' l').1 (by rw [e]; rfl)
    have hw' : u' ≠ v' := fun e => (he' l').2 (by rw [e]; rfl)
    rw [ArrowFlow.shiftDown_pair_inj hvv h1.1 hu hu' hw hw', h1.2]
  · cases h
  · cases h
  · cases h
  · exact h

/-- The starts and the stops of the edges of a glued diagram, among the renumbered ends that
are not legs of the two vertices: those of the diagram. -/
theorem EdgeCut.mem_edgeGlue {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (wi wo : List Mark) :
    (End.map id (shiftDown [v, v']) id ε ∈ (edgeGlue v v' wi wo Z).starts ↔ ε ∈ Z.starts) ∧
      (End.map id (shiftDown [v, v']) id ε ∈ (edgeGlue v v' wi wo Z).stops ↔ ε ∈ Z.stops) := by
  have hS : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).starts = X.starts.map f := fun X f _ => starts_mapEnds f X
  have hT : ∀ (X : Diagram σ) (f : End → End) (vs : List Bool),
      ((X.mapEnds f).setVertices vs).stops = X.stops.map f := fun X f _ => stops_mapEnds f X
  unfold edgeGlue
  rw [hS, hT]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    have h' := (hZ.mem_fused wi wo t).1.1 ht
    rw [← map_shiftDown_pair_inj hZ.1 (hZ.ne_leg (Or.inl h'.1) h'.2) hε e]
    exact h'.1
  · exact List.mem_map_of_mem ((hZ.mem_fused wi wo ε).1.2 ⟨h, not_mem_edgeLegs hε⟩)
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    have h' := (hZ.mem_fused wi wo t).2.1 ht
    rw [← map_shiftDown_pair_inj hZ.1 (hZ.ne_leg (Or.inr h'.1) h'.2) hε e]
    exact h'.1
  · exact List.mem_map_of_mem ((hZ.mem_fused wi wo ε).2.2 ⟨h, not_mem_edgeLegs hε⟩)

/-- Renaming the ends commutes with putting a mark first on the edges that start at an end,
when no other start of an edge is renamed like this end. -/
theorem mapEnds_prependAt {f : End → End} {ε : End} {d : Diagram σ}
    (hf : ∀ e ∈ d.starts, f e = f ε → e = ε) (x : Mark) :
    (prependAt ε x d).mapEnds f = prependAt (f ε) x (d.mapEnds f) := by
  unfold prependAt mapEnds
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  by_cases h1 : s.1 = ε
  · rw [if_pos h1, if_pos (congrArg f h1)]
  · rw [if_neg h1, if_neg fun e => h1 (hf _ (List.mem_map.2 ⟨s, hs, rfl⟩) e)]

/-- Renaming the ends commutes with putting a mark last on the edges that stop at an end, when
no other stop of an edge is renamed like this end. -/
theorem mapEnds_appendAt {f : End → End} {ε : End} {d : Diagram σ}
    (hf : ∀ e ∈ d.stops, f e = f ε → e = ε) (x : Mark) :
    (appendAt ε x d).mapEnds f = appendAt (f ε) x (d.mapEnds f) := by
  unfold appendAt mapEnds
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  by_cases h1 : s.2.2 = ε
  · rw [if_pos h1, if_pos (congrArg f h1)]
  · rw [if_neg h1, if_neg fun e => h1 (hf _ (List.mem_map.2 ⟨s, hs, rfl⟩) e)]

/-- Adding the two copies of the edge commutes with putting a mark first on the edges that
start at an end other than the inner and the outer leg of the first vertex. -/
theorem edgePre_prependAt {v v' : ℕ} {ε : End} (h1 : ε ≠ End.leg v 1) (h2 : ε ≠ End.leg v 2)
    (x : Mark) (wi wo : List Mark) (Z : Diagram σ) :
    edgePre v v' wi wo (prependAt ε x Z) = prependAt ε x (edgePre v v' wi wo Z) := by
  unfold edgePre prependAt
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_cons]
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2)]

/-- Adding the two copies of the edge commutes with putting a mark last on the edges that
stop at an end other than the inner and the outer leg of the second vertex. -/
theorem edgePre_appendAt {v v' : ℕ} {ε : End} (h1 : ε ≠ End.leg v' 1) (h2 : ε ≠ End.leg v' 2)
    (x : Mark) (wi wo : List Mark) (Z : Diagram σ) :
    edgePre v v' wi wo (appendAt ε x Z) = appendAt ε x (edgePre v v' wi wo Z) := by
  unfold edgePre appendAt
  simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
    List.map_cons]
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2)]

/-- The gluing commutes with putting a mark first on the edges that start at an end that is
not a leg of one of the two vertices. -/
theorem edgeGlue_prependAt {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (m : Mark) (wi wo : List Mark) :
    edgeGlue v v' wi wo (prependAt ε m Z) =
      prependAt (End.map id (shiftDown [v, v']) id ε) m (edgeGlue v v' wi wo Z) := by
  have key : ∀ (X : Diagram σ) (e : End) (vs : List Bool),
      (prependAt e m X).setVertices vs = prependAt e m (X.setVertices vs) := fun _ _ _ => rfl
  unfold edgeGlue
  rw [edgePre_prependAt (hε 1).1 (hε 2).1, foldr_fuse_prependAt (not_mem_edgeLegs hε),
    mapEnds_prependAt fun e he h => ?_]
  · exact key _ _ _
  · have h' := (hZ.mem_fused wi wo e).1.1 he
    exact map_shiftDown_pair_inj hZ.1 (hZ.ne_leg (Or.inl h'.1) h'.2) hε h

/-- The gluing commutes with putting a mark last on the edges that stop at an end that is not
a leg of one of the two vertices. -/
theorem edgeGlue_appendAt {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (m : Mark) (wi wo : List Mark) :
    edgeGlue v v' wi wo (appendAt ε m Z) =
      appendAt (End.map id (shiftDown [v, v']) id ε) m (edgeGlue v v' wi wo Z) := by
  have key : ∀ (X : Diagram σ) (e : End) (vs : List Bool),
      (appendAt e m X).setVertices vs = appendAt e m (X.setVertices vs) := fun _ _ _ => rfl
  unfold edgeGlue
  rw [edgePre_appendAt (hε 1).2 (hε 2).2, foldr_fuse_appendAt (not_mem_edgeLegs hε),
    mapEnds_appendAt fun e he h => ?_]
  · exact key _ _ _
  · have h' := (hZ.mem_fused wi wo e).2.1 he
    exact map_shiftDown_pair_inj hZ.1 (hZ.ne_leg (Or.inr h'.1) h'.2) hε h

/-- The gluing commutes with putting a mark next to an end of an edge that is not a leg of one
of the two vertices; the end is renumbered with the vertices. -/
theorem edgeGlue_insertAt {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (hm : ε ∈ Z.starts ∨ ε ∈ Z.stops)
    (m : Mark) (wi wo : List Mark) :
    edgeGlue v v' wi wo (insertAt ε m Z) =
      insertAt (End.map id (shiftDown [v, v']) id ε) m (edgeGlue v v' wi wo Z) := by
  have hst := hZ.2.2.2.1
  rcases hm with hm | hm
  · have h1 : ε ∉ Z.stops := hst ε hm
    rw [insertAt_eq_prependAt h1, edgeGlue_prependAt hZ hε,
      insertAt_eq_prependAt fun h => h1 ((hZ.mem_edgeGlue hε wi wo).2.1 h)]
  · have h1 : ε ∉ Z.starts := fun h => hst ε h hm
    rw [insertAt_eq_appendAt h1, edgeGlue_appendAt hZ hε,
      insertAt_eq_appendAt fun h => h1 ((hZ.mem_edgeGlue hε wi wo).1.1 h)]

/-- The direction of an end that is not a leg of one of the two vertices, in the glued
diagram. -/
theorem isOut_edgeGlue {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (wi wo : List Mark) :
    (edgeGlue v v' wi wo Z).isOut (End.map id (shiftDown [v, v']) id ε) = Z.isOut ε := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  exact (hZ.mem_edgeGlue hε wi wo).2

/-- An end of an edge that is not a leg of one of the two vertices is, renumbered, an end of
an edge of the glued diagram. -/
theorem mem_strandEnds_edgeGlue {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z) {ε : End}
    (hε : ∀ l : Leg, ε ≠ End.leg v l ∧ ε ≠ End.leg v' l) (hm : ε ∈ Z.starts ∨ ε ∈ Z.stops)
    (wi wo : List Mark) :
    End.map id (shiftDown [v, v']) id ε ∈ (edgeGlue v v' wi wo Z).strandEnds :=
  hm.elim (fun h => mem_strandEnds_of_mem_starts ((hZ.mem_edgeGlue hε wi wo).1.2 h))
    fun h => mem_strandEnds_of_mem_stops ((hZ.mem_edgeGlue hε wi wo).2.2 h)

/-- A change of the edges that start at an end changes nothing when no edge starts there. -/
theorem map_if_start_eq_self {d : Diagram σ} {ε : End} (h : ε ∉ d.starts)
    (g : Strand → Strand) : (d.strands.map fun s => if s.1 = ε then g s else s) = d.strands :=
  (List.map_congr_left (g := fun s => s) fun s hs =>
    if_neg fun e => h (List.mem_map.2 ⟨s, hs, e⟩)).trans (List.map_id' _)

/-- A change of the edges that stop at an end changes nothing when no edge stops there. -/
theorem map_if_stop_eq_self {d : Diagram σ} {ε : End} (h : ε ∉ d.stops)
    (g : Strand → Strand) : (d.strands.map fun s => if s.2.2 = ε then g s else s) = d.strands :=
  (List.map_congr_left (g := fun s => s) fun s hs =>
    if_neg fun e => h (List.mem_map.2 ⟨s, hs, e⟩)).trans (List.map_id' _)

/-- Two gluings are equal as diagrams on a skeleton when, before the joinings, one has a mark
last on the edge that stops at one of the four legs and the other has it first on the edge that
starts there. -/
theorem same_edgeGlue_of_edgePre {Z Z₁ Z₂ : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z)
    {ε : End} (hε : ε ∈ edgeLegs v v') (m : Mark) {wi wo wi₁ wo₁ wi₂ wo₂ : List Mark}
    (h₁ : edgePre v v' wi₁ wo₁ Z₁ = appendAt ε m (edgePre v v' wi wo Z))
    (h₂ : edgePre v v' wi₂ wo₂ Z₂ = prependAt ε m (edgePre v v' wi wo Z))
    (hv₁ : Z₁.vertices = Z.vertices) (hv₂ : Z₂.vertices = Z.vertices) :
    Same (edgeGlue v v' wi₁ wo₁ Z₁) (edgeGlue v v' wi₂ wo₂ Z₂) := by
  obtain ⟨hs, ht, hn, hm⟩ := hZ.pre wi wo
  have hF := (same_foldr_fuse_appendAt_prependAt hn hε m hs ht hm).mapEnds
    (End.map id (shiftDown [v, v']) id)
  unfold edgeGlue
  rw [h₁, h₂, hv₁, hv₂]
  exact Diagram.Same.setVertices _ hF

/-- A mark next to the inner leg of the first vertex goes to the start of the inner copy. -/
theorem same_edgeGlue_insertAt_inner {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z)
    (m : Mark) (wi wo : List Mark) :
    Same (edgeGlue v v' wi wo (insertAt (End.leg v 1) m Z)) (edgeGlue v v' (m :: wi) wo Z) := by
  obtain ⟨hvv, -, -, hst, a1, -, -, -, -, -, -, -⟩ := id hZ
  have hn : End.leg v 1 ∉ Z.starts := fun h => hst _ h a1
  refine same_edgeGlue_of_edgePre hZ (ε := End.leg v 1) (wi := wi) (wo := wo)
    (by rw [edgeLegs_eq]; simp) m ?_ ?_ rfl rfl
  · rw [insertAt_eq_appendAt hn]
    exact edgePre_appendAt (fun e => hvv (leg_inj.1 e).1) (fun e => hvv (leg_inj.1 e).1) m wi wo Z
  · unfold edgePre prependAt
    simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
      List.map_cons]
    rw [if_true, if_neg (fun e => absurd (leg_inj.1 e).2 (by decide)), map_if_start_eq_self hn]

/-- A mark next to the outer leg of the first vertex goes to the start of the outer copy. -/
theorem same_edgeGlue_insertAt_outer {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z)
    (m : Mark) (wi wo : List Mark) :
    Same (edgeGlue v v' wi wo (insertAt (End.leg v 2) m Z)) (edgeGlue v v' wi (m :: wo) Z) := by
  obtain ⟨hvv, -, -, hst, -, a2, -, -, -, -, -, -⟩ := id hZ
  have hn : End.leg v 2 ∉ Z.starts := fun h => hst _ h a2
  refine same_edgeGlue_of_edgePre hZ (ε := End.leg v 2) (wi := wi) (wo := wo)
    (by rw [edgeLegs_eq]; simp) m ?_ ?_ rfl rfl
  · rw [insertAt_eq_appendAt hn]
    exact edgePre_appendAt (fun e => hvv (leg_inj.1 e).1) (fun e => hvv (leg_inj.1 e).1) m wi wo Z
  · unfold edgePre prependAt
    simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
      List.map_cons]
    rw [if_true, if_neg (fun e => absurd (leg_inj.1 e).2 (by decide)), map_if_start_eq_self hn]

/-- A mark next to the inner leg of the second vertex goes to the end of the inner copy. -/
theorem same_edgeGlue_insertAt_inner' {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z)
    (m : Mark) (wi wo : List Mark) :
    Same (edgeGlue v v' (wi ++ [m]) wo Z) (edgeGlue v v' wi wo (insertAt (End.leg v' 1) m Z)) := by
  obtain ⟨hvv, -, -, hst, -, -, b1, -, -, -, -, -⟩ := id hZ
  have hn : End.leg v' 1 ∉ Z.stops := hst _ b1
  refine same_edgeGlue_of_edgePre hZ (ε := End.leg v' 1) (wi := wi) (wo := wo)
    (by rw [edgeLegs_eq]; simp) m ?_ ?_ rfl rfl
  · unfold edgePre appendAt
    simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
      List.map_cons]
    rw [if_true, if_neg (fun e => absurd (leg_inj.1 e).2 (by decide)), map_if_stop_eq_self hn]
  · rw [insertAt_eq_prependAt hn]
    exact edgePre_prependAt (fun e => hvv (leg_inj.1 e).1.symm)
      (fun e => hvv (leg_inj.1 e).1.symm) m wi wo Z

/-- A mark next to the outer leg of the second vertex goes to the end of the outer copy. -/
theorem same_edgeGlue_insertAt_outer' {Z : Diagram σ} {v v' : ℕ} (hZ : EdgeCut v v' Z)
    (m : Mark) (wi wo : List Mark) :
    Same (edgeGlue v v' wi (wo ++ [m]) Z) (edgeGlue v v' wi wo (insertAt (End.leg v' 2) m Z)) := by
  obtain ⟨hvv, -, -, hst, -, -, -, b2, -, -, -, -⟩ := id hZ
  have hn : End.leg v' 2 ∉ Z.stops := hst _ b2
  refine same_edgeGlue_of_edgePre hZ (ε := End.leg v' 2) (wi := wi) (wo := wo)
    (by rw [edgeLegs_eq]; simp) m ?_ ?_ rfl rfl
  · unfold edgePre appendAt
    simp only [setStrands, strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk,
      List.map_cons]
    rw [if_true, if_neg (fun e => absurd (leg_inj.1 e).2 (by decide)), map_if_stop_eq_self hn]
  · rw [insertAt_eq_prependAt hn]
    exact edgePre_prependAt (fun e => hvv (leg_inj.1 e).1.symm)
      (fun e => hvv (leg_inj.1 e).1.symm) m wi wo Z

/-! ### The rest and the word of the edge after a change of the diagram -/

/-- The rest of a diagram whose edges are changed by a map that keeps their ends. -/
theorem edgeRest_edit {E : Strand → Strand} (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2)
    (φ : List Mark → List Mark) (v : ℕ) (d : Diagram σ) :
    edgeRest v (d.edit E φ) = (edgeRest v d).edit E φ := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    have hs' : (d.edit E φ).strandFrom (End.leg v 0) = none := by
      rw [strandFrom_edit φ hE, hs]
      rfl
    unfold edgeRest
    rw [hs, hs']
  | some s =>
    have hs' : (d.edit E φ).strandFrom (End.leg v 0) = some (E s) := by
      rw [strandFrom_edit φ hE, hs]
      rfl
    have hf : d.strands.find? (fun b => (fun t : Strand => decide (t.1 = End.leg v 0)) (E b)) =
        some s := by
      rw [← hs]
      unfold strandFrom
      congr 1
      funext b
      simp only [(hE b).1]
    have ex := map_erase_of_find? E (fun t : Strand => decide (t.1 = End.leg v 0)) d.strands s hf
    unfold edgeRest
    rw [hs, hs']
    simp only []
    unfold edit setStrands
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    rw [ex]

/-- The rest of a diagram whose words are changed. -/
theorem edgeRest_reword {τ : Type} (φ : List Mark → List Mark) (cs : List τ) (v : ℕ)
    (d : Diagram σ) : edgeRest v (d.reword φ cs) = (edgeRest v d).reword φ cs := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    have hs' : (d.reword φ cs).strandFrom (End.leg v 0) = none := by
      rw [strandFrom_reword, hs]
      rfl
    unfold edgeRest
    rw [hs, hs']
  | some s =>
    have hs' : (d.reword φ cs).strandFrom (End.leg v 0) = some (s.1, φ s.2.1, s.2.2) := by
      rw [strandFrom_reword, hs]
      rfl
    have ex : ((d.strands.erase s).map fun t : Strand => (t.1, φ t.2.1, t.2.2)) =
        (d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).erase (s.1, φ s.2.1, s.2.2) :=
      map_erase_of_find? (fun t : Strand => (t.1, φ t.2.1, t.2.2))
        (fun t : Strand => decide (t.1 = End.leg v 0)) d.strands s hs
    unfold edgeRest
    rw [hs, hs']
    simp only []
    unfold reword setStrands
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    rw [ex]

/-- The word of the edge of a diagram whose words are changed by a map that keeps the empty
word. -/
theorem edgeWord_reword {τ : Type} {φ : List Mark → List Mark} (h : φ [] = []) (cs : List τ)
    (v : ℕ) (d : Diagram σ) : edgeWord v (d.reword φ cs) = φ (edgeWord v d) := by
  unfold edgeWord
  rw [strandFrom_reword]
  cases d.strandFrom (End.leg v 0) with
  | none => exact h.symm
  | some s => rfl

/-- The rest of a diagram with a mark put next to an end. -/
theorem edgeRest_insertAt (ε : End) (m : Mark) (v : ℕ) (d : Diagram σ) :
    edgeRest v (insertAt ε m d) = insertAt ε m (edgeRest v d) := by
  rw [insertAt_eq_edit, insertAt_eq_edit]
  exact edgeRest_edit (insertStrand_ends ε m) id v d

/-- Putting a mark next to an end at which no edge starts or stops changes nothing. -/
theorem insertAt_eq_self {ε : End} {d : Diagram σ} (h1 : ε ∉ d.starts) (h2 : ε ∉ d.stops)
    (m : Mark) : insertAt ε m d = d := by
  rw [insertAt_eq_prependAt h2]
  unfold prependAt
  rw [map_if_start_eq_self h1]
  rfl

/-- The rest of a diagram with a mark put next to an end other than the ends of the edge. -/
theorem edgeRest_insertAt_of_ne {d : Diagram σ} {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) {ε : End}
    (h0 : ε ≠ End.leg v 0) (h0' : ε ≠ End.leg v' 0) (m : Mark) :
    edgeRest v (insertAt ε m d) = insertAt ε m (edgeRest v d) ∧
      edgeWord v (insertAt ε m d) = edgeWord v d := by
  refine ⟨edgeRest_insertAt ε m v d, ?_⟩
  unfold edgeWord
  rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends ε m), hs]
  unfold insertStrand
  simp only [Option.map_some]
  rw [if_neg (Ne.symm h0), if_neg (Ne.symm h0')]

/-- The rest of a diagram with a mark put at the start of the edge, and the word of the edge. -/
theorem edgeRest_insertAt_stem {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) (m : Mark) :
    edgeRest v (insertAt (End.leg v 0) m d) = edgeRest v d ∧
      edgeWord v (insertAt (End.leg v 0) m d) = m :: edgeWord v d := by
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hR : edgeRest v d = d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
    unfold edgeRest
    rw [hs]
  have h0s : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  constructor
  · rw [edgeRest_insertAt]
    refine insertAt_eq_self (fun h => ?_) (fun h => ?_) m
    · rw [hR] at h
      exact ((mem_erase_ends hd hsm _).1.1 h).2 rfl
    · rw [hR] at h
      exact hd.not_mem_stops h0s ((mem_erase_ends hd hsm _).2.1 h).1
  · unfold edgeWord
    rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ m), hs]
    unfold insertStrand
    simp only [Option.map_some]
    rw [if_true]

/-- The rest of a diagram with a mark put at the end of the edge, and the word of the edge. -/
theorem edgeRest_insertAt_stem' {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0)) (m : Mark) :
    edgeRest v (insertAt (End.leg v' 0) m d) = edgeRest v d ∧
      edgeWord v (insertAt (End.leg v' 0) m d) = edgeWord v d ++ [m] := by
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hR : edgeRest v d = d.setStrands (d.strands.erase (End.leg v 0, w, End.leg v' 0)) := by
    unfold edgeRest
    rw [hs]
  have h0s : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have h0t : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have hne : End.leg v 0 ≠ End.leg v' 0 := fun e => hd.not_mem_stops h0s (e ▸ h0t)
  constructor
  · rw [edgeRest_insertAt]
    refine insertAt_eq_self (fun h => ?_) (fun h => ?_) m
    · rw [hR] at h
      exact hd.not_mem_stops ((mem_erase_ends hd hsm _).1.1 h).1 h0t
    · rw [hR] at h
      exact ((mem_erase_ends hd hsm _).2.1 h).2 rfl
  · unfold edgeWord
    rw [insertAt_eq_edit, strandFrom_edit id (insertStrand_ends _ m), hs]
    unfold insertStrand
    simp only [Option.map_some]
    rw [if_neg hne, if_true]

/-- Two diagrams with their skeleta that are equal as diagrams on a skeleton have the same word
on the edge that starts at a stem and rests that are equal as diagrams on a skeleton. -/
theorem Same.edgeRest {d d' : Diagram σ} (h : Same d d') (hd : d.HasSkeleton) (v : ℕ) :
    Same (edgeRest v d) (edgeRest v d') ∧ edgeWord v d' = edgeWord v d := by
  have hf : d.strandFrom (End.leg v 0) = d'.strandFrom (End.leg v 0) :=
    find?_eq_of_perm h.2.2.2.2.1.symm fun a ha b hb pa pb =>
      List.inj_on_of_nodup_map hd.nodup_starts ha hb
        ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)
  unfold Diagram.edgeRest edgeWord
  rw [← hf]
  cases d.strandFrom (End.leg v 0) with
  | none => exact ⟨h, rfl⟩
  | some s =>
    exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.erase s, h.2.2.2.2.2⟩, rfl⟩

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The unzip of an edge between two vertices returns unchanged a valid diagram in which the
edge cannot be unzipped. -/
theorem opLin_edgeTerms_single_of_not {d : Diagram Unit} (hd : d.Valid) {v v' : ℕ}
    (h : ¬EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1) = Finsupp.single d 1 := by
  refine opLin_eq_self_of_forall K fun e he => ?_
  have he' := Finset.mem_singleton.1 (Finsupp.support_single_subset he)
  subst he'
  exact ⟨hd, ArrowOp.edgeTerms_of_not_unzippable h⟩

/-- The glued diagrams of the unzip of an edge of a valid diagram are valid: the two words
carry together the arrow ends of the word of the edge. -/
theorem valid_edgeGlue {d : Diagram Unit} (hd : d.Valid) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) {wi wo : List Mark}
    (hp : ((wi ++ wo).filter fun x => x ≠ Mark.wen).Perm
      ((edgeWord v d).filter fun x => x ≠ Mark.wen)) :
    (edgeGlue v v' wi wo (edgeRest v d)).Valid := by
  obtain ⟨-, -, -, -, -, w, hw, -⟩ := id hu
  have hsome : (d.strandFrom (End.leg v 0)).isSome := by
    rw [hw]
    rfl
  have hword : edgeWord v d = w := by
    unfold edgeWord
    rw [hw]
  rw [hword] at hp
  rw [← edgeUnzipWith_eq_edgeGlue hsome]
  exact (valid_iff _).2 ⟨HasSkeleton.edgeUnzipWith hd.1 hu wi wo,
    (hasChords_edgeUnzipWith hw v' hp).2 hd.2⟩

/-- The unzip of an edge between two vertices of a valid diagram in which the edge can be
unzipped: the sum of the glued diagrams over the distributions of the marks of the edge between
its two copies. -/
theorem opLin_edgeTerms_single {d : Diagram Unit} (hd : d.Valid) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1) =
      ArrowOp.splitSum (fun a b => Finsupp.single (edgeGlue v v' a b (edgeRest v d)) (1 : K))
        (edgeWord v d) := by
  obtain ⟨-, -, -, -, -, w, hw, -⟩ := id hu
  have hsome : (d.strandFrom (End.leg v 0)).isSome := by
    rw [hw]
    rfl
  have hword : edgeWord v d = w := by
    unfold edgeWord
    rw [hw]
  rw [opLin_single_of_valid K hd (fun t ht => ArrowOp.valid_of_mem_edgeTerms hd v v' ht),
    one_smul, ArrowOp.edgeTerms_of_unzippable hw hu, hword]
  unfold ArrowRel.formalSum ArrowOp.splitSum
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp [edgeUnzipWith_eq_edgeGlue hsome]

end ArrowSpace

end WFoamB
