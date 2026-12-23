import Canon.Lemmas.WFoam.ChordRel.Stable
import Canon.Lemmas.WFoam.ChordHomogeneous
import Canon.WFoam.SKTGStructure

/-!
# Chord diagrams and the skeleta of signed knotted trivalent graphs

The chord diagrams that an operation makes of chord diagrams lie on the skeleton that the
operation makes of their skeleta (`WFoamB.ChordRel.skeleton_of_mem_chordUnary`,
`WFoamB.ChordRel.quot_skeleton_glue`), the operations that apply to two skeleta fit all their
chord diagrams (`WFoamB.ChordRel.fits_of_applies`), and every skeleton of a knotted graph is
the skeleton of a chord diagram (`WFoamB.ChordRel.exists_on_kind`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ChordSpace

/-- The skeleton of a chord diagram is a graph. -/
theorem isGraph_skeleton {d : Diagram Unit} (hd : IsChordDiagram d) :
    IsGraph (d.skeleton : Diagram Unit) :=
  SKTG.isGraph_skeleton hd.1

/-- The class of the skeleton of a term of an operation with one input. -/
theorem quot_skeleton_chordUnary (i : Op₁) {d : Diagram Unit} (hd : IsChordDiagram d)
    {t : ℤ × Diagram Unit} (ht : t ∈ chordUnary i d) :
    (Quot.mk _ (t.2.skeleton : Diagram Unit) : SKTG.Skeleton) =
      SKTG.Skeleton.unary i (Quot.mk _ (d.skeleton : Diagram Unit)) := by
  have e := skeleton_of_mem_chordUnary i hd ht
  show _ = Quot.mk _ (properOp (graphUnary i) (d.skeleton : Diagram Unit))
  unfold properOp
  rw [proper_eq (isGraph_skeleton hd).1, ← e,
    if_pos (isGraph_skeleton (isChordDiagram_of_mem_chordUnary i hd ht)).1]

/-- The class of the skeleton of the value of an operation with two inputs. -/
theorem quot_skeleton_glue (j : Op₂) {a b : Diagram Unit} (ha : IsChordDiagram a)
    (hb : IsChordDiagram b) (h : Fits j a b) :
    (Quot.mk _ ((glue j a b).skeleton : Diagram Unit) : SKTG.Skeleton) =
      SKTG.Skeleton.binary j (Quot.mk _ (a.skeleton : Diagram Unit))
        (Quot.mk _ (b.skeleton : Diagram Unit)) := by
  show _ = graphBin j _ _
  unfold graphBin
  rw [if_pos ⟨isGraph_skeleton ha, isGraph_skeleton hb⟩]
  unfold properBin
  rw [proper_eq (isGraph_skeleton ha).1, proper_eq (isGraph_skeleton hb).1,
    ← SKTG.skeleton_glue j ha.1.1 b, if_pos (isGraph_skeleton (isChordDiagram_glue j ha hb h)).1]

/-- Graphs of one skeleton have one shape. -/
theorem sameShape_of_quot_eq {g g' : Diagram Unit}
    (h : (Quot.mk _ g : SKTG.Skeleton) = Quot.mk _ g') : SameShape g g' := by
  refine Relation.EqvGen.rec (motive := fun a b _ => SameShape a b)
    (fun a b hab => Rewritten.sameShape (Or.inl hab.2)) SameShape.refl
    (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e') (Quot.eqvGen_exact h)

/-- An operation with two inputs that applies to two skeleta fits every pair of chord diagrams
on them. -/
theorem fits_of_applies {j : Op₂} {s t : SKTG.Kind} (h : Applies j s t) {a b : Diagram Unit}
    (ha : (Quot.mk _ (a.skeleton : Diagram Unit) : SKTG.Skeleton) = s.1)
    (hb : (Quot.mk _ (b.skeleton : Diagram Unit) : SKTG.Skeleton) = t.1) : Fits j a b := by
  obtain ⟨g, f, -, -, hf, hg, hf'⟩ := h
  exact (fits_congr j ((sameShape_skeleton a).trans (sameShape_of_quot_eq (ha.trans hg.symm)))
    ((sameShape_skeleton b).trans (sameShape_of_quot_eq (hb.trans hf'.symm)))).1 hf

/-- A skeleton is that of some chord diagram on a trivalent graph skeleton. -/
def IsChordSkeleton (x : SKTG.Skeleton) : Prop :=
  ∃ g : Diagram Unit, IsChordDiagram g ∧ (Quot.mk _ (g.skeleton : Diagram Unit) : SKTG.Skeleton) = x

/-- Every kind of signed knotted trivalent graphs has chord diagrams. -/
theorem exists_on_kind (s : SKTG.Kind) : IsChordSkeleton s.1 := by
  obtain ⟨g, hg, hc, hs⟩ := s.2.exists_isChordDiagram
  exact ⟨g, hg, (congrArg (Quot.mk _) (SKTG.IsGraph.skeleton_eq ⟨hg.1, hc⟩)).trans hs⟩

/-- Being a chord diagram is shared by the graphs of one skeleton. -/
theorem isChordDiagram_iff_of_quot_eq {g g' : Diagram Unit}
    (h : (Quot.mk _ g : SKTG.Skeleton) = Quot.mk _ g') :
    IsChordDiagram g ↔ IsChordDiagram g' := by
  have key : ∀ a b, SameSkeleton a b → (IsChordDiagram a ↔ IsChordDiagram b) := by
    rintro a b ⟨ha, hr⟩
    have hv := valid_of_relisted hr ha.1
    have hl := ha.loops_eq hr
    have hm : b.marks.Perm a.marks := by
      unfold Diagram.marks Diagram.words
      rw [hl]
      exact ((hr.2.2.2.2.1.map _).append_right _).flatten
    unfold IsChordDiagram
    rw [hr.2.2.1, hr.1, hm.mem_iff]
    exact and_congr (iff_of_true ha.1 hv) Iff.rfl
  exact Relation.EqvGen.rec (motive := fun a b _ => IsChordDiagram a ↔ IsChordDiagram b) key
    (fun _ => Iff.rfl) (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e')
    (Quot.eqvGen_exact h)

/-- A valid Gauss diagram whose skeleton is that of a chord diagram has no caps and no wens and
one or two ends. -/
theorem of_skeleton_isChordSkeleton {d : Diagram Bool} (hd : d.Valid)
    (h : IsChordSkeleton (skeletonOf d)) :
    d.caps = 0 ∧ Mark.wen ∉ d.marks ∧ (d.ends = 1 ∨ d.ends = 2) := by
  obtain ⟨g, hg, e⟩ := h
  unfold skeletonOf at e
  rw [proper_eq hd] at e
  have hs := (isChordDiagram_iff_of_quot_eq e).1 (isChordDiagram_skeleton hg)
  refine ⟨hs.2.1, fun hw => hs.2.2.1 ?_, hs.2.2.2⟩
  rcases Diagram.mem_marks.1 hw with ⟨s, hs', hx⟩ | ⟨w, hw', hx⟩
  · exact Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨s, hs', rfl⟩,
      List.mem_filter.2 ⟨hx, by simp⟩⟩)
  · exact Diagram.mem_marks.2 (Or.inr ⟨_, List.mem_map.2 ⟨w, hw', rfl⟩,
      List.mem_filter.2 ⟨hx, by simp⟩⟩)

/-- The words of a chord diagram have no wens. -/
theorem wens_word {d : Diagram Unit} (hd : IsChordDiagram d) {w : List Mark}
    (hw : w ∈ d.words) : wens w = [] :=
  wens_eq_nil fun h => hd.2.2.1 (List.mem_flatten.2 ⟨w, hw, h⟩)

/-- Chord diagrams of one shape lie on one skeleton. -/
theorem quot_skeleton_eq_of_sameShape {d d' : Diagram Unit} (hd : IsChordDiagram d)
    (hd' : IsChordDiagram d') (h : SameShape d d') :
    (Quot.mk _ (d'.skeleton : Diagram Unit) : SKTG.Skeleton) =
      Quot.mk _ (d.skeleton : Diagram Unit) := by
  have hstr : ∀ x : Diagram Unit, IsChordDiagram x → (x.skeleton : Diagram Unit).strands =
      (x.strands.map fun s => (s.1, s.2.2)).map fun p => (p.1, [], p.2) := fun x hx => by
    simp only [Diagram.skeleton, strands_mk, List.map_map]
    exact List.map_congr_left fun s hs => congrArg (fun z => ((s.1, z, s.2.2) : Strand))
      (wens_word hx (List.mem_append_left _ (List.mem_map_of_mem hs)))
  have hlp : ∀ x : Diagram Unit, IsChordDiagram x → (x.skeleton : Diagram Unit).loops =
      List.replicate x.loops.length [] := fun x hx => by
    simp only [Diagram.skeleton, loops_mk]
    rw [← List.map_const']
    exact List.map_congr_left fun w hw => wens_word hx (List.mem_append_right _ hw)
  refine (Quot.sound ⟨isGraph_skeleton hd, ?_⟩).symm
  refine ⟨h.1, h.2.1, hd'.2.1.trans hd.2.1.symm, rfl, ?_, ?_⟩
  · rw [hstr d hd, hstr d' hd']
    exact h.2.2.1.map _
  · rw [hlp d hd, hlp d' hd', h.2.2.2]

/-- A map that respects the relations still does so when it is cut down to the diagrams with
`m` chords on a given skeleton. -/
theorem Respects.component {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    {F : Diagram Unit → M} (h : Respects K F) (x : SKTG.Skeleton) (m : ℕ)
    [DecidablePred fun d : Diagram Unit =>
      (Quot.mk _ (d.skeleton : Diagram Unit) : SKTG.Skeleton) = x ∧ d.chords.length = m] :
    Respects K fun d => if (Quot.mk _ (d.skeleton : Diagram Unit) : SKTG.Skeleton) = x ∧
      d.chords.length = m then F d else 0 where
  rewrite d d' _ hd hd' hr := by
    simp only [hr.length_chords, quot_skeleton_eq_of_sameShape hd hd' hr.sameShape,
      h.rewrite d d' trivial hd hd' hr]
  fourT d a b _ hd ha hb hab := by
    rw [evalTerms_congr (G := fun e => (if (Quot.mk _ (d.skeleton : Diagram Unit) :
        SKTG.Skeleton) = x ∧ d.chords.length = m then (1 : K) else 0) • F e)
      fun t ht => by
        have ht' := of_mem_fourTTerms hd ha hb hab ht
        simp only [chords_of_mem_fourTTerms ht, quot_skeleton_eq_of_sameShape hd ht'.1 ht'.2]
        split_ifs <;> simp]
    exact (h.smul _).fourT d a b trivial hd ha hb hab
  vi d v m' _ hd hv hm := by
    rw [evalTerms_congr (G := fun e => (if (Quot.mk _ (d.skeleton : Diagram Unit) :
        SKTG.Skeleton) = x ∧ d.chords.length = m then (1 : K) else 0) • F e)
      fun t ht => by
        have ht' := of_mem_viTerms hd hv hm ht
        simp only [chords_of_mem_viTerms ht, quot_skeleton_eq_of_sameShape hd ht'.1 ht'.2]
        split_ifs <;> simp]
    exact (h.smul _).vi d v m' trivial hd hv hm

/-- The marks of two ends for each of a list of chords are twice as many as the chords. -/
theorem length_flatMap_chord (L : List ℕ) :
    (L.flatMap fun c => [Mark.over c, Mark.under c]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Removing some crossings of a valid Gauss diagram without caps and wens and with one or two
ends and turning the others into chords gives a chord diagram on the skeleton of the Gauss
diagram, with a chord for each crossing that stays. -/
theorem isChordDiagram_removeChords {d : Diagram Bool} (hd : d.Valid) (hc : d.caps = 0)
    (hw : Mark.wen ∉ d.marks) (he : d.ends = 1 ∨ d.ends = 2) (cs : List ℕ) :
    IsChordDiagram ((d.removeChords cs).mapChords fun _ => ()) ∧
      (((d.removeChords cs).mapChords fun _ => ()).skeleton : Diagram Unit) = d.skeleton ∧
      ((d.removeChords cs).mapChords fun _ => ()).chords.length =
        ((List.range d.chords.length).filter fun c => decide (c ∉ cs)).length := by
  have hsk : ((d.removeChords cs).skeleton : Diagram Unit) = d.skeleton := by
    unfold Diagram.removeChords
    rw [SKTG.skeleton_compact]
    simp only [Diagram.skeleton, setStrands, setLoops, strands_mk, loops_mk, ends_mk, vertices_mk,
      caps_mk, List.map_map, Function.comp_def, List.filter_filter]
    congr 1
    · refine List.map_congr_left fun s _ => ?_
      refine congrArg (fun z => ((s.1, z, s.2.2) : Strand)) (List.filter_congr fun x _ => ?_)
      rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl <;> simp [Mark.chord] <;>
        (intro h; cases h)
    · refine List.map_congr_left fun w _ => List.filter_congr fun x _ => ?_
      rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl <;> simp [Mark.chord] <;>
        (intro h; cases h)
  obtain ⟨f, hf⟩ := removeChords_eq cs d
  have hm : (d.removeChords cs).marks =
      (d.marks.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)).map (Mark.map f) := by
    have hsc : ∀ (Y : Diagram Bool) (l : List Bool), (Y.setChords l).marks = Y.marks :=
      fun _ _ => rfl
    rw [show (d.removeChords cs).marks = (d.mapWords (Mark.restrict cs f)).marks from
      (congrArg Diagram.marks hf).trans (hsc _ _), marks_mapWords_restrict]
    rfl
  have hwen : Mark.wen ∉ (d.removeChords cs).marks := by
    rw [hm]
    intro h
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    rcases mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · cases e
    · cases e
    · exact hw (List.mem_filter.1 hx).1
  have hch : (d.removeChords cs).HasChords :=
    hasChords_removeChords (w := []) hd.2 fun x hx => absurd hx List.not_mem_nil
  have hcaps : (d.removeChords cs).caps = 0 := hc
  have hends : (d.removeChords cs).ends = 1 ∨ (d.removeChords cs).ends = 2 := he
  have hskel : (d.removeChords cs).HasSkeleton := by
    unfold HasSkeleton
    rw [strandEnds_removeChords]
    exact hd.1
  have hwf : d.marks.filter (fun x => x ≠ Mark.wen) = d.marks :=
    List.filter_eq_self.2 fun x hx => by simpa using fun e : x = Mark.wen => hw (e ▸ hx)
  have h2 := (hwf ▸ hd.2 : d.marks.Perm _).filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)
  have h2 := h2.length_eq
  rw [filter_flatMap_chord, length_flatMap_chord] at h2
  have hlen : (d.removeChords cs).marks.length =
      ((d.marks.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).length := by
    rw [hm, List.length_map]
  generalize d.removeChords cs = X at hsk hwen hch hcaps hends hskel hlen ⊢
  refine ⟨⟨⟨hskel, ?_⟩, hcaps, hwen, hends⟩, hsk, ?_⟩
  · show (X.marks.filter _).Perm (List.flatMap _ (List.range (X.chords.map fun _ => ()).length))
    rw [List.length_map]
    exact hch
  · have h1 := hch.length_eq
    rw [List.filter_eq_self.2 (fun x hx => by simpa using fun e : x = Mark.wen => hwen (e ▸ hx)),
      length_flatMap_chord, List.length_range] at h1
    show (X.chords.map fun _ => ()).length = _
    rw [List.length_map]
    omega

end WFoamB.ChordRel
