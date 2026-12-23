import Canon.WFoam.Expansion
import Canon.Lemmas.WFoam.SplitIdeal
import Canon.Lemmas.WFoam.ArrowDegree
import Canon.Lemmas.WFoam.CongParity
import Canon.Lemmas.WFoam.Wenjugation

/-!
# Group-like elements are closed under the operations on arrow diagrams

A sequence of arrow diagrams on a foam skeleton is group-like
(`WFoamB.ArrowSpace.IsGroupLike`) when its term of degree zero is the skeleton without arrows
and the coproduct splits it into its own terms. The file proves that the operations of the
arrow diagrams on the skeleta of w-tangled foams and of orientable w-tangled foams, which are
the wiring diagrams, the orientation switches, the unzips, the deletions of long strands and,
in the orientable case, wenjugation, send group-like elements to group-like elements
(`WFoamB.ArrowSpace.isGroupLike_op_asw`, `WFoamB.ArrowSpace.isGroupLike_op_aswo`).

The proof has two halves. For the coproduct, its part with `p` arrows in the first factor
descends to the space of arrow diagrams (`WFoamB.ArrowSpace.coprod`), commutes with the
action of a wiring diagram and with the auxiliary operations, and takes a disjoint union to
the sum, over the ways to share `p` among the two factors, of the disjoint unions of the parts
(`WFoamB.ArrowSpace.coprod_juxt`); so the sequences that the coproduct splits into their own
terms (`WFoamB.ArrowSpace.IsSplitLike`) are closed under disjoint unions, wiring diagrams and
auxiliary operations. For the term of degree zero, an auxiliary operation sends a valid
diagram without arrows to one valid diagram without arrows, with coefficient one, whose
skeleton is the operation applied to the skeleton (`WFoamB.ArrowOp.aux_of_bare`), and the
action of a wiring diagram on diagrams without arrows is computed on the skeleta
(`WFoamB.Skeleton.rewire_juxtAll_mk_skeleton`).
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type}

/-- Keeping every word and taking the chords `cs` only replaces the chords. -/
theorem reword_id (cs : List τ) (d : Diagram σ) : d.reword id cs = d.setChords cs := by
  unfold reword
  simp only [id, Prod.mk.eta, List.map_id', List.map_id]
  rfl

/-- The skeleton of a bare diagram is the diagram without its chords. -/
theorem skeleton_of_bare {d : Diagram σ} (hb : d.Bare) :
    (d.skeleton : Diagram τ) = d.reword id [] := by
  obtain ⟨hs, hl⟩ := bare_iff.1 hb
  have hf : ∀ w : List Mark, (∀ x ∈ w, x = Mark.wen) →
      w.filter (fun x => decide (x = Mark.wen)) = id w :=
    fun w hw => List.filter_eq_self.2 fun x hx => decide_eq_true (hw x hx)
  have h1 : (d.strands.map fun s : Strand =>
      (s.1, s.2.1.filter fun x => decide (x = Mark.wen), s.2.2)) =
      d.strands.map fun s : Strand => (s.1, id s.2.1, s.2.2) :=
    List.map_congr_left fun s hs' => by rw [hf _ (hs s hs')]
  have h2 : (d.loops.map fun w : List Mark => w.filter fun x => decide (x = Mark.wen)) =
      d.loops.map id :=
    List.map_congr_left fun w hw => hf w (hl w hw)
  unfold skeleton reword
  rw [h1, h2]

/-- Replacing the chords does not change the marks. -/
theorem marks_reword_id (cs : List τ) (d : Diagram σ) : (d.reword id cs).marks = d.marks := by
  rw [reword_id]
  rfl

/-- Replacing the chords does not change whether a diagram has chord passages. -/
theorem bare_reword_id (cs : List τ) (d : Diagram σ) : (d.reword id cs).Bare ↔ d.Bare :=
  bare_congr fun x => by rw [marks_reword_id]

/-- Replacing the chords does not change the strand that leaves an end. -/
theorem strandFrom_reword_id (cs : List τ) (d : Diagram σ) (ε : End) :
    (d.reword id cs).strandFrom ε = d.strandFrom ε := by
  rw [reword_id]
  rfl

/-- Replacing the chords does not change the strand that arrives at an end. -/
theorem strandInto_reword_id (cs : List τ) (d : Diagram σ) (ε : End) :
    (d.reword id cs).strandInto ε = d.strandInto ε := by
  rw [reword_id]
  rfl

/-- A diagram without chord passages and without chords has nothing to forget. -/
theorem compact_of_bare {d : Diagram σ} (hb : d.Bare) (h0 : d.chords = []) : compact d = d := by
  have h3 : removeChords [] d = compact d := by
    unfold removeChords
    simp
  rw [← h3, removeChords_nil_of_bare hb h0]

/-- The orientation switch commutes with replacing the chords by none. -/
theorem switch_reword_id (flip : σ → σ) (flip' : τ → τ) (ε : End) (d : Diagram σ) :
    (d.reword id ([] : List τ)).switch flip' ε = (d.switch flip ε).reword id [] := by
  rw [reword_id, reword_id]
  unfold Diagram.switch
  change (match d.strandAt ε with
    | none => d.setChords ([] : List τ)
    | some s => _) = _
  cases d.strandAt ε with
  | none => rfl
  | some s => rfl

/-- The deletion of the edge at an end where a long strand starts or stops. -/
theorem delete_of_long {d : Diagram σ} {ε : End} {i j : ℕ} {w : List Mark}
    (h : d.strandAt ε = some (End.tangle i, w, End.tangle j)) :
    d.delete ε = if i < d.ends ∧ j < d.ends ∧ i ≠ j then
      ((removeChords (w.filterMap Mark.chord)
        (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j)))).mapEnds
          (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2)
      else d := by
  unfold Diagram.delete
  rw [h]

/-- The deletion of the edge at an end where no long strand starts or stops does nothing. -/
theorem delete_of_not_long {d : Diagram σ} {ε : End}
    (h : ∀ i w j, d.strandAt ε ≠ some (End.tangle i, w, End.tangle j)) : d.delete ε = d := by
  unfold Diagram.delete
  split
  · next i w j hs => exact absurd hs (h i w j)
  · rfl
  · rfl
  · rfl

/-- The deletion of a long strand commutes with replacing the chords by none, on diagrams
without chord passages and without chords. -/
theorem delete_reword_id_of_bare {d : Diagram σ} (hb : d.Bare) (h0 : d.chords = []) (ε : End) :
    (d.reword id ([] : List τ)).delete ε = (d.delete ε).reword id [] := by
  rw [reword_id, reword_id]
  by_cases h : ∃ i w j, d.strandAt ε = some (End.tangle i, w, End.tangle j)
  · obtain ⟨i, w, j, h⟩ := h
    have h' : (d.setChords ([] : List τ)).strandAt ε = some (End.tangle i, w, End.tangle j) := h
    have hs : (End.tangle i, w, End.tangle j) ∈ d.strands := List.mem_of_find?_eq_some h
    have hw : w.filterMap Mark.chord = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      rw [(bare_iff.1 hb).1 _ hs x hx]
      rfl
    have hX : (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).Bare :=
      fun x hx => hb x ((mem_marks_erase hs x).2 (Or.inr hx))
    have hX' : ((d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).setChords
        ([] : List τ)).Bare := hX
    have e1 := removeChords_nil_of_bare hX h0
    have e2 := removeChords_nil_of_bare hX' rfl
    rw [delete_of_long h, delete_of_long h', hw]
    by_cases hc : i < d.ends ∧ j < d.ends ∧ i ≠ j
    · have hc' : i < (d.setChords ([] : List τ)).ends ∧ j < (d.setChords ([] : List τ)).ends ∧
          i ≠ j := hc
      rw [if_pos hc, if_pos hc', e1]
      change ((removeChords [] ((d.setStrands
        (d.strands.erase (End.tangle i, w, End.tangle j))).setChords ([] : List τ))).mapEnds
          _).setEnds _ = _
      rw [e2]
      rfl
    · have hc' : ¬(i < (d.setChords ([] : List τ)).ends ∧
          j < (d.setChords ([] : List τ)).ends ∧ i ≠ j) := hc
      rw [if_neg hc, if_neg hc']
  · have h1 : ∀ i w j, d.strandAt ε ≠ some (End.tangle i, w, End.tangle j) :=
      fun i w j hs => h ⟨i, w, j, hs⟩
    rw [delete_of_not_long h1, delete_of_not_long (d := d.setChords ([] : List τ)) h1]

end Diagram

/-- Doubling an edge of a foam diagram without crossings changes nothing. -/
theorem doubled_of_bare {e : Diagram Bool} (hb : e.Bare) (h0 : e.chords = []) (v : ℕ)
    {w : List Mark} (hw : ∀ x ∈ w, x = Mark.wen) : doubled v w e = (e, w, w) := by
  have hf : ∀ (o : Bool) (u : List Mark), (∀ x ∈ u, x = Mark.wen) →
      u.flatMap (unzipMark e.chords (e.vertices.getD v true) w o) = u := by
    intro o u hu
    induction u with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons, ih fun x hx => hu x (List.mem_cons_of_mem _ hx),
        hu a List.mem_cons_self]
      rfl
  obtain ⟨hs, hl⟩ := bare_iff.1 hb
  have h1 : (e.strands.map fun s : Strand =>
      (s.1, s.2.1.flatMap (unzipMark e.chords (e.vertices.getD v true) w false), s.2.2)) =
      e.strands := by
    conv_rhs => rw [← List.map_id e.strands]
    exact List.map_congr_left fun s hs' => by rw [hf false _ (hs s hs')]; rfl
  have h2 : (e.loops.map fun u : List Mark =>
      u.flatMap (unzipMark e.chords (e.vertices.getD v true) w false)) = e.loops := by
    conv_rhs => rw [← List.map_id e.loops]
    exact List.map_congr_left fun u hu => hf false u (hl u hu)
  unfold doubled bindMarks
  simp only [h1, h2, hf _ _ hw]
  rw [h0]
  refine Prod.ext ?_ rfl
  change (e.setChords ([] : List Bool)) = e
  rw [← h0]
  rfl

namespace ArrowOp

/-- The unzip of an edge between two vertices of a bare arrow diagram has one term, and the
unzip of the same edge of the foam diagram without crossings gives the same diagram. -/
theorem unzipFrom_edge_of_bare {d : Diagram Unit} (hb : d.Bare) {v v' : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : EdgeUnzippable v v' d) :
    unzipFrom v d = [(1, edgeUnzipWith v v' w w d)] ∧
      edgeUnzipFrom v (d.reword id ([] : List Bool)) =
        (edgeUnzipWith v v' w w d).reword id [] := by
  have hw : ∀ x ∈ w, x = Mark.wen := wens_of_bare hb (List.mem_of_find?_eq_some hs)
  have h1 : unzipFrom v d = [(1, edgeUnzipWith v v' w w d)] := by
    rw [unzipFrom_of_leg hs, if_pos ⟨rfl, hu⟩, splitWord_of_wens hw]
    rfl
  refine ⟨h1, ?_⟩
  have hZ : (edgeUnzipWith v v' w w d).Bare :=
    ((aug_unzipFrom v d).1 (1, edgeUnzipWith v v' w w d)
      (by rw [h1]; exact List.mem_singleton.2 rfl)).2 hb
  have hs' : (d.reword id ([] : List Bool)).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.leg v' 0) := by
    rw [strandFrom_reword_id, hs]
  rw [edgeUnzipFrom_of hs' ((edgeUnzippable_reword id [] (fun _ => rfl) v v' d).2 hu),
    doubled_of_bare ((bare_reword_id [] d).2 hb) rfl v hw]
  change compact (edgeUnzipWith v v' (id w) (id w) (d.reword id [])) = _
  rw [edgeUnzipWith_reword id [] (fun _ _ => rfl) v v' w w d,
    compact_of_bare ((bare_reword_id [] _).2 hZ) rfl]

/-- The unzip of a capped edge of a bare arrow diagram has one term, and the unzip of the same
edge of the foam diagram without crossings gives the same diagram. -/
theorem unzipFrom_disc_of_bare {d : Diagram Unit} (hb : d.Bare) {v c : ℕ} {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hu : DiscUnzippable v c d) :
    unzipFrom v d = [(1, discUnzipWith v c w w d)] ∧
      discUnzipFrom v (d.reword id ([] : List Bool)) =
        (discUnzipWith v c w w d).reword id [] := by
  have hw : ∀ x ∈ w, x = Mark.wen := wens_of_bare hb (List.mem_of_find?_eq_some hs)
  have h1 : unzipFrom v d = [(1, discUnzipWith v c w w d)] := by
    rw [unzipFrom_of_cap hs, if_pos hu, splitWord_of_wens hw]
    rfl
  refine ⟨h1, ?_⟩
  have hZ : (discUnzipWith v c w w d).Bare :=
    ((aug_unzipFrom v d).1 (1, discUnzipWith v c w w d)
      (by rw [h1]; exact List.mem_singleton.2 rfl)).2 hb
  have hs' : (d.reword id ([] : List Bool)).strandFrom (End.leg v 0) =
      some (End.leg v 0, w, End.cap c) := by
    rw [strandFrom_reword_id, hs]
  rw [discUnzipFrom_of hs' ((discUnzippable_reword id [] v c d).2 hu),
    doubled_of_bare ((bare_reword_id [] d).2 hb) rfl v hw]
  change compact (discUnzipWith v c (id w) (id w) (d.reword id [])) = _
  rw [discUnzipWith_reword id [] (fun _ _ => rfl) v c w w d,
    compact_of_bare ((bare_reword_id [] _).2 hZ) rfl]

/-- The unzip from the stem of a vertex of a bare arrow diagram has one term; the unzips of the
foam diagram without crossings, of an edge between two vertices and of a capped edge, give that
term or change nothing, according to whether the edge at the stem stops at a cap. -/
theorem unzipFrom_of_bare {d : Diagram Unit} (hb : d.Bare) (v : ℕ) :
    ∃ d', unzipFrom v d = [(1, d')] ∧
      ((∀ a w c, d.strandFrom (End.leg v 0) ≠ some (a, w, End.cap c)) →
        edgeUnzipFrom v (d.reword id ([] : List Bool)) = d'.reword id [] ∧
          discUnzipFrom v (d.reword id ([] : List Bool)) = d.reword id []) ∧
      ((∃ a w c, d.strandFrom (End.leg v 0) = some (a, w, End.cap c)) →
        edgeUnzipFrom v (d.reword id ([] : List Bool)) = d.reword id [] ∧
          discUnzipFrom v (d.reword id ([] : List Bool)) = d'.reword id []) := by
  have hE : (∀ v', ¬EdgeUnzippable v v' d) →
      edgeUnzipFrom v (d.reword id ([] : List Bool)) = d.reword id [] := fun h =>
    edgeUnzipFrom_of_not fun v' hv' =>
      h v' ((edgeUnzippable_reword id [] (fun _ => rfl) v v' d).1 hv')
  have hD : (∀ c, ¬DiscUnzippable v c d) →
      discUnzipFrom v (d.reword id ([] : List Bool)) = d.reword id [] := fun h =>
    discUnzipFrom_of_not fun c hc => h c ((discUnzippable_reword id [] v c d).1 hc)
  have hEs : ∀ v', EdgeUnzippable v v' d →
      ∃ w, d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) :=
    fun v' h => ⟨h.2.2.2.2.2.choose, h.2.2.2.2.2.choose_spec.1⟩
  have hDs : ∀ c, DiscUnzippable v c d →
      ∃ w, d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c) :=
    fun c h => h.2.2
  by_cases hcap : ∃ a w c, d.strandFrom (End.leg v 0) = some (a, w, End.cap c)
  · obtain ⟨a, w, c, hs⟩ := hcap
    have hnE : ∀ v', ¬EdgeUnzippable v v' d := fun v' h => by
      obtain ⟨w', hw'⟩ := hEs v' h
      rw [hs] at hw'
      cases hw'
    by_cases hu : DiscUnzippable v c d
    · obtain ⟨w', hw'⟩ := hDs c hu
      obtain ⟨rfl, rfl⟩ : a = End.leg v 0 ∧ w = w' := by
        rw [hs] at hw'
        cases hw'
        exact ⟨rfl, rfl⟩
      obtain ⟨h1, h2⟩ := unzipFrom_disc_of_bare hb hs hu
      exact ⟨_, h1, fun h => absurd hs (h _ _ _), fun _ => ⟨hE hnE, h2⟩⟩
    · refine ⟨d, ?_, fun h => absurd hs (h _ _ _), fun _ => ⟨hE hnE, hD fun c' hc' => ?_⟩⟩
      · rw [unzipFrom_of_cap hs, if_neg hu]
      · obtain ⟨w', hw'⟩ := hDs c' hc'
        rw [hs] at hw'
        cases hw'
        exact hu hc'
  · have hnD : ∀ c, ¬DiscUnzippable v c d := fun c h => by
      obtain ⟨w', hw'⟩ := hDs c h
      exact hcap ⟨_, _, _, hw'⟩
    have hcap' : ∀ a w c, d.strandFrom (End.leg v 0) ≠ some (a, w, End.cap c) :=
      fun a w c h => hcap ⟨a, w, c, h⟩
    by_cases hu : ∃ v', EdgeUnzippable v v' d
    · obtain ⟨v', hu⟩ := hu
      obtain ⟨w, hs⟩ := hEs v' hu
      obtain ⟨h1, h2⟩ := unzipFrom_edge_of_bare hb hs hu
      exact ⟨_, h1, fun _ => ⟨h2, hD hnD⟩, fun h => absurd h hcap⟩
    · have hnE : ∀ v', ¬EdgeUnzippable v v' d := fun v' h => hu ⟨v', h⟩
      refine ⟨d, ?_, fun _ => ⟨hE hnE, hD hnD⟩, fun h => absurd h hcap⟩
      rcases hs : d.strandFrom (End.leg v 0) with _ | ⟨a, w, (k | (⟨v', l⟩ | c))⟩
      · exact unzipFrom_of_none hs
      · exact unzipFrom_of_tangle hs
      · rw [unzipFrom_of_leg hs, if_neg fun h => hnE v' h.2]
      · exact absurd hs (hcap' a w c)

end ArrowOp

/-- **The unzip of a bare arrow diagram**: it has one term, with the sign `1`, and this term,
without its chords, is the unzip of the foam diagram without crossings. -/
theorem unzipAt_of_bare {d : Diagram Unit} (hd : d.Valid) (hb : d.Bare) (ε : End) :
    ∃ d', ArrowOp.unzip ε d = [(1, d')] ∧
      unzipAt ε (d.reword id ([] : List Bool)) = d'.reword id [] := by
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    cases hF : d.strandFrom (End.leg v 0) with
    | some s =>
      obtain ⟨d', h1, h2, h3⟩ := ArrowOp.unzipFrom_of_bare hb v
      refine ⟨d', by rw [ArrowOp.unzip_stem_of_some hF]; exact h1, ?_⟩
      have hF' : (d.reword id ([] : List Bool)).strandFrom (End.leg v 0) = some s := by
        rw [strandFrom_reword_id, hF]
      unfold unzipAt
      rw [unzip_of_from hF', discUnzip_of_from hF']
      by_cases hcap : ∃ a w c, d.strandFrom (End.leg v 0) = some (a, w, End.cap c)
      · obtain ⟨e1, e2⟩ := h3 hcap
        rw [e1, if_pos rfl, e2]
      · obtain ⟨e1, e2⟩ := h2 fun a w c h => hcap ⟨a, w, c, h⟩
        rw [e1, e2]
        split_ifs with h
        · exact h.symm
        · rfl
    | none =>
      have hF' : (d.reword id ([] : List Bool)).strandFrom (End.leg v 0) = none := by
        rw [strandFrom_reword_id, hF]
      rcases hI : d.strandInto (End.leg v 0) with _ | ⟨(k | (⟨v', l'⟩ | c)), w, y⟩
      · refine ⟨d, ArrowOp.unzip_stem_of_none_none hF hI, ?_⟩
        have hI' : (d.reword id ([] : List Bool)).strandInto (End.leg v 0) = none := by
          rw [strandInto_reword_id, hI]
        unfold unzipAt
        rw [unzip_of_into_not_leg hF' (fun t ht => by rw [hI'] at ht; cases ht),
          discUnzip_of_into_not_cap hF' (fun t ht => by rw [hI'] at ht; cases ht), if_pos rfl]
      · refine ⟨d, ArrowOp.unzip_stem_of_none_tangle hF hI, ?_⟩
        have hI' : (d.reword id ([] : List Bool)).strandInto (End.leg v 0) =
            some (End.tangle k, w, y) := by
          rw [strandInto_reword_id, hI]
          rfl
        unfold unzipAt
        rw [unzip_of_into_not_leg hF' (fun t ht v' l' => by
            rw [hI'] at ht
            cases ht
            intro h
            cases h),
          discUnzip_of_into_not_cap hF' (fun t ht c => by
            rw [hI'] at ht
            cases ht
            intro h
            cases h), if_pos rfl]
      · have hI₀ : d.strandInto (End.leg v 0) = some (End.leg v' l', w, y) := hI
        have hI' : (d.reword id ([] : List Bool)).strandInto (End.leg v 0) =
            some (End.leg v' l', w, y) := by
          rw [strandInto_reword_id, hI]
          rfl
        have hdisc : discUnzip (End.leg v 0) (d.reword id ([] : List Bool)) = d.reword id [] :=
          discUnzip_of_into_not_cap hF' (fun t ht c => by
            rw [hI'] at ht
            cases ht
            intro h
            cases h)
        unfold unzipAt
        rw [unzip_of_into_leg hF' hI', hdisc, ArrowOp.unzip_stem_of_none_leg hF hI₀]
        by_cases hl : l' = 0
        · subst hl
          rw [if_pos rfl, if_pos rfl]
          obtain ⟨d', h1, h2, -⟩ := ArrowOp.unzipFrom_of_bare hb v'
          have hy : y = End.leg v 0 := by simpa using List.find?_some hI₀
          have hs' : d.strandFrom (End.leg v' 0) = some (End.leg v' 0, w, y) :=
            strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts hd.1)
              (List.mem_of_find?_eq_some hI₀)
          obtain ⟨e1, -⟩ := h2 fun a w' c h => by
            rw [hs', hy] at h
            cases h
          refine ⟨d', h1, ?_⟩
          rw [e1]
          split_ifs with h
          · exact h.symm
          · rfl
        · rw [if_neg hl, if_neg hl, if_pos rfl]
          exact ⟨d, rfl, rfl⟩
      · have hI₀ : d.strandInto (End.leg v 0) = some (End.cap c, w, y) := hI
        have hI' : (d.reword id ([] : List Bool)).strandInto (End.leg v 0) =
            some (End.cap c, w, y) := by
          rw [strandInto_reword_id, hI]
          rfl
        have hunz : unzip (End.leg v 0) (d.reword id ([] : List Bool)) = d.reword id [] :=
          unzip_of_into_not_leg hF' (fun t ht v' l' => by
            rw [hI'] at ht
            cases ht
            intro h
            cases h)
        have he₁ : switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
            (switchEdge (End.leg v 0) (d.reword id ([] : List Bool)))) =
            (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
              (End.leg v 2)).reword id [] := by
          unfold switchEdge
          rw [switch_reword_id id not, switch_reword_id id not, switch_reword_id id not]
        have hb₃ : (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
            (End.leg v 2)).Bare := by
          rw [bare_switch, bare_switch, bare_switch]
          exact hb
        unfold unzipAt
        rw [hunz, if_pos rfl, discUnzip_of_into_cap hF' hI', ArrowOp.unzip_stem_of_none_cap hF hI₀,
          he₁]
        by_cases hu : DiscUnzippable v c
            (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2))
        · rw [if_pos hu, if_pos ((discUnzippable_reword id [] v c _).2 hu)]
          obtain ⟨d', h1, -, h3⟩ := ArrowOp.unzipFrom_of_bare hb₃ v
          obtain ⟨w', hw'⟩ := hu.2.2
          obtain ⟨-, e2⟩ := h3 ⟨_, _, _, hw'⟩
          refine ⟨(d'.switch id (End.cap c)).switch id (End.cap d.caps), by rw [h1]; rfl, ?_⟩
          rw [e2]
          unfold switchEdge
          rw [switch_reword_id id not, switch_reword_id id not]
          rfl
        · rw [if_neg hu, if_neg fun h => hu ((discUnzippable_reword id [] v c _).1 h)]
          exact ⟨d, rfl, rfl⟩
  · refine ⟨d, ArrowOp.unzip_of_not_stem (fun v h => hε ⟨v, h⟩) d, ?_⟩
    unfold unzipAt
    rw [unzip_of_ne (fun v h => hε ⟨v, h⟩), discUnzip_of_ne (fun v h => hε ⟨v, h⟩), if_pos rfl]

/-- **The auxiliary operations on a bare arrow diagram**: each of them gives one diagram, with
the sign `1`, and the skeleton of this diagram is the image of the skeleton of the given diagram
under the corresponding auxiliary operation of the orientable foams. -/
theorem ArrowOp.aux_of_bare (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit} (hd : d.Valid)
    (h0 : d.chords = []) :
    ∃ d', d'.Valid ∧ d'.chords = [] ∧ ArrowOp.aux i d = [(1, d')] ∧
      (d'.skeleton : Diagram Bool) = ofoamAux i d.skeleton := by
  have hb : d.Bare := hd.bare_iff.2 h0
  have key : ∃ d', ArrowOp.aux i d = [(1, d')] ∧
      ofoamAux i (d.reword id ([] : List Bool)) = d'.reword id [] := by
    rcases i with (ε | ε | ε) | u
    · refine ⟨d.switch id ε, ?_, switch_reword_id id not ε d⟩
      change ArrowOp.switch ε d = _
      unfold ArrowOp.switch
      cases h : d.strandAt ε with
      | none =>
        change [((1 : ℤ), d)] = _
        rw [ArrowFlow.switch_of_none ε h]
      | some s =>
        have hc : wenCount s.2.1 = s.2.1.length := List.count_eq_length.2 fun x hx =>
          (ArrowOp.wens_of_bare hb (List.mem_of_find?_eq_some h) x hx).symm
        change [((-1 : ℤ) ^ (s.2.1.length - wenCount s.2.1), d.switch id ε)] = _
        rw [hc, Nat.sub_self, pow_zero]
    · exact unzipAt_of_bare hd hb ε
    · refine ⟨d.delete ε, ?_, delete_reword_id_of_bare hb h0 ε⟩
      change ArrowOp.delete ε d = _
      by_cases h : ∃ i w j, d.strandAt ε = some (End.tangle i, w, End.tangle j)
      · obtain ⟨i, w, j, h⟩ := h
        have hc : w.length = wenCount w := (List.count_eq_length.2 fun x hx =>
          (ArrowOp.wens_of_bare hb (List.mem_of_find?_eq_some h) x hx).symm).symm
        unfold ArrowOp.delete
        rw [h]
        exact if_pos hc
      · have h1 : ∀ i w j, d.strandAt ε ≠ some (End.tangle i, w, End.tangle j) :=
          fun i w j hs => h ⟨i, w, j, hs⟩
        rw [delete_of_not_long h1]
        unfold ArrowOp.delete
        split
        · next i w j hs => exact absurd hs (h1 i w j)
        · rfl
    · refine ⟨d.setVertices (d.vertices.map not), ?_, rfl⟩
      have hc : d.marks.countP ArrowOp.isTail = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rw [hb x hx]
        exact Bool.false_ne_true
      change [((-1 : ℤ) ^ d.marks.countP ArrowOp.isTail, _)] = _
      rw [hc, pow_zero]
  obtain ⟨d', h1, h2⟩ := key
  have hm : ((1 : ℤ), d') ∈ ArrowOp.aux i d := by
    rw [h1]
    exact List.mem_singleton.2 rfl
  have hd' : d'.Valid := ArrowOp.valid_of_mem_aux hd i hm
  have hb' : d'.Bare := ((ArrowOp.aug_aux i d).1 _ hm).2 hb
  refine ⟨d', hd', hd'.bare_iff.1 hb', h1, ?_⟩
  rw [skeleton_of_bare hb', skeleton_of_bare hb, h2]

namespace Diagram

variable {σ τ : Type}

/-- The skeleton of a disjoint union is the disjoint union of the skeleta. -/
theorem skeleton_juxt (a b : Diagram σ) :
    ((juxt a b).skeleton : Diagram τ) = juxt a.skeleton b.skeleton := by
  have hw : ∀ (m m' : ℕ → ℕ) (w : List Mark),
      (w.map (Mark.map m)).filter (fun x => decide (x = Mark.wen)) =
        (w.filter fun x => decide (x = Mark.wen)).map (Mark.map m') := by
    intro m m' w
    induction w with
    | nil => rfl
    | cons x t ih =>
      by_cases hx : x = Mark.wen
      · subst hx
        rw [List.map_cons, List.filter_cons_of_pos (by rfl), List.filter_cons_of_pos (by rfl),
          List.map_cons, ih]
        rfl
      · rw [List.map_cons, List.filter_cons_of_neg
            (by rw [decide_eq_true_eq, Mark.map_eq_wen_iff]; exact hx),
          List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact hx), ih]
  unfold juxt skeleton
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_append,
    List.map_map, List.append_nil, Function.comp_def,
    hw _ (fun x => x + ([] : List τ).length)]

/-- The disjoint union of valid diagrams without chords is a valid diagram without chords. -/
theorem valid_juxtAll_nil (l : List (Diagram σ)) (hl : ∀ d ∈ l, d.Valid ∧ d.chords = []) :
    (juxtAll l).Valid ∧ (juxtAll l).chords = [] := by
  induction l with
  | nil => exact ⟨valid_empty, rfl⟩
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    obtain ⟨ha, ha0⟩ := hl a List.mem_cons_self
    refine ⟨(valid_juxt_iff_right ha _).2 h1, ?_⟩
    change (juxt a (juxtAll t)).chords = []
    rw [chords_juxt, ha0, h2]
    rfl

end Diagram

/-- The skeleton of the disjoint union of valid diagrams is the disjoint union of their
skeleta, for the skeleta of any presented circuit algebra. -/
theorem Skeleton.juxtAll_mk_skeleton {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (l : List (Diagram Unit)) (hl : ∀ d ∈ l, d.Valid) :
    (Diagram.juxtAll l).Valid ∧
      Skeleton.juxtAll (l.map fun d => (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u)) =
        Quot.mk _ (Diagram.juxtAll l).skeleton := by
  induction l with
  | nil => exact ⟨valid_empty, rfl⟩
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    have ha := hl a List.mem_cons_self
    refine ⟨(valid_juxt_iff_right ha _).2 h1, ?_⟩
    change Skeleton.juxt (Quot.mk _ a.skeleton) (Skeleton.juxtAll (t.map fun d =>
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u))) = _
    rw [h2]
    change (Quot.mk _ (properJuxt a.skeleton (Diagram.juxtAll t).skeleton) : Skeleton M u) = _
    unfold properJuxt proper
    rw [if_pos ha.skeleton, if_pos h1.skeleton, ← skeleton_juxt]
    rfl

/-- The skeleton of the action of a wiring diagram on the disjoint union of valid diagrams
without arrows is the action of the wiring diagram on the disjoint union of their skeleta. -/
theorem Skeleton.rewire_juxtAll_mk_skeleton {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (l : List (Diagram Unit))
    (hl : ∀ d ∈ l, d.Valid ∧ d.chords = []) :
    Skeleton.rewire W (Skeleton.juxtAll (l.map fun d =>
        (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u))) =
      Quot.mk _ (Diagram.rewire W (Diagram.juxtAll l)).skeleton := by
  obtain ⟨hv, h0⟩ := valid_juxtAll_nil l hl
  have hb : (Diagram.juxtAll l).Bare := hv.bare_iff.2 h0
  rw [(Skeleton.juxtAll_mk_skeleton M u l fun d hd => (hl d hd).1).2]
  change (Quot.mk _ (properOp (Diagram.rewire W) (Diagram.juxtAll l).skeleton) : Skeleton M u) = _
  have hr : Diagram.rewire W ((Diagram.juxtAll l).skeleton : Diagram Bool) =
      (Diagram.rewire W (Diagram.juxtAll l)).skeleton := by
    rw [skeleton_of_bare hb, skeleton_of_bare ((bare_rewire W _).2 hb),
      rewire_reword id [] rfl (fun _ _ => rfl)]
  unfold properOp proper
  rw [if_pos hv.skeleton, hr, if_pos (hv.rewire W).skeleton]

/-- The skeleton of the term of an auxiliary operation on a valid diagram without arrows is
the auxiliary operation on its skeleton, for the skeleta of the orientable foams under any
relation. -/
theorem Skeleton.aux_mk_skeleton {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (j : κ) {d d' : Diagram Unit} (hd : d.Valid)
    (hd' : d'.Valid) (h : (d'.skeleton : Diagram Bool) = u j d.skeleton) :
    Skeleton.aux j (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) =
      Quot.mk _ d'.skeleton := by
  change (Quot.mk _ (properOp (u j) d.skeleton) : Skeleton M u) = _
  unfold properOp proper
  rw [if_pos hd.skeleton, ← h, if_pos hd'.skeleton]

open Diagram TensorProduct

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The part of the coproduct with `p` arrows in the first factor, on the space of arrow
diagrams: the class of a formal combination of valid diagrams goes to the sum of the coproducts
of its diagrams. -/
noncomputable def coprod (p : ℕ) : Raw K o →ₗ[K] Raw K o ⊗[K] Raw K o :=
  (ideal K o).liftQ (splitLin K o p) fun _ hx =>
    LinearMap.mem_ker.2 (splitLin_eq_zero_of_mem_ideal K o p hx)

/-- The coproduct of the class of a formal combination of diagrams is the coproduct of the
combination, read in the tensor square of the space of arrow diagrams. -/
theorem coprod_mk (p : ℕ) (x : Diagram Unit →₀ K) :
    coprod K o p (mk K o x) = splitLin K o p x :=
  rfl

/-- Every element of the space of arrow diagrams is the class of a formal combination of
diagrams. -/
theorem exists_mk_eq (X : Raw K o) : ∃ x, mk K o x = X :=
  Submodule.mkQ_surjective _ X

/-- The coproduct commutes with every auxiliary operation, applied to both factors. -/
theorem coprod_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) (p : ℕ) (X : Raw K o) :
    coprod K o p (aux K o i X) = TensorProduct.map (aux K o i) (aux K o i) (coprod K o p X) := by
  obtain ⟨x, rfl⟩ := exists_mk_eq K o X
  rw [aux_mk, coprod_mk, coprod_mk, splitLin_auxLin]

/-- The coproduct commutes with the action of a wiring diagram, applied to both factors. -/
theorem coprod_rewire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (p : ℕ) (X : Raw K o) :
    coprod K o p (rewire K o W X) =
      TensorProduct.map (rewire K o W) (rewire K o W) (coprod K o p X) := by
  obtain ⟨x, rfl⟩ := exists_mk_eq K o X
  rw [rewire_mk, coprod_mk, coprod_mk, splitLin_rewireLin]

/-- The disjoint union on the tensor square of the space of arrow diagrams, factor by
factor. -/
noncomputable def juxtSq :
    Raw K o ⊗[K] Raw K o →ₗ[K] Raw K o ⊗[K] Raw K o →ₗ[K] Raw K o ⊗[K] Raw K o :=
  (TensorProduct.homTensorHomMap (RingHom.id K) (Raw K o) (Raw K o) (Raw K o) (Raw K o)).comp
    (TensorProduct.map (juxt K o) (juxt K o))

/-- The disjoint union of two pure tensors is the tensor of the disjoint unions. -/
theorem juxtSq_tmul_tmul (a b c d : Raw K o) :
    juxtSq K o (a ⊗ₜ[K] b) (c ⊗ₜ[K] d) = juxt K o a c ⊗ₜ[K] juxt K o b d :=
  rfl

/-- A sum over the pairs `(i, j)` with `i + j = p` and over the subsets of `s` with `i`
elements is the sum over the subsets of `s` with at most `p` elements. -/
theorem sum_antidiagonal_powersetCard {M : Type*} [AddCommMonoid M] (p : ℕ) (s : Finset ℕ)
    (F : Finset ℕ → ℕ → M) :
    ∑ ij ∈ Finset.antidiagonal p, ∑ S ∈ s.powersetCard ij.1, F S ij.2 =
      ∑ S ∈ s.powerset, if S.card ≤ p then F S (p - S.card) else 0 := by
  simp_rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (S.card, p - S.card)]
    · rw [if_pos rfl]
    · intro ij hij hne
      have h1 := Finset.mem_antidiagonal.1 hij
      refine if_neg fun hS => hne (Prod.ext hS.symm ?_)
      change ij.2 = p - S.card
      omega
    · intro hn
      exact absurd (Finset.mem_antidiagonal.2 (by change S.card + (p - S.card) = p; omega)) hn
  · refine Finset.sum_eq_zero fun ij hij => if_neg fun hS => ?_
    have h1 := Finset.mem_antidiagonal.1 hij
    omega

/-- The part with `p` arrows in the first factor of the coproduct of a disjoint union is the
sum, over the pairs `(i, j)` with `i + j = p`, of the disjoint unions of the part of the first
with `i` arrows in the first factor and the part of the second with `j` arrows in the first
factor. -/
theorem coprod_juxt (p : ℕ) (X Y : Raw K o) :
    coprod K o p (juxt K o X Y) =
      ∑ ij ∈ Finset.antidiagonal p, juxtSq K o (coprod K o ij.1 X) (coprod K o ij.2 Y) := by
  obtain ⟨x, rfl⟩ := exists_mk_eq K o X
  obtain ⟨y, rfl⟩ := exists_mk_eq K o Y
  rw [juxt_mk, coprod_mk]
  simp only [coprod_mk]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [map_add, map_add, LinearMap.add_apply]
  | single a c =>
    have hc : Finsupp.single a c = c • Finsupp.single a (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc]
    simp only [map_smul, LinearMap.smul_apply]
    rw [← Finset.smul_sum]
    congr 1
    by_cases ha : a.Valid
    · rw [splitLin_juxtLin_left K o ha]
      simp only [splitLin_single_of_valid K o _ ha, map_sum, LinearMap.sum_apply]
      rw [sum_antidiagonal_powersetCard p _
        (fun S j => juxtSq K o (splitTerm K o a S) (splitLin K o j y))]
      rfl
    · rw [juxtLin_single_of_not_valid_left K ha, map_zero]
      symm
      refine Finset.sum_eq_zero fun ij _ => ?_
      rw [splitLin_single, if_neg ha, smul_zero, map_zero, LinearMap.zero_apply]

/-- A sequence of elements of the space of arrow diagrams is split by the coproduct into its
own terms. -/
def IsSplitLike (X : ℕ → Raw K o) : Prop :=
  ∀ p m, coprod K o p (X m) = if p ≤ m then X p ⊗ₜ[K] X (m - p) else 0

/-- The disjoint union of two sequences, degree by degree. -/
noncomputable def juxtSeries (X Y : ℕ → Raw K o) (m : ℕ) : Raw K o :=
  ∑ ij ∈ Finset.antidiagonal m, juxt K o (X ij.1) (Y ij.2)

/-- A sum over the pairs `(a, b)` with `a + b = m`, `i ≤ a` and `j ≤ b` of a function of
`a - i` and `b - j` is the sum over the pairs with sum `m - (i + j)`. -/
theorem sum_antidiagonal_sub {M : Type*} [AddCommMonoid M] (i j m : ℕ) (g : ℕ → ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal m,
        (if i ≤ ab.1 ∧ j ≤ ab.2 then g (ab.1 - i) (ab.2 - j) else 0) =
      if i + j ≤ m then ∑ kl ∈ Finset.antidiagonal (m - (i + j)), g kl.1 kl.2 else 0 := by
  split_ifs with h
  · rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun ab => (ab.1 - i, ab.2 - j)) (fun kl => (kl.1 + i, kl.2 + j))
      ?_ ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
      omega
    · intro kl hkl
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hkl ⊢
      omega
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
      refine Prod.ext ?_ ?_
      · change ab.1 - i + i = ab.1
        omega
      · change ab.2 - j + j = ab.2
        omega
    · intro kl _
      refine Prod.ext ?_ ?_
      · change kl.1 + i - i = kl.1
        omega
      · change kl.2 + j - j = kl.2
        omega
    · intro ab _
      rfl
  · refine Finset.sum_eq_zero fun ab hab => if_neg fun hh => ?_
    have h1 := Finset.mem_antidiagonal.1 hab
    omega

variable {K o}

/-- The disjoint union of two sequences that the coproduct splits into their own terms is
split by the coproduct into its own terms. -/
theorem IsSplitLike.juxtSeries {X Y : ℕ → Raw K o} (hX : IsSplitLike K o X)
    (hY : IsSplitLike K o Y) : IsSplitLike K o (juxtSeries K o X Y) := by
  intro p m
  have key : ∀ ij ∈ Finset.antidiagonal p,
      ∑ ab ∈ Finset.antidiagonal m,
        juxtSq K o (if ij.1 ≤ ab.1 then X ij.1 ⊗ₜ[K] X (ab.1 - ij.1) else 0)
          (if ij.2 ≤ ab.2 then Y ij.2 ⊗ₜ[K] Y (ab.2 - ij.2) else 0) =
      if p ≤ m then ∑ kl ∈ Finset.antidiagonal (m - p),
        juxt K o (X ij.1) (Y ij.2) ⊗ₜ[K] juxt K o (X kl.1) (Y kl.2) else 0 := by
    intro ij hij
    have hp := Finset.mem_antidiagonal.1 hij
    rw [← hp, ← sum_antidiagonal_sub ij.1 ij.2 m
      (fun k l => juxt K o (X ij.1) (Y ij.2) ⊗ₜ[K] juxt K o (X k) (Y l))]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h1 : ij.1 ≤ ab.1
    · by_cases h2 : ij.2 ≤ ab.2
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, juxtSq_tmul_tmul]
      · rw [if_pos h1, if_neg h2, map_zero, if_neg fun h : _ ∧ _ => h2 h.2]
    · rw [if_neg h1, map_zero, LinearMap.zero_apply, if_neg fun h : _ ∧ _ => h1 h.1]
  change coprod K o p (∑ ab ∈ Finset.antidiagonal m, juxt K o (X ab.1) (Y ab.2)) = _
  rw [map_sum]
  simp only [coprod_juxt, hX _ _, hY _ _]
  rw [Finset.sum_comm, Finset.sum_congr rfl key]
  split_ifs with h
  · change _ = (∑ ij ∈ Finset.antidiagonal p, juxt K o (X ij.1) (Y ij.2)) ⊗ₜ[K]
      (∑ kl ∈ Finset.antidiagonal (m - p), juxt K o (X kl.1) (Y kl.2))
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [TensorProduct.tmul_sum]
  · exact Finset.sum_const_zero

/-- A linear map that commutes with the coproduct sends a sequence that the coproduct splits
into its own terms to such a sequence. -/
theorem IsSplitLike.map {X : ℕ → Raw K o} (hX : IsSplitLike K o X) (L : Raw K o →ₗ[K] Raw K o)
    (hL : ∀ p Z, coprod K o p (L Z) = TensorProduct.map L L (coprod K o p Z)) :
    IsSplitLike K o fun m => L (X m) := by
  intro p m
  rw [hL, hX]
  split_ifs
  · rw [TensorProduct.map_tmul]
  · rw [map_zero]

variable (K o)

/-- The coproduct of a valid diagram without arrows is the diagram tensor itself, in degree
zero. -/
theorem coprod_of_bare {d : Diagram Unit} (hd : d.Valid) (h0 : d.chords = []) (p : ℕ) :
    coprod K o p (of K o d) = if p = 0 then of K o d ⊗ₜ[K] of K o d else 0 := by
  have hr : d.removeChords [] = d := removeChords_nil_of_bare (hd.bare_iff.2 h0) h0
  have hl : d.chords.length = 0 := by rw [h0]; rfl
  unfold of
  rw [coprod_mk, splitLin_single_of_valid K o p hd, hl]
  cases p with
  | zero =>
    rw [Finset.powersetCard_zero, Finset.sum_singleton, if_pos rfl]
    unfold splitTerm
    rw [hl]
    change of K o (d.removeChords []) ⊗ₜ[K] of K o (d.removeChords []) = _
    rw [hr]
    rfl
  | succ p =>
    rw [if_neg (Nat.succ_ne_zero p), Finset.powersetCard_eq_empty.2 (by simp),
      Finset.sum_empty]

/-- The sequence with a valid diagram without arrows in degree zero and nothing else is split
by the coproduct into its own terms. -/
theorem isSplitLike_single {d : Diagram Unit} (hd : d.Valid) (h0 : d.chords = []) :
    IsSplitLike K o fun m => if m = 0 then of K o d else 0 := by
  intro p m
  change coprod K o p (if m = 0 then of K o d else 0) =
    if p ≤ m then (if p = 0 then of K o d else 0) ⊗ₜ[K] (if m - p = 0 then of K o d else 0)
    else 0
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, coprod_of_bare K o hd h0]
    by_cases hp : p = 0
    · subst hp
      rw [if_pos rfl, if_pos (le_refl 0), if_pos rfl]
    · rw [if_neg hp, if_neg (by omega)]
  · rw [if_neg hm, map_zero]
    split_ifs with h1 h2 h3
    · omega
    · rw [TensorProduct.tmul_zero]
    · rw [TensorProduct.zero_tmul]
    · rw [TensorProduct.zero_tmul]
    · rfl

/-- A sum over the tuples of `k + 1` numbers with sum `n` splits by the first number. -/
theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (f : (Fin (k + 1) → ℕ) → M) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple (k + 1) n, f t =
      ∑ ij ∈ Finset.antidiagonal n,
        ∑ t ∈ Finset.Nat.antidiagonalTuple k ij.2, f (Fin.cons ij.1 t) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨(t 0, ∑ i, Fin.tail t i), Fin.tail t⟩)
    (fun x _ => Fin.cons x.1.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at ht
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨ht, rfl⟩
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hx.2]
    exact hx.1
  · intro t _
    exact Fin.cons_self_tail t
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
    obtain ⟨⟨a, b⟩, t⟩ := x
    simp only [Fin.cons_zero, Fin.tail_cons]
    obtain rfl : ∑ i, t i = b := hx.2
    rfl
  · intro t _
    rw [Fin.cons_self_tail]

/-- The disjoint union of finitely many sequences that the coproduct splits into their own
terms, degree by degree, is split by the coproduct into its own terms. -/
theorem isSplitLike_sum_juxtAll : ∀ (n : ℕ) (x : Fin n → ℕ → Raw K o),
    (∀ i, IsSplitLike K o (x i)) →
    IsSplitLike K o fun m =>
      ∑ t ∈ Finset.Nat.antidiagonalTuple n m, juxtAll K o (List.ofFn fun i => x i (t i))
  | 0, x, _ => by
    have h : (fun m => ∑ t ∈ Finset.Nat.antidiagonalTuple 0 m,
        juxtAll K o (List.ofFn fun i => x i (t i))) =
        fun m => if m = 0 then of K o Diagram.empty else 0 := by
      funext m
      cases m with
      | zero =>
        rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, if_pos rfl]
        rfl
      | succ m =>
        rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty, if_neg (Nat.succ_ne_zero m)]
    rw [h]
    exact isSplitLike_single K o valid_empty rfl
  | n + 1, x, hx => by
    have h : (fun m => ∑ t ∈ Finset.Nat.antidiagonalTuple (n + 1) m,
        juxtAll K o (List.ofFn fun i => x i (t i))) =
        juxtSeries K o (x 0) fun m => ∑ t ∈ Finset.Nat.antidiagonalTuple n m,
          juxtAll K o (List.ofFn fun i => x i.succ (t i)) := by
      funext m
      rw [sum_antidiagonalTuple_succ]
      unfold juxtSeries
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [List.ofFn_succ]
      rfl
    rw [h]
    exact (hx 0).juxtSeries (isSplitLike_sum_juxtAll n _ fun i => hx i.succ)

/-- The action of a wiring diagram on sequences that the coproduct splits into their own terms
is split by the coproduct into its own terms. -/
theorem isSplitLike_wire {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    {n : ℕ} (x : Fin n → ℕ → Raw K o) (hx : ∀ i, IsSplitLike K o (x i)) :
    IsSplitLike K o (wire K o W x) := by
  have h : wire K o W x = fun m => rewire K o W
      (∑ t ∈ Finset.Nat.antidiagonalTuple n m, juxtAll K o (List.ofFn fun i => x i (t i))) := by
    funext m
    rw [map_sum]
    rfl
  rw [h]
  exact (isSplitLike_sum_juxtAll K o n x hx).map _ (coprod_rewire K o W)

/-- An auxiliary operation sends a sequence that the coproduct splits into its own terms to
such a sequence. -/
theorem isSplitLike_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) {X : ℕ → Raw K o}
    (hX : IsSplitLike K o X) : IsSplitLike K o fun m => aux K o i (X m) :=
  hX.map _ (coprod_aux K o i)

/-- A sequence of arrow diagrams on a foam skeleton is group-like exactly when its term of
degree zero is a valid diagram without arrows on the skeleton and the coproduct, on the space
of arrow diagrams, splits the sequence into its own terms. -/
theorem isGroupLike_iff_isSplitLike {s : (foamSig o).Kind} (x : ∀ m, ArrowSpace K o s m) :
    IsGroupLike K o x ↔
      (∃ d : Diagram Unit, d.Valid ∧ d.chords = [] ∧ IsOnSkeleton o s d ∧
        (x 0).1 = of K o d) ∧ IsSplitLike K o fun m => (x m).1 := by
  have hsum : ∀ (p m : ℕ) (y : Diagram Unit →₀ K), mk K o y = (x m).1 →
      coprod K o p (x m).1 = y.sum fun d c => c • split K o p d := by
    intro p m y hy
    rw [← hy, coprod_mk]
    exact splitLin_eq_sum_split K o p
      (ArrowFlow.valid_of_mk_mem_part o s m (by rw [hy]; exact (x m).2))
  constructor
  · rintro ⟨hu, y, hy, hdeg, hc⟩
    refine ⟨hu, fun p m => ?_⟩
    change coprod K o p (x m).1 = if p ≤ m then (x p).1 ⊗ₜ[K] (x (m - p)).1 else 0
    by_cases h : p ≤ m
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [if_pos h, Nat.add_sub_cancel_left, hsum p (p + q) (y (p + q)) (hy (p + q))]
      exact hc p q
    · rw [if_neg h, hsum p m (y m) (hy m)]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdm := hdeg m d hd
      change (y m) d • split K o p d = 0
      unfold split
      rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_range, hdm]; omega),
        Finset.sum_empty, smul_zero]
  · rintro ⟨hu, hs⟩
    choose y hy hdeg using fun m => exists_mk_eq_of_mem_part (K := K) o s m (x m).2
    refine ⟨hu, y, hy, hdeg, fun p q => ?_⟩
    rw [← hsum p (p + q) (y (p + q)) (hy (p + q))]
    have h := hs p (p + q)
    rw [if_pos (Nat.le_add_right p q), Nat.add_sub_cancel_left] at h
    exact h

/-- The disjoint union of the classes of valid diagrams without arrows is the class of their
disjoint union. -/
theorem juxtAll_map_of (l : List (Diagram Unit)) (hl : ∀ d ∈ l, d.Valid ∧ d.chords = []) :
    juxtAll K o (l.map (of K o)) = of K o (Diagram.juxtAll l) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : ∀ d ∈ t, d.Valid ∧ d.chords = [] := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    change juxt K o (of K o a) (juxtAll K o (t.map (of K o))) = _
    rw [ih ht, juxt_of K o (hl a List.mem_cons_self).1 (valid_juxtAll_nil t ht).1]
    rfl

/-- The term of degree zero of the action of a wiring diagram on sequences whose terms of
degree zero are valid diagrams without arrows is the action of the wiring diagram on the
disjoint union of these diagrams. -/
theorem wire_zero_of_bare {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    {n : ℕ} (x : Fin n → ℕ → Raw K o) (d : Fin n → Diagram Unit)
    (hd : ∀ i, (d i).Valid ∧ (d i).chords = []) (hx : ∀ i, x i 0 = of K o (d i)) :
    wire K o W x 0 = of K o (Diagram.rewire W (Diagram.juxtAll (List.ofFn d))) := by
  have hl : ∀ e ∈ List.ofFn d, e.Valid ∧ e.chords = [] := by
    intro e he
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
    exact hd j
  have h1 : (List.ofFn fun i => x i ((0 : Fin n → ℕ) i)) = (List.ofFn d).map (of K o) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => hx i)
  unfold wire
  rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton, h1, juxtAll_map_of K o _ hl,
    rewire_of K o W (valid_juxtAll_nil _ hl).1]

/-- **Group-like elements are closed under the operations of `𝒜ˢʷ`**: every wiring diagram and
every auxiliary operation of the arrow diagrams on the skeleta of w-tangled foams sends
group-like elements to a group-like element. -/
theorem isGroupLike_op_asw (K : Type*) [Field K] (β : skeletonSig.Op)
    (x : ∀ i : Fin (skeletonSig.dom β).length, (Asw K).Obj ((skeletonSig.dom β).get i))
    (hx : ∀ i, IsGroupLike K false (x i)) : IsGroupLike K false ((Asw K).op β x) := by
  rcases β with D | i
  · have hxs := fun j => (isGroupLike_iff_isSplitLike K false (x j)).1 (hx j)
    refine (isGroupLike_iff_isSplitLike K false _).2
      ⟨?_, isSplitLike_wire K false D.1.2.2 _ fun j => (hxs j).2⟩
    choose d hd h0 hsk hx0 using fun j => (hxs j).1
    have hl : ∀ e ∈ List.ofFn d, e.Valid ∧ e.chords = [] := by
      intro e he
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
      exact ⟨hd j, h0 j⟩
    obtain ⟨hv, hc⟩ := valid_juxtAll_nil _ hl
    refine ⟨Diagram.rewire D.1.2.2 (Diagram.juxtAll (List.ofFn d)), hv.rewire _,
      by rw [chords_rewire]; exact hc, ?_,
      wire_zero_of_bare K false D.1.2.2 (fun j m => (x j m).1) d (fun j => ⟨hd j, h0 j⟩) hx0⟩
    change (Quot.mk _ _ : Skeleton WRel foamAux) =
      Skeleton.rewire D.1.2.2 (Skeleton.juxtAll (D.2.map Subtype.val))
    rw [← Skeleton.rewire_juxtAll_mk_skeleton WRel foamAux D.1.2.2 _ hl]
    have h2 : D.2.map Subtype.val = List.ofFn fun j => (D.2.get j).1 := by
      conv_lhs => rw [← List.ofFn_get (l := D.2)]
      exact List.map_ofFn (f := D.2.get) (g := Subtype.val)
    have h3 : (List.ofFn d).map (fun e : Diagram Unit =>
        (Quot.mk _ (e.skeleton : Diagram Bool) : Skeleton WRel foamAux)) =
        List.ofFn fun j => (D.2.get j).1 :=
      (List.map_ofFn (f := d) (g := fun e : Diagram Unit =>
        (Quot.mk _ (e.skeleton : Diagram Bool) : Skeleton WRel foamAux))).trans
        (congrArg List.ofFn (funext fun j => hsk j))
    exact congrArg (fun l => Skeleton.rewire D.1.2.2 (Skeleton.juxtAll l)) (h3.trans h2.symm)
  · have h := (isGroupLike_iff_isSplitLike K false (x ⟨0, Nat.zero_lt_one⟩)).1
      (hx ⟨0, Nat.zero_lt_one⟩)
    refine (isGroupLike_iff_isSplitLike K false _).2
      ⟨?_, isSplitLike_aux K false (Sum.inl i.1) h.2⟩
    obtain ⟨d, hd, h0, hsk, hx0⟩ := h.1
    obtain ⟨d', hd', h0', h1, h2⟩ := ArrowOp.aux_of_bare (Sum.inl i.1) hd h0
    refine ⟨d', hd', h0', ?_, ?_⟩
    · have hsk' : (Quot.mk _ d.skeleton : Skeleton WRel foamAux) = i.2.1 := hsk
      change (Quot.mk _ _ : Skeleton WRel foamAux) = Skeleton.aux i.1 i.2.1
      rw [← hsk', Skeleton.aux_mk_skeleton WRel foamAux i.1 hd hd' h2]
    · change aux K false (Sum.inl i.1) (x ⟨0, Nat.zero_lt_one⟩ 0).1 = of K false d'
      rw [hx0, aux_of K false _ hd, h1, List.map_singleton, List.sum_singleton, Int.cast_one,
        one_smul]

/-- **Group-like elements are closed under the operations of `𝒜ˢʷᵒ`**: every wiring diagram
and every auxiliary operation of the arrow diagrams on the skeleta of orientable w-tangled
foams, wenjugation among them, sends group-like elements to a group-like element. -/
theorem isGroupLike_op_aswo (K : Type*) [Field K] (β : oSkeletonSig.Op)
    (x : ∀ i : Fin (oSkeletonSig.dom β).length, (Aswo K).Obj ((oSkeletonSig.dom β).get i))
    (hx : ∀ i, IsGroupLike K true (x i)) : IsGroupLike K true ((Aswo K).op β x) := by
  rcases β with D | i
  · have hxs := fun j => (isGroupLike_iff_isSplitLike K true (x j)).1 (hx j)
    refine (isGroupLike_iff_isSplitLike K true _).2
      ⟨?_, isSplitLike_wire K true D.1.2.2 _ fun j => (hxs j).2⟩
    choose d hd h0 hsk hx0 using fun j => (hxs j).1
    have hl : ∀ e ∈ List.ofFn d, e.Valid ∧ e.chords = [] := by
      intro e he
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
      exact ⟨hd j, h0 j⟩
    obtain ⟨hv, hc⟩ := valid_juxtAll_nil _ hl
    refine ⟨Diagram.rewire D.1.2.2 (Diagram.juxtAll (List.ofFn d)), hv.rewire _,
      by rw [chords_rewire]; exact hc, ?_,
      wire_zero_of_bare K true D.1.2.2 (fun j m => (x j m).1) d (fun j => ⟨hd j, h0 j⟩) hx0⟩
    change (Quot.mk _ _ : Skeleton ORel ofoamAux) =
      Skeleton.rewire D.1.2.2 (Skeleton.juxtAll (D.2.map Subtype.val))
    rw [← Skeleton.rewire_juxtAll_mk_skeleton ORel ofoamAux D.1.2.2 _ hl]
    have h2 : D.2.map Subtype.val = List.ofFn fun j => (D.2.get j).1 := by
      conv_lhs => rw [← List.ofFn_get (l := D.2)]
      exact List.map_ofFn (f := D.2.get) (g := Subtype.val)
    have h3 : (List.ofFn d).map (fun e : Diagram Unit =>
        (Quot.mk _ (e.skeleton : Diagram Bool) : Skeleton ORel ofoamAux)) =
        List.ofFn fun j => (D.2.get j).1 :=
      (List.map_ofFn (f := d) (g := fun e : Diagram Unit =>
        (Quot.mk _ (e.skeleton : Diagram Bool) : Skeleton ORel ofoamAux))).trans
        (congrArg List.ofFn (funext fun j => hsk j))
    exact congrArg (fun l => Skeleton.rewire D.1.2.2 (Skeleton.juxtAll l)) (h3.trans h2.symm)
  · have h := (isGroupLike_iff_isSplitLike K true (x ⟨0, Nat.zero_lt_one⟩)).1
      (hx ⟨0, Nat.zero_lt_one⟩)
    refine (isGroupLike_iff_isSplitLike K true _).2
      ⟨?_, isSplitLike_aux K true i.1 h.2⟩
    obtain ⟨d, hd, h0, hsk, hx0⟩ := h.1
    obtain ⟨d', hd', h0', h1, h2⟩ := ArrowOp.aux_of_bare i.1 hd h0
    refine ⟨d', hd', h0', ?_, ?_⟩
    · have hsk' : (Quot.mk _ d.skeleton : Skeleton ORel ofoamAux) = i.2.1 := hsk
      change (Quot.mk _ _ : Skeleton ORel ofoamAux) = Skeleton.aux i.1 i.2.1
      rw [← hsk', Skeleton.aux_mk_skeleton ORel ofoamAux i.1 hd hd' h2]
    · change aux K true i.1 (x ⟨0, Nat.zero_lt_one⟩ 0).1 = of K true d'
      rw [hx0, aux_of K true _ hd, h1, List.map_singleton, List.sum_singleton, Int.cast_one,
        one_smul]

end ArrowSpace

end WFoamB
