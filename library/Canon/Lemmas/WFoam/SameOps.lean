import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.RelSpan.Contract
import Canon.Lemmas.WFoam.RelSpan.Juxt
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscVertex
import Canon.Lemmas.WFoam.Symbol.SkeletonClass

/-!
# The operations on foam diagrams and equality on a skeleton

The operations on foam diagrams respect the equality of diagrams on a skeleton
(`WFoamB.Diagram.Same`): the disjoint union, the action of a wiring diagram, and every auxiliary
operation of the orientable foams on valid diagrams (`WFoamB.same_ofoamAux`), the unzips
included. Since the relations of orientable foams do not change the skeleton up to this equality,
two foam diagrams with the same skeleton of orientable foams have skeleta that are equal on a
skeleton (`WFoamB.Skeleton.same_skeleton_of_mk_eq_orientable`): no wen can be added or removed.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type}

/-- Diagrams that are equal on a skeleton have the same strand starting at every end. -/
theorem Same.strandFrom_eq {d d' : Diagram σ} (h : Same d d') (hd : d.starts.Nodup) (ε : End) :
    d'.strandFrom ε = d.strandFrom ε :=
  (find?_eq_of_perm h.2.2.2.2.1.symm fun _ ha _ hb pa pb =>
    List.inj_on_of_nodup_map hd ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)).symm

/-- Diagrams that are equal on a skeleton have the same strand stopping at every end. -/
theorem Same.strandInto_eq {d d' : Diagram σ} (h : Same d d') (hd : d.stops.Nodup) (ε : End) :
    d'.strandInto ε = d.strandInto ε :=
  (find?_eq_of_perm h.2.2.2.2.1.symm fun _ ha _ hb pa pb =>
    List.inj_on_of_nodup_map hd ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)).symm

/-- Diagrams that are equal on a skeleton have the same directions of the tangle ends. -/
theorem Same.boundary_eq {d d' : Diagram σ} (h : Same d d') : d'.boundary = d.boundary := by
  unfold boundary
  rw [h.1]
  exact List.map_congr_left fun i _ => h.isOut_eq _

/-- Diagrams that are equal on a skeleton have the same marks. -/
theorem Same.mem_marks_iff {d d' : Diagram σ} (h : Same d d') (x : Mark) :
    x ∈ d'.marks ↔ x ∈ d.marks := by
  have h6 := h.2.2.2.2.2
  rw [cycles_eq, cycles_eq] at h6
  have e : ∀ L : List (List Mark), (∃ w ∈ L, x ∈ w) ↔
      ∃ c ∈ L.map (fun w : List Mark => (w : Cycle Mark)), x ∈ c := fun L => by
    simp [Cycle.mem_coe_iff]
  rw [mem_marks, mem_marks, e, e]
  refine or_congr ?_ ?_
  · exact exists_congr fun s => and_congr_left' h.2.2.2.2.1.mem_iff
  · exact exists_congr fun c => and_congr_left' h6.mem_iff

/-- Replacing every mark by a word respects the equality on a skeleton. -/
theorem Same.bindMarks {d d' : Diagram σ} (h : Same d d') (φ : Mark → List Mark) :
    Same (d.bindMarks φ) (d'.bindMarks φ) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _,
    perm_cycles_map (fun _ _ hw => isRotated_flatMap φ hw) h.2.2.2.2.2⟩

/-- Replacing the chords respects the equality on a skeleton. -/
theorem Same.setChords {τ : Type} {d d' : Diagram σ} (h : Same d d') (cs : List τ) :
    Same (d.setChords cs) (d'.setChords cs) :=
  ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Forgetting the chords without marks respects the equality on a skeleton. -/
theorem Same.compact {d d' : Diagram σ} (h : Same d d') : Same d.compact d'.compact := by
  have hu : ((List.range d.chords.length).filter fun c =>
      decide (Mark.over c ∉ d'.marks ∧ Mark.under c ∉ d'.marks)) =
      (List.range d.chords.length).filter fun c =>
        decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks) :=
    List.filter_congr fun c _ => decide_eq_decide.2 (by rw [h.mem_marks_iff, h.mem_marks_iff])
  unfold Diagram.compact
  simp only [h.2.2.2.1, hu]
  rw [mapMarks_eq_bindMarks, mapMarks_eq_bindMarks]
  exact (h.bindMarks _).setChords _

/-- Removing chords respects the equality on a skeleton. -/
theorem Same.removeChords {d d' : Diagram σ} (h : Same d d') (cs : List ℕ) :
    Same (d.removeChords cs) (d'.removeChords cs) := by
  unfold Diagram.removeChords
  refine Same.compact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.map _,
    perm_cycles_map (fun l l' hw => ?_) h.2.2.2.2.2⟩
  obtain ⟨n, rfl⟩ := hw
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take_mod, List.filter_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.filter_append]
  rw [Nat.mod_mod]
  exact List.isRotated_append

/-- The orientation switch respects the equality on a skeleton. -/
theorem Same.switchWith {d d' : Diagram σ} (h : Same d d') (hd : d.strandEnds.Nodup)
    (flip : σ → σ) (ε : End) : Same (d.switch flip ε) (d'.switch flip ε) := by
  have hs : d'.strandAt ε = d.strandAt ε :=
    (find?_eq_of_perm h.2.2.2.2.1.symm fun _ ha _ hb pa pb =>
      eq_of_common_end hd ha hb (of_decide_eq_true pa) (of_decide_eq_true pb)).symm
  unfold Diagram.switch
  rw [hs]
  cases d.strandAt ε with
  | none => exact h
  | some s =>
    rw [h.2.2.2.1]
    exact ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2.1.map _, h.2.2.2.2.2⟩

/-- The deletion of a long strand respects the equality on a skeleton. -/
theorem Same.delete {d d' : Diagram σ} (h : Same d d') (hd : d.strandEnds.Nodup) (ε : End) :
    Same (d.delete ε) (d'.delete ε) := by
  have hs : d'.strandAt ε = d.strandAt ε :=
    (find?_eq_of_perm h.2.2.2.2.1.symm fun _ ha _ hb pa pb =>
      eq_of_common_end hd ha hb (of_decide_eq_true pa) (of_decide_eq_true pb)).symm
  have hE : ∀ {X X' : Diagram σ} (n : ℕ), Same X X' → Same (X.setEnds n) (X'.setEnds n) :=
    fun n hX => ⟨rfl, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1, hX.2.2.2.2.2⟩
  unfold Diagram.delete
  rw [hs, h.1]
  split
  · next i w j _ =>
    split_ifs
    · refine hE _ (Same.mapEnds _ (Same.removeChords ?_ _))
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.erase _, h.2.2.2.2.2⟩
    · exact h
  · exact h
  · exact h
  · exact h

/-- The disjoint union respects the equality on a skeleton. -/
theorem Same.juxt {a a' b b' : Diagram σ} (ha : Same a a') (hb : Same b b') :
    Same (Diagram.juxt a b) (Diagram.juxt a' b') := by
  have h₁ : Same (Diagram.juxt a b) (Diagram.juxt a b') := by
    have := (Context.ofLeft a).same_put hb
    rwa [Context.put_ofLeft, Context.put_ofLeft] at this
  refine h₁.trans ?_
  have := (Context.ofRight b' a.ends a.vertices.length a.caps a.chords.length).same_put ha
  rwa [Context.put_ofRight, ← ha.1, ← ha.2.1, ← ha.2.2.1, ← ha.2.2.2.1,
    Context.put_ofRight] at this

/-- Gluing the last tangle ends in pairs respects the equality on a skeleton of valid
diagrams. -/
theorem Same.contractLast {d d' : Diagram σ} (h : Same d d') (hd : d.Valid) (n m : ℕ) :
    Same (Diagram.contractLast n m d) (Diagram.contractLast n m d') := by
  induction m generalizing d d' with
  | zero => exact h
  | succ m ih => exact ih (h.contract hd.1 _ _) (hd.contract _ _)

/-- The action of a wiring diagram respects the equality on a skeleton of valid diagrams. -/
theorem Same.rewire {d d' : Diagram σ} (h : Same d d') (hd : d.Valid) {ins : List (List Bool)}
    {out : List Bool} (D : WiringDiagram ins out) :
    Same (Diagram.rewire D d) (Diagram.rewire D d') := by
  unfold Diagram.rewire
  rw [h.boundary_eq]
  split_ifs
  · exact ((Same.of_eq rfl).juxt h).contractLast ((valid_ofWiring D).juxt hd) _ _
  · exact h

end Diagram

/-! ### The unzips -/

/-- The orientation switch of foams respects the equality on a skeleton of valid diagrams. -/
theorem same_switchEdge {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid) (ε : End) :
    Same (switchEdge ε d) (switchEdge ε d') :=
  h.switchWith (HasSkeleton.nodup_strandEnds hd.1) not ε

/-- The doubling of an edge respects the equality on a skeleton, with the same two words. -/
theorem same_doubled {d d' : Diagram Bool} (h : Same d d') (v : ℕ) (w : List Mark) :
    Same (doubled v w d).1 (doubled v w d').1 ∧ (doubled v w d').2 = (doubled v w d).2 := by
  unfold doubled
  simp only [h.2.1, h.2.2.2.1, and_true]
  exact (h.bindMarks _).setChords _

/-- The unzip of an edge that starts at the stem of a vertex and runs to another vertex
respects the equality on a skeleton of valid diagrams. -/
theorem same_edgeUnzipFrom {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid) (v : ℕ) :
    Same (edgeUnzipFrom v d) (edgeUnzipFrom v d') := by
  have hd' := h.valid hd
  by_cases hu : ∃ v', EdgeUnzippable v v' d
  · obtain ⟨v', hu⟩ := hu
    have hu' := (h.parityEq.edgeUnzippable_iff hd.1 hd'.1 v v').1 hu
    obtain ⟨hvv, ho1, ho2, hf1, hf2, w, hs, hpar⟩ := hu
    have hu : EdgeUnzippable v v' d := ⟨hvv, ho1, ho2, hf1, hf2, w, hs, hpar⟩
    have hs' := (h.strandFrom_eq (HasSkeleton.nodup_starts hd.1) (End.leg v 0)).trans hs
    rw [edgeUnzipFrom_of hs hu, edgeUnzipFrom_of hs' hu']
    obtain ⟨hX, hw⟩ := same_doubled h v w
    rw [hw]
    refine Same.compact ?_
    have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd.1
    have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.leg v' 0) := by
      rw [strandFrom_doubled, hs]
      rfl
    have hu₁ : EdgeUnzippable v v' (doubled v w d).1 :=
      ⟨hvv, by rw [isOut_doubled, ho1], by rw [isOut_doubled, ho2],
        by rw [strandFrom_doubled, Option.isSome_map]; exact hf1,
        by rw [strandFrom_doubled, Option.isSome_map]; exact hf2, _, hs₁,
        by rw [(wenCount_doubled v w d).1]; exact hpar⟩
    rw [edgeUnzipWith_eq_edgeGlue (by rw [hs₁]; rfl),
      edgeUnzipWith_eq_edgeGlue (by rw [hX.strandFrom_eq hD.nodup_starts, hs₁]; rfl)]
    exact (hX.edgeRest hD v).1.edgeGlue (EdgeCut.of_edgeUnzippable hD hu₁) _ _
  · rw [edgeUnzipFrom_of_not fun v' hv' => hu ⟨v', hv'⟩, edgeUnzipFrom_of_not fun v' hv' =>
      hu ⟨v', (h.parityEq.edgeUnzippable_iff hd.1 hd'.1 v v').2 hv'⟩]
    exact h

/-- The unzip of a capped edge that starts at the stem of a vertex respects the equality on a
skeleton of valid diagrams. -/
theorem same_discUnzipFrom {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid) (v : ℕ) :
    Same (discUnzipFrom v d) (discUnzipFrom v d') := by
  have hd' := h.valid hd
  by_cases hu : ∃ c, DiscUnzippable v c d
  · obtain ⟨c, hu⟩ := hu
    have hu' := (h.parityEq.discUnzippable_iff hd.1 hd'.1 v c).1 hu
    obtain ⟨ho1, ho2, w, hs⟩ := hu
    have hs' := (h.strandFrom_eq (HasSkeleton.nodup_starts hd.1) (End.leg v 0)).trans hs
    rw [discUnzipFrom_of hs ⟨ho1, ho2, w, hs⟩, discUnzipFrom_of hs' hu']
    obtain ⟨hX, hw⟩ := same_doubled h v w
    rw [hw]
    refine Same.compact ?_
    have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd.1
    have hD' : (doubled v w d').1.HasSkeleton := (hasSkeleton_doubled v w d').2 hd'.1
    have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
      rw [strandFrom_doubled, hs]
      rfl
    obtain ⟨x1, h1⟩ : ∃ x, (doubled v w d).1.strandInto (End.leg v 1) = some x :=
      Option.isSome_iff_exists.1 ((isOut_doubled v w d (End.leg v 1)).trans ho1)
    obtain ⟨x2, h2⟩ : ∃ x, (doubled v w d).1.strandInto (End.leg v 2) = some x :=
      Option.isSome_iff_exists.1 ((isOut_doubled v w d (End.leg v 2)).trans ho2)
    rw [discUnzipWith_eq hD hs₁ h1 h2,
      discUnzipWith_eq hD' ((hX.strandFrom_eq hD.nodup_starts _).trans hs₁)
        ((hX.strandInto_eq hD.nodup_stops _).trans h1)
        ((hX.strandInto_eq hD.nodup_stops _).trans h2)]
    exact hX.discGlue v c x1 x2 _ _
  · rw [discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩, discUnzipFrom_of_not fun c hc =>
      hu ⟨c, (h.parityEq.discUnzippable_iff hd.1 hd'.1 v c).2 hc⟩]
    exact h

/-- The unzip of an edge between two vertices respects the equality on a skeleton of valid
diagrams. -/
theorem same_unzip {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid) (ε : End) :
    Same (unzip ε d) (unzip ε d') := by
  unfold unzip
  split
  · next v l =>
    rw [h.strandFrom_eq (HasSkeleton.nodup_starts hd.1), h.strandInto_eq (HasSkeleton.nodup_stops hd.1)]
    split_ifs
    · split
      · exact same_edgeUnzipFrom h hd _
      · split_ifs
        · exact same_edgeUnzipFrom h hd _
        · exact h
      · exact h
    · exact h
  · exact h

/-- The disc unzip respects the equality on a skeleton of valid diagrams. -/
theorem same_discUnzip {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid) (ε : End) :
    Same (discUnzip ε d) (discUnzip ε d') := by
  unfold discUnzip
  split
  · next v l =>
    rw [h.strandFrom_eq (HasSkeleton.nodup_starts hd.1), h.strandInto_eq (HasSkeleton.nodup_stops hd.1), h.2.2.1]
    split_ifs
    · split
      · exact same_discUnzipFrom h hd _
      · next c _ _ _ _ =>
        have hv := (valid_switchEdge (End.leg v 2) _).2 ((valid_switchEdge (End.leg v 1) _).2
          ((valid_switchEdge (End.leg v 0) d).2 hd))
        have hS := same_switchEdge (same_switchEdge (same_switchEdge h hd (End.leg v 0))
          ((valid_switchEdge _ d).2 hd) (End.leg v 1))
          ((valid_switchEdge _ _).2 ((valid_switchEdge _ d).2 hd)) (End.leg v 2)
        have hv' := hS.valid hv
        have hiff := hS.parityEq.discUnzippable_iff hv.1 hv'.1 v c
        simp only
        by_cases hc : DiscUnzippable v c
            (switchEdge (End.leg v 2) (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d)))
        · rw [if_pos hc, if_pos (hiff.1 hc)]
          exact same_switchEdge (same_switchEdge (same_discUnzipFrom hS hv v)
            (valid_discUnzipFrom hv v) _) ((valid_switchEdge _ _).2 (valid_discUnzipFrom hv v)) _
        · rw [if_neg hc, if_neg fun hc' => hc (hiff.2 hc')]
          exact h
      · exact h
    · exact h
  · exact h

/-- The unzip of either sort respects the equality on a skeleton of valid diagrams. -/
theorem same_unzipAt {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid) (ε : End) :
    Same (unzipAt ε d) (unzipAt ε d') := by
  have hu := same_unzip h hd ε
  have key : unzip ε d = d ↔ unzip ε d' = d' := by
    constructor <;> intro e
    · rcases unzip_eq_or_lt (h.valid hd).1 ε with e' | lt
      · exact e'
      · rw [hu.2.1, e, h.2.1] at lt
        exact absurd lt (lt_irrefl _)
    · rcases unzip_eq_or_lt hd.1 ε with e' | lt
      · exact e'
      · rw [← hu.2.1, e, h.2.1] at lt
        exact absurd lt (lt_irrefl _)
  unfold WFoamB.unzipAt
  by_cases e : unzip ε d = d
  · rw [if_pos e, if_pos (key.1 e)]
    exact same_discUnzip h hd ε
  · rw [if_neg e, if_neg fun e' => e (key.2 e')]
    exact hu

/-- **The auxiliary operations of orientable foams respect the equality on a skeleton** of
valid diagrams. -/
theorem same_ofoamAux {d d' : Diagram Bool} (h : Same d d') (hd : d.Valid)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) : Same (ofoamAux i d) (ofoamAux i d') := by
  rcases i with (ε | ε | ε) | u
  · exact same_switchEdge h hd ε
  · exact same_unzipAt h hd ε
  · exact h.delete (HasSkeleton.nodup_strandEnds hd.1) ε
  · change Same (wenjugate d) (wenjugate d')
    unfold wenjugate
    rw [h.2.1, h.2.2.2.1]
    exact Diagram.Same.setVertices _ (h.setChords _)

/-- Foam diagrams that are congruent by the relations of orientable foams and the forgetting of
the crossings have skeleta that are equal on a skeleton. -/
theorem Cong.same_skeleton_orientable {a b : Diagram Bool}
    (h : Cong (fun d d' => ORel d d' ∨ Forget d d') ofoamAux a b) :
    Same (a.proper.skeleton : Diagram Bool) b.proper.skeleton := by
  have hv : ∀ x : Diagram Bool, (x.proper.skeleton : Diagram Bool).Valid :=
    fun x => (valid_proper x).skeleton
  refine h (fun x y => Same (x.proper.skeleton : Diagram Bool) y.proper.skeleton)
    ⟨fun _ => Same.of_eq rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ ?_ ?_
  · rintro x y (hxy | ⟨hx, rfl⟩)
    · rw [proper_of_valid hxy.1, proper_of_valid hxy.2.1]
      exact hxy.same_skeleton
    · rw [proper_of_valid hx, proper_of_valid hx.skeleton, skeleton_skeleton]
      exact Same.of_eq rfl
  · intro x x' y y' h1 h2
    rw [proper_skeleton_properJuxt, proper_skeleton_properJuxt, properJuxt_of_valid (hv x) (hv y),
      properJuxt_of_valid (hv x') (hv y')]
    exact h1.juxt h2
  · intro ins out D x y h1
    rw [proper_skeleton_properOp_rewire, proper_skeleton_properOp_rewire,
      properOp_of_valid (hv x) ((hv x).rewire D), properOp_of_valid (hv y) ((hv y).rewire D)]
    exact h1.rewire (hv x) D
  · intro i x y h1
    have hu : ∀ a : Diagram Bool, a.Valid → (ofoamAux i a).Valid := fun a ha => valid_ofoamAux ha i
    have hc : ∀ a : Diagram Bool, a.Valid → CommutesKept (ofoamAux i) a :=
      fun a ha => commutesKept_ofoamAux ha i
    rw [proper_skeleton_properOp_of_commutesKept hu hc,
      proper_skeleton_properOp_of_commutesKept hu hc,
      properOp_of_valid (hv x) (hu _ (hv x)), properOp_of_valid (hv y) (hu _ (hv y))]
    exact same_ofoamAux h1 (hv x) i

/-- Valid foam diagrams with the same skeleton of orientable foams have skeleta that are equal on
a skeleton. -/
theorem Skeleton.same_skeleton_of_mk_eq_orientable {a b : Diagram Bool} (ha : a.Valid)
    (hb : b.Valid) (h : (Quot.mk _ a : Skeleton ORel ofoamAux) = Quot.mk _ b) :
    Same (a.skeleton : Diagram Bool) b.skeleton := by
  have h' := ((Cong.equivalence _ ofoamAux).eqvGen_iff.1
    (Quot.eqvGen_exact h)).same_skeleton_orientable
  rwa [proper_of_valid ha, proper_of_valid hb] at h'

end WFoamB
