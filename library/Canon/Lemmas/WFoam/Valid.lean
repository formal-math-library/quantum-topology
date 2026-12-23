import Canon.Lemmas.WFoam.Diagram
import Canon.Lemmas.WFoam.WenParity

/-!
# Valid diagrams and the operations on diagrams

A diagram on a foam skeleton is valid when the ends of its strands are the ends of its
skeleton, each once, and every chord has one tail and one head among its marks. This file
shows that the operations on diagrams keep valid diagrams valid:

* the disjoint union (`valid_juxt_iff_right`, `valid_juxt_iff_left`), the gluing of two tangle
  ends (`Diagram.Valid.contract`) and the action of a wiring diagram (`Diagram.Valid.rewire`);
* the orientation switch (`valid_switch`), the change of the types of the vertices
  (`valid_setVertices`) and the deletion of a long strand (`Diagram.Valid.delete`);
* the unzip of an edge between two vertices and of a capped edge, for every distribution of
  the marks of the edge between its two copies (`Diagram.HasSkeleton.edgeUnzipWith`,
  `hasSkeleton_discUnzipWith`, `hasChords_edgeUnzipWith`, `hasChords_discUnzipWith`);
* the unzip of foam diagrams, where every crossing on the doubled edge is doubled and the
  crossings are renumbered (`valid_unzipAt`), hence every auxiliary operation on foam diagrams
  (`valid_foamAux`, `valid_ofoamAux`).

The joining of two strands and the gluing of two tangle ends are also given in closed form
(`Diagram.fuse_of_ne`, `Diagram.fuse_of_eq`, `Diagram.contract_eq_ite`).
-/

namespace WFoamB.Diagram

open List

variable {σ : Type}

/-- The ends of the strands of a diagram are the ends of its skeleton, each once: the first
half of validity. -/
def HasSkeleton (d : Diagram σ) : Prop :=
  d.strandEnds.Perm d.skeletonEnds

/-- Every chord of a diagram has exactly one tail and one head among its marks: the second
half of validity. -/
def HasChords (d : Diagram σ) : Prop :=
  (d.marks.filter (fun x => x ≠ Mark.wen)).Perm
    ((List.range d.chords.length).flatMap (fun c => [Mark.over c, Mark.under c]))

/-- A diagram is valid exactly when it has its skeleton and its chords. -/
theorem valid_iff (d : Diagram σ) : d.Valid ↔ d.HasSkeleton ∧ d.HasChords :=
  Iff.rfl

/-- The ends of a list of strands. -/
def endsOf (L : List Strand) : List End :=
  L.flatMap (fun s => [s.1, s.2.2])

theorem endsOf_perm {L L' : List Strand} (h : L.Perm L') : (endsOf L).Perm (endsOf L') :=
  h.flatMap_right _

@[simp] theorem endsOf_cons (s : Strand) (L : List Strand) :
    endsOf (s :: L) = s.1 :: s.2.2 :: endsOf L := rfl

@[simp] theorem endsOf_nil : endsOf [] = [] := rfl

theorem endsOf_map (f : End → End) (g : List Mark → List Mark) (L : List Strand) :
    endsOf (L.map fun s => (f s.1, g s.2.1, f s.2.2)) = (endsOf L).map f := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [endsOf_cons, ih]

/-- The ends of a skeleton with the given numbers of tangle ends, vertices and caps. -/
def skelEnds (n v c : ℕ) : List End :=
  (List.range n).map End.tangle ++
    (List.range v).flatMap (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) ++
    (List.range c).map End.cap

theorem skeletonEnds_eq (d : Diagram σ) :
    d.skeletonEnds = skelEnds d.ends d.vertices.length d.caps := rfl

theorem End.map_injective {f g h : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hh : Function.Injective h) :
    Function.Injective (End.map f g h) := by
  intro a b hab
  rcases a with i | ⟨v, l⟩ | c <;> rcases b with i' | ⟨v', l'⟩ | c'
  all_goals simp only [End.map] at hab
  · exact congrArg Sum.inl (hf (Sum.inl.inj hab))
  · cases hab
  · cases hab
  · cases hab
  · have h1 := Sum.inl.inj (Sum.inr.inj hab)
    have h2 := Prod.mk.inj h1
    rw [hg h2.1, h2.2]
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) (hh (Sum.inr.inj (Sum.inr.inj hab)))

theorem shift_injective (n v c : ℕ) :
    Function.Injective (End.map (· + n) (· + v) (· + c)) :=
  End.map_injective (fun _ _ h => Nat.add_right_cancel h) (fun _ _ h => Nat.add_right_cancel h)
    (fun _ _ h => Nat.add_right_cancel h)

/-- When the first of two diagrams has its skeleton, their disjoint union has its skeleton
exactly when the second one has. -/
theorem hasSkeleton_juxt_iff_right {a : Diagram σ} (ha : a.HasSkeleton) (b : Diagram σ) :
    (juxt a b).HasSkeleton ↔ b.HasSkeleton := by
  unfold HasSkeleton at ha ⊢
  rw [strandEnds_juxt]
  constructor
  · intro h
    have h1 := (h.trans (skeletonEnds_juxt_perm a b)).trans (ha.symm.append_right _)
    rw [List.perm_append_left_iff] at h1
    exact (List.map_perm_map_iff (shift_injective _ _ _)).1 h1
  · intro h
    exact ((ha.append (h.map _))).trans (skeletonEnds_juxt_perm a b).symm

/-- When the second of two diagrams has its skeleton, their disjoint union has its skeleton
exactly when the first one has. -/
theorem hasSkeleton_juxt_iff_left (a : Diagram σ) {b : Diagram σ} (hb : b.HasSkeleton) :
    (juxt a b).HasSkeleton ↔ a.HasSkeleton := by
  unfold HasSkeleton at hb ⊢
  rw [strandEnds_juxt]
  constructor
  · intro h
    have h1 := (h.trans (skeletonEnds_juxt_perm a b)).trans
      ((hb.map (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps))).symm.append_left _)
    rwa [List.perm_append_right_iff] at h1
  · intro h
    exact ((h.append (hb.map _))).trans (skeletonEnds_juxt_perm a b).symm

/-! ### The chords of a disjoint union -/

theorem Mark.map_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (Mark.map f) := by
  intro a b hab
  rcases a with (a | a) | ⟨⟩ <;> rcases b with (b | b) | ⟨⟩
  all_goals simp only [Mark.map] at hab
  · exact congrArg (fun x => Sum.inl (Sum.inl x)) (hf (Sum.inl.inj (Sum.inl.inj hab)))
  · cases hab
  · cases hab
  · cases hab
  · exact congrArg (fun x => Sum.inl (Sum.inr x)) (hf (Sum.inr.inj (Sum.inl.inj hab)))
  · cases hab
  · cases hab
  · cases hab
  · rfl

theorem Mark.map_eq_wen (f : ℕ → ℕ) (x : Mark) : Mark.map f x = Mark.wen ↔ x = Mark.wen := by
  rcases x with (a | a) | ⟨⟩
  · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
  · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The non-wen marks of a disjoint union. -/
theorem filter_marks_juxt_perm (a b : Diagram σ) :
    ((juxt a b).marks.filter (fun x => x ≠ Mark.wen)).Perm
      (a.marks.filter (fun x => x ≠ Mark.wen) ++
        (b.marks.filter (fun x => x ≠ Mark.wen)).map (Mark.map (· + a.chords.length))) := by
  refine ((marks_juxt_perm a b).filter _).trans ?_
  rw [List.filter_append, List.filter_map]
  refine List.Perm.of_eq ?_
  congr 2
  refine List.filter_congr fun x _ => ?_
  simp [Mark.map_eq_wen]

/-- The list of the tails and heads of the chords of a disjoint union. -/
theorem chordMarks_add (n m : ℕ) :
    (List.range (n + m)).flatMap (fun c => [Mark.over c, Mark.under c]) =
      (List.range n).flatMap (fun c => [Mark.over c, Mark.under c]) ++
        ((List.range m).flatMap (fun c => [Mark.over c, Mark.under c])).map
          (Mark.map (· + n)) := by
  rw [List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun x _ => ?_
  simp [Mark.map, Nat.add_comm]

theorem chords_juxt (a b : Diagram σ) : (juxt a b).chords = a.chords ++ b.chords := rfl

/-- When the first of two diagrams has its chords, their disjoint union has its chords
exactly when the second one has. -/
theorem hasChords_juxt_iff_right {a : Diagram σ} (ha : a.HasChords) (b : Diagram σ) :
    (juxt a b).HasChords ↔ b.HasChords := by
  unfold HasChords at ha ⊢
  rw [chords_juxt, List.length_append, chordMarks_add]
  constructor
  · intro h
    have h1 := ((filter_marks_juxt_perm a b).symm.trans h).trans (ha.symm.append_right _)
    rw [List.perm_append_left_iff] at h1
    exact (List.map_perm_map_iff
      (Mark.map_injective fun _ _ h => Nat.add_right_cancel h)).1 h1
  · intro h
    exact (filter_marks_juxt_perm a b).trans (ha.append (h.map _))

/-- When the second of two diagrams has its chords, their disjoint union has its chords
exactly when the first one has. -/
theorem hasChords_juxt_iff_left (a : Diagram σ) {b : Diagram σ} (hb : b.HasChords) :
    (juxt a b).HasChords ↔ a.HasChords := by
  unfold HasChords at hb ⊢
  rw [chords_juxt, List.length_append, chordMarks_add]
  constructor
  · intro h
    have h1 := ((filter_marks_juxt_perm a b).symm.trans h).trans
      ((hb.map (Mark.map (· + a.chords.length))).symm.append_left _)
    rwa [List.perm_append_right_iff] at h1
  · intro h
    exact (filter_marks_juxt_perm a b).trans (h.append (hb.map _))

/-- The disjoint union of a valid diagram with a diagram is valid exactly when the diagram
is. -/
theorem valid_juxt_iff_right {a : Diagram σ} (ha : a.Valid) (b : Diagram σ) :
    (juxt a b).Valid ↔ b.Valid :=
  and_congr (hasSkeleton_juxt_iff_right ha.1 b) (hasChords_juxt_iff_right ha.2 b)

/-- The disjoint union of a diagram with a valid diagram is valid exactly when the diagram
is. -/
theorem valid_juxt_iff_left (a : Diagram σ) {b : Diagram σ} (hb : b.Valid) :
    (juxt a b).Valid ↔ a.Valid :=
  and_congr (hasSkeleton_juxt_iff_left a hb.1) (hasChords_juxt_iff_left a hb.2)

/-! ### Starts and stops of the strands -/

/-- The ends at which the strands of a diagram start. -/
def starts (d : Diagram σ) : List End :=
  d.strands.map fun s => s.1

/-- The ends at which the strands of a diagram stop. -/
def stops (d : Diagram σ) : List End :=
  d.strands.map fun s => s.2.2

theorem count_endsOf (e : End) (L : List Strand) :
    (endsOf L).count e = (L.map fun s => s.1).count e + (L.map fun s => s.2.2).count e := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [endsOf_cons, List.map_cons, List.count_cons, ih]
    omega

theorem count_strandEnds (e : End) (d : Diagram σ) :
    d.strandEnds.count e = d.starts.count e + d.stops.count e :=
  count_endsOf e d.strands

theorem strandFrom_isSome_iff {d : Diagram σ} {ε : End} :
    (d.strandFrom ε).isSome ↔ ε ∈ d.starts := by
  unfold strandFrom starts
  rw [List.find?_isSome]
  simp only [decide_eq_true_eq, List.mem_map]

theorem strandInto_isSome_iff {d : Diagram σ} {ε : End} :
    (d.strandInto ε).isSome ↔ ε ∈ d.stops := by
  unfold strandInto stops
  rw [List.find?_isSome]
  simp only [decide_eq_true_eq, List.mem_map]

theorem isOut_iff {d : Diagram σ} {ε : End} : d.isOut ε = true ↔ ε ∈ d.stops :=
  strandInto_isSome_iff

/-! ### Joining two strands -/

theorem vertices_fuse (ε : End) (d : Diagram σ) : (fuse ε d).vertices = d.vertices := by
  unfold fuse
  split <;> (try split_ifs) <;> rfl

theorem caps_fuse (ε : End) (d : Diagram σ) : (fuse ε d).caps = d.caps := by
  unfold fuse
  split <;> (try split_ifs) <;> rfl

theorem chords_fuse (ε : End) (d : Diagram σ) : (fuse ε d).chords = d.chords := by
  unfold fuse
  split <;> (try split_ifs) <;> rfl

/-- Joining the strand that stops at `ε` to the strand that starts there removes one start
and one stop at `ε`. -/
theorem count_fuse {ε : End} {d : Diagram σ} (h1 : ε ∈ d.stops) (h2 : ε ∈ d.starts) (e : End) :
    (fuse ε d).starts.count e + (if e = ε then 1 else 0) = d.starts.count e ∧
      (fuse ε d).stops.count e + (if e = ε then 1 else 0) = d.stops.count e := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2 h1)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 h2)
  have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
  have hxe : x.2.2 = ε := by simpa using List.find?_some hx
  have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
  have hye : y.1 = ε := by simpa using List.find?_some hy
  have hp1 : d.strands.Perm (x :: d.strands.erase x) := List.perm_cons_erase hxm
  unfold fuse
  rw [hx, hy]
  simp only
  unfold starts stops
  by_cases hxy : x = y
  · rw [if_pos hxy]
    subst hxy
    simp only [setStrands, setLoops, strands_mk]
    have c1 := (hp1.map fun s : Strand => s.1).count_eq e
    have c2 := (hp1.map fun s : Strand => s.2.2).count_eq e
    simp only [List.map_cons, List.count_cons, hxe, hye, beq_iff_eq] at c1 c2
    constructor
    · rw [c1]
      by_cases h : e = ε
      · subst h
        simp
      · have h' : ¬ε = e := fun h' => h h'.symm
        simp [h, h']
    · rw [c2]
      by_cases h : e = ε
      · subst h
        simp
      · have h' : ¬ε = e := fun h' => h h'.symm
        simp [h, h']
  · rw [if_neg hxy]
    have hym' : y ∈ d.strands.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hym
    have hp2 : (d.strands.erase x).Perm (y :: (d.strands.erase x).erase y) :=
      List.perm_cons_erase hym'
    have hp : d.strands.Perm (x :: y :: (d.strands.erase x).erase y) :=
      hp1.trans (hp2.cons x)
    simp only [setStrands, strands_mk]
    have c1 := (hp.map fun s : Strand => s.1).count_eq e
    have c2 := (hp.map fun s : Strand => s.2.2).count_eq e
    simp only [List.map_cons, List.count_cons, hxe, hye, beq_iff_eq] at c1 c2 ⊢
    constructor
    · rw [c1]
      by_cases h : e = ε
      · subst h
        simp only [if_true]
        omega
      · have h' : ¬ε = e := fun h' => h h'.symm
        simp only [h, h', if_false]
        omega
    · rw [c2]
      by_cases h : e = ε
      · subst h
        simp only [if_true]
      · have h' : ¬ε = e := fun h' => h h'.symm
        simp only [h, h', if_false]

/-- The marks carried by a list of strands and a list of closed components. -/
def marksOf (L : List Strand) (loops : List (List Mark)) : List Mark :=
  (L.map (fun s => s.2.1) ++ loops).flatten

theorem marks_eq (d : Diagram σ) : d.marks = marksOf d.strands d.loops := rfl

theorem marksOf_cons (s : Strand) (L : List Strand) (loops : List (List Mark)) :
    marksOf (s :: L) loops = s.2.1 ++ marksOf L loops := rfl

theorem marksOf_perm {L L' : List Strand} (h : L.Perm L') (loops : List (List Mark)) :
    (marksOf L loops).Perm (marksOf L' loops) :=
  ((h.map _).append_right _).flatten

theorem marksOf_cons_loop (L : List Strand) (w : List Mark) (loops : List (List Mark)) :
    (marksOf L (w :: loops)).Perm (w ++ marksOf L loops) := by
  unfold marksOf
  simp only [List.flatten_append, List.flatten_cons]
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

/-- Joining two strands keeps the marks. -/
theorem marks_fuse_perm (ε : End) (d : Diagram σ) : (fuse ε d).marks.Perm d.marks := by
  unfold fuse
  split
  · rename_i x y hx hy
    have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
    have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
    have hp1 : d.strands.Perm (x :: d.strands.erase x) := List.perm_cons_erase hxm
    by_cases hxy : x = y
    · rw [if_pos hxy]
      rw [marks_eq, marks_eq]
      simp only [setStrands, setLoops, strands_mk, loops_mk]
      exact (marksOf_cons_loop _ _ _).trans (marksOf_perm hp1 _).symm
    · rw [if_neg hxy]
      have hym' : y ∈ d.strands.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hym
      have hp : d.strands.Perm (x :: y :: (d.strands.erase x).erase y) :=
        hp1.trans ((List.perm_cons_erase hym').cons x)
      rw [marks_eq, marks_eq]
      simp only [setStrands, strands_mk, loops_mk]
      refine List.Perm.trans (List.Perm.of_eq ?_) (marksOf_perm hp _).symm
      rw [marksOf_cons, marksOf_cons, marksOf_cons, List.append_assoc]
  · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- Two diagrams with the same marks and the same number of chords have their chords
together. -/
theorem hasChords_congr {τ : Type} {d : Diagram σ} {d' : Diagram τ} (hm : d'.marks.Perm d.marks)
    (hc : d'.chords.length = d.chords.length) : d'.HasChords ↔ d.HasChords := by
  unfold HasChords
  rw [hc]
  exact ⟨fun h => (hm.filter _).symm.trans h, fun h => (hm.filter _).trans h⟩

theorem hasChords_fuse (ε : End) (d : Diagram σ) : (fuse ε d).HasChords ↔ d.HasChords :=
  hasChords_congr (marks_fuse_perm ε d) (by rw [chords_fuse])

/-! ### Renaming the ends -/

theorem strandEnds_mapEnds (f : End → End) (d : Diagram σ) :
    (d.mapEnds f).strandEnds = d.strandEnds.map f :=
  endsOf_map f id d.strands

theorem starts_mapEnds (f : End → End) (d : Diagram σ) :
    (d.mapEnds f).starts = d.starts.map f := by
  simp [starts, mapEnds]

theorem stops_mapEnds (f : End → End) (d : Diagram σ) :
    (d.mapEnds f).stops = d.stops.map f := by
  simp [stops, mapEnds]

theorem marks_mapEnds' (f : End → End) (d : Diagram σ) : (d.mapEnds f).marks = d.marks := by
  unfold marks words mapEnds
  simp only [setStrands, strands_mk, loops_mk, List.map_map]
  rfl

/-! ### Reversing an edge -/

theorem endsOf_map_perm (g : Strand → Strand) (L : List Strand)
    (h : ∀ t ∈ L, [(g t).1, (g t).2.2].Perm [t.1, t.2.2]) :
    (endsOf (L.map g)).Perm (endsOf L) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons t L ih =>
    have h1 := h t List.mem_cons_self
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact h1.append h2

theorem marksOf_map_perm (g : Strand → Strand) (L : List Strand) (loops : List (List Mark))
    (h : ∀ t ∈ L, (g t).2.1.Perm t.2.1) :
    (marksOf (L.map g) loops).Perm (marksOf L loops) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons t L ih =>
    have h1 := h t List.mem_cons_self
    have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact h1.append h2

/-- Reversing an edge keeps the skeleton. -/
theorem hasSkeleton_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (switch flip ε d).HasSkeleton ↔ d.HasSkeleton := by
  unfold switch
  split
  · exact Iff.rfl
  · rename_i s hs
    unfold HasSkeleton
    have h1 : ((d.setStrands (d.strands.map fun t =>
        if t = s then (s.2.2, s.2.1.reverse, s.1) else t)).setChords
        (d.chords.zipIdx.map fun a =>
          if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else flip a.1)).strandEnds.Perm
        d.strandEnds := by
      refine endsOf_map_perm _ _ fun t _ => ?_
      by_cases h : t = s
      · rw [if_pos h, h]
        exact List.Perm.swap _ _ _
      · rw [if_neg h]
    exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩

/-- Reversing an edge keeps the chords. -/
theorem hasChords_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (switch flip ε d).HasChords ↔ d.HasChords := by
  unfold switch
  split
  · exact Iff.rfl
  · rename_i s hs
    refine hasChords_congr ?_ (by simp)
    refine marksOf_map_perm _ _ _ fun t _ => ?_
    by_cases h : t = s
    · rw [if_pos h, h]
      exact List.reverse_perm _
    · rw [if_neg h]

/-- Reversing an edge of a valid diagram gives a valid diagram. -/
theorem valid_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (switch flip ε d).Valid ↔ d.Valid :=
  and_congr (hasSkeleton_switch flip ε d) (hasChords_switch flip ε d)

/-- Changing the types of the vertices keeps a diagram valid. -/
theorem valid_setVertices (d : Diagram σ) (vs : List Bool) (h : vs.length = d.vertices.length) :
    (d.setVertices vs).Valid ↔ d.Valid := by
  unfold Valid skeletonEnds
  simp only [setVertices, vertices_mk, ends_mk, caps_mk, chords_mk, h]
  exact Iff.rfl

/-! ### Renumbering after the removal of two numbers -/

theorem shiftDown_pair (i j k : ℕ) :
    shiftDown [i, j] k = k - ((if i < k then 1 else 0) + (if j < k then 1 else 0)) := by
  unfold shiftDown
  by_cases h1 : i < k <;> by_cases h2 : j < k <;> simp [List.filter, h1, h2]

theorem shiftDown_single (v k : ℕ) : shiftDown [v] k = k - (if v < k then 1 else 0) := by
  unfold shiftDown
  by_cases h1 : v < k <;> simp [List.filter, h1]

theorem mem_erase_erase_range {n i j k : ℕ} :
    k ∈ ((List.range n).erase i).erase j ↔ k ≠ j ∧ k ≠ i ∧ k < n := by
  rw [(List.nodup_range.erase i).mem_erase_iff, List.nodup_range.mem_erase_iff, List.mem_range]

/-- The numbers below `n` other than `i` and `j`, renumbered in order, are the numbers below
`n - 2`. -/
theorem map_shiftDown_pair_perm {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ((((List.range n).erase i).erase j).map (shiftDown [i, j])).Perm (List.range (n - 2)) := by
  have hnd : (((List.range n).erase i).erase j).Nodup := (List.nodup_range.erase i).erase j
  have hinj : ∀ x ∈ ((List.range n).erase i).erase j, ∀ y ∈ ((List.range n).erase i).erase j,
      shiftDown [i, j] x = shiftDown [i, j] y → x = y := by
    intro x hx y hy h
    rw [mem_erase_erase_range] at hx hy
    rw [shiftDown_pair, shiftDown_pair] at h
    split_ifs at h <;> omega
  refine (List.perm_ext_iff_of_nodup (hnd.map_on hinj) List.nodup_range).2 fun a => ?_
  rw [List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_erase_erase_range] at hk
    rw [shiftDown_pair]
    split_ifs <;> omega
  · intro ha
    rcases Nat.lt_or_ge i j with h | h
    · by_cases h1 : a < i
      · refine ⟨a, mem_erase_erase_range.2 ⟨by omega, by omega, by omega⟩, ?_⟩
        rw [shiftDown_pair]
        split_ifs <;> omega
      · by_cases h2 : a + 1 < j
        · refine ⟨a + 1, mem_erase_erase_range.2 ⟨by omega, by omega, by omega⟩, ?_⟩
          rw [shiftDown_pair]
          split_ifs <;> omega
        · refine ⟨a + 2, mem_erase_erase_range.2 ⟨by omega, by omega, by omega⟩, ?_⟩
          rw [shiftDown_pair]
          split_ifs <;> omega
    · by_cases h1 : a < j
      · refine ⟨a, mem_erase_erase_range.2 ⟨by omega, by omega, by omega⟩, ?_⟩
        rw [shiftDown_pair]
        split_ifs <;> omega
      · by_cases h2 : a + 1 < i
        · refine ⟨a + 1, mem_erase_erase_range.2 ⟨by omega, by omega, by omega⟩, ?_⟩
          rw [shiftDown_pair]
          split_ifs <;> omega
        · refine ⟨a + 2, mem_erase_erase_range.2 ⟨by omega, by omega, by omega⟩, ?_⟩
          rw [shiftDown_pair]
          split_ifs <;> omega

/-- The numbers below `n` other than `v`, renumbered in order, are the numbers below
`n - 1`. -/
theorem map_shiftDown_single_perm {n v : ℕ} (hv : v < n) :
    (((List.range n).erase v).map (shiftDown [v])).Perm (List.range (n - 1)) := by
  have hnd : ((List.range n).erase v).Nodup := List.nodup_range.erase v
  have hmem : ∀ k, k ∈ (List.range n).erase v ↔ k ≠ v ∧ k < n := fun k => by
    rw [List.nodup_range.mem_erase_iff, List.mem_range]
  have hinj : ∀ x ∈ (List.range n).erase v, ∀ y ∈ (List.range n).erase v,
      shiftDown [v] x = shiftDown [v] y → x = y := by
    intro x hx y hy h
    rw [hmem] at hx hy
    rw [shiftDown_single, shiftDown_single] at h
    split_ifs at h <;> omega
  refine (List.perm_ext_iff_of_nodup (hnd.map_on hinj) List.nodup_range).2 fun a => ?_
  rw [List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hmem] at hk
    rw [shiftDown_single]
    split_ifs <;> omega
  · intro ha
    by_cases h1 : a < v
    · refine ⟨a, (hmem a).2 ⟨by omega, by omega⟩, ?_⟩
      rw [shiftDown_single]
      split_ifs <;> omega
    · refine ⟨a + 1, (hmem _).2 ⟨by omega, by omega⟩, ?_⟩
      rw [shiftDown_single]
      split_ifs <;> omega

/-! ### Skeleta with listed tangle ends or vertices -/

/-- The ends of a skeleton whose tangle ends and vertices are those listed. -/
def skelEndsOn (T V : List ℕ) (c : ℕ) : List End :=
  T.map End.tangle ++ V.flatMap (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) ++
    (List.range c).map End.cap

theorem skelEnds_eq_on (n v c : ℕ) :
    skelEnds n v c = skelEndsOn (List.range n) (List.range v) c := rfl

theorem skelEndsOn_perm {T T' V V' : List ℕ} (h : T.Perm T') (h' : V.Perm V') (c : ℕ) :
    (skelEndsOn T V c).Perm (skelEndsOn T' V' c) :=
  ((h.map _).append (h'.flatMap_right _)).append_right _

theorem map_skelEndsOn (f g : ℕ → ℕ) (T V : List ℕ) (c : ℕ) :
    (skelEndsOn T V c).map (End.map f g id) = skelEndsOn (T.map f) (V.map g) c := by
  unfold skelEndsOn
  simp only [List.map_append, List.map_map, List.map_flatMap, List.flatMap_map]
  rfl

/-! ### Gluing two tangle ends -/

theorem mem_skeletonEnds_tangle {d : Diagram σ} {k : ℕ} (hk : k < d.ends) :
    End.tangle k ∈ d.skeletonEnds := by
  unfold skeletonEnds
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

theorem count_starts_add_stops {d : Diagram σ} (hd : d.HasSkeleton) (e : End) :
    d.starts.count e + d.stops.count e = d.skeletonEnds.count e := by
  rw [← count_strandEnds]
  exact hd.count_eq e

/-- Gluing two tangle ends keeps the skeleton. -/
theorem HasSkeleton.contract {d : Diagram σ} (hd : d.HasSkeleton) (i j : ℕ) :
    (Diagram.contract i j d).HasSkeleton := by
  unfold Diagram.contract
  split_ifs with h
  · obtain ⟨hi, hj, hij, hout⟩ := h
    simp only
    set φ : End → End := End.map (fun k => if k = j then i else k) id id with hφ
    set ψ : End → End := End.map (shiftDown [i, j]) id id with hψ
    have hone : ∀ k, k < d.ends → d.skeletonEnds.count (End.tangle k) = 1 := fun k hk =>
      List.count_eq_one_of_mem (nodup_skeletonEnds d) (mem_skeletonEnds_tangle hk)
    have hφi : φ (End.tangle i) = End.tangle i := by
      simp only [hφ, End.map]
      split_ifs <;> rfl
    have hφj : φ (End.tangle j) = End.tangle i := by
      simp [hφ, End.map]
    have hA : End.tangle i ∈ (d.mapEnds φ).stops ∧ End.tangle i ∈ (d.mapEnds φ).starts := by
      rw [stops_mapEnds, starts_mapEnds]
      by_cases ho : d.isOut (End.tangle i) = true
      · have hoj : ¬d.isOut (End.tangle j) = true := fun h' => hout (ho.trans h'.symm)
        have h1 : End.tangle i ∈ d.stops := isOut_iff.1 ho
        have h2 : End.tangle j ∉ d.stops := fun h' => hoj (isOut_iff.2 h')
        have h3 : End.tangle j ∈ d.starts := by
          have hc := count_starts_add_stops hd (End.tangle j)
          rw [hone j hj, List.count_eq_zero_of_not_mem h2] at hc
          exact List.count_pos_iff.1 (by omega)
        exact ⟨List.mem_map.2 ⟨_, h1, hφi⟩, List.mem_map.2 ⟨_, h3, hφj⟩⟩
      · have hoj : d.isOut (End.tangle j) = true := by
          cases h' : d.isOut (End.tangle j) with
          | true => rfl
          | false =>
            exact absurd ((Bool.eq_false_iff.2 ho).trans h'.symm) hout
        have h1 : End.tangle j ∈ d.stops := isOut_iff.1 hoj
        have h2 : End.tangle i ∉ d.stops := fun h' => ho (isOut_iff.2 h')
        have h3 : End.tangle i ∈ d.starts := by
          have hc := count_starts_add_stops hd (End.tangle i)
          rw [hone i hi, List.count_eq_zero_of_not_mem h2] at hc
          exact List.count_pos_iff.1 (by omega)
        exact ⟨List.mem_map.2 ⟨_, h1, hφj⟩, List.mem_map.2 ⟨_, h3, hφi⟩⟩
    have hT : (List.range d.ends).Perm
        (i :: j :: ((List.range d.ends).erase i).erase j) :=
      (List.perm_cons_erase (List.mem_range.2 hi)).trans
        ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hij)).2
          (List.mem_range.2 hj))).cons i)
    have hTφ : (((List.range d.ends).erase i).erase j).map (fun k => if k = j then i else k) =
        ((List.range d.ends).erase i).erase j := by
      conv_rhs => rw [← List.map_id (((List.range d.ends).erase i).erase j)]
      refine List.map_congr_left fun k hk => ?_
      rw [mem_erase_erase_range] at hk
      rw [if_neg hk.1]
      rfl
    have hR : ∀ e, (d.skeletonEnds.map φ).count e = (if e = End.tangle i then 2 else 0) +
        (skelEndsOn (((List.range d.ends).erase i).erase j)
          (List.range d.vertices.length) d.caps).count e := by
      intro e
      have h1 : (d.skeletonEnds.map φ).Perm
          ((skelEndsOn (i :: j :: ((List.range d.ends).erase i).erase j)
            (List.range d.vertices.length) d.caps).map φ) :=
        (skelEndsOn_perm hT (List.Perm.refl _) _).map φ
      rw [h1.count_eq, hφ, map_skelEndsOn, List.map_cons, List.map_cons, hTφ, List.map_id]
      simp only [skelEndsOn, List.map_cons, List.cons_append, List.count_cons, if_true,
        beq_iff_eq]
      by_cases he : e = End.tangle i
      · subst he
        simp
        omega
      · have he' : ¬End.tangle i = e := fun h' => he h'.symm
        simp [he, he']
    have hB : (fuse (End.tangle i) (d.mapEnds φ)).strandEnds.Perm
        (skelEndsOn (((List.range d.ends).erase i).erase j)
          (List.range d.vertices.length) d.caps) := by
      rw [List.perm_iff_count]
      intro e
      have hc := count_fuse hA.1 hA.2 e
      have hc' := count_strandEnds e (d.mapEnds φ)
      rw [strandEnds_mapEnds, (hd.map φ).count_eq, hR e] at hc'
      rw [count_strandEnds]
      split_ifs at hc hc' <;> omega
    unfold HasSkeleton
    have hsk : (((fuse (End.tangle i) (d.mapEnds φ)).mapEnds ψ).setEnds (d.ends - 2)).skeletonEnds =
        skelEnds (d.ends - 2) d.vertices.length d.caps := by
      rw [skeletonEnds_eq]
      have hv : (((fuse (End.tangle i) (d.mapEnds φ)).mapEnds ψ).setEnds
          (d.ends - 2)).vertices = d.vertices := (vertices_fuse _ _).trans rfl
      have hc : (((fuse (End.tangle i) (d.mapEnds φ)).mapEnds ψ).setEnds
          (d.ends - 2)).caps = d.caps := (caps_fuse _ _).trans rfl
      rw [hv, hc]
      rfl
    rw [hsk]
    have hse : (((fuse (End.tangle i) (d.mapEnds φ)).mapEnds ψ).setEnds (d.ends - 2)).strandEnds =
        (fuse (End.tangle i) (d.mapEnds φ)).strandEnds.map ψ :=
      strandEnds_mapEnds ψ _
    rw [hse]
    refine (hB.map ψ).trans ?_
    rw [hψ, map_skelEndsOn, List.map_id, skelEnds_eq_on]
    exact skelEndsOn_perm (map_shiftDown_pair_perm hi hj hij) (List.Perm.refl _) _
  · exact hd

/-- Gluing two tangle ends keeps the chords. -/
theorem hasChords_contract (i j : ℕ) (d : Diagram σ) :
    (Diagram.contract i j d).HasChords ↔ d.HasChords := by
  unfold Diagram.contract
  split_ifs with h
  · refine hasChords_congr ?_ ?_
    · refine (List.Perm.of_eq (marks_mapEnds' _ _)).trans ?_
      exact (marks_fuse_perm _ _).trans (List.Perm.of_eq (marks_mapEnds' _ _))
    · exact congrArg List.length (chords_fuse _ _)
  · exact Iff.rfl

/-- Gluing two tangle ends keeps a valid diagram valid. -/
theorem Valid.contract {d : Diagram σ} (hd : d.Valid) (i j : ℕ) :
    (Diagram.contract i j d).Valid :=
  ⟨HasSkeleton.contract hd.1 i j, (hasChords_contract i j d).2 hd.2⟩

/-- Gluing the last tangle ends in pairs keeps a valid diagram valid. -/
theorem Valid.contractLast {d : Diagram σ} (hd : d.Valid) (n m : ℕ) :
    (Diagram.contractLast n m d).Valid := by
  induction m generalizing d with
  | zero => exact hd
  | succ m ih => exact ih (hd.contract _ _)

/-! ### Wiring diagrams -/

/-- The diagram of a wiring diagram is valid. -/
theorem valid_ofWiring {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    (ofWiring D : Diagram σ).Valid := by
  constructor
  · show (endsOf (D.starts.map fun p => (End.tangle p.1, [], End.tangle (D.pair p).1))).Perm
      (skelEnds (wireStops ins out).length 0 0)
    have hstops : (D.starts.map D.pair).Perm
        ((List.finRange (wireStops ins out).length).filter
          fun p => (wireStops ins out)[p]) := by
      have hinj : Function.Injective D.pair := fun a b hab => by
        rw [← (D.isPairing a).1, hab, (D.isPairing b).1]
      have hnd : D.starts.Nodup := (List.nodup_finRange _).filter _
      refine (List.perm_ext_iff_of_nodup (hnd.map hinj)
        ((List.nodup_finRange _).filter _)).2 fun q => ?_
      simp only [WiringDiagram.starts, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, Bool.not_eq_true']
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [(D.isPairing p).2, hp]
        rfl
      · intro hq
        exact ⟨D.pair q, by rw [(D.isPairing q).2, hq]; rfl, (D.isPairing q).1⟩
    have hall : (D.starts ++ D.starts.map D.pair).Perm
        (List.finRange (wireStops ins out).length) := by
      refine (hstops.append_left _).trans ?_
      have h := List.filter_append_perm (fun p : Fin (wireStops ins out).length =>
        !(wireStops ins out)[p]) (List.finRange (wireStops ins out).length)
      refine List.Perm.trans (List.Perm.of_eq ?_) h
      unfold WiringDiagram.starts
      congr 1
      refine List.filter_congr fun p _ => ?_
      simp
    rw [List.perm_iff_count]
    intro e
    rw [count_endsOf]
    simp only [List.map_map]
    have h2 := ((hall.map fun p : Fin (wireStops ins out).length => End.tangle p.1).count_eq e)
    rw [List.map_append, List.count_append, List.map_map] at h2
    have h3 : (List.finRange (wireStops ins out).length).map
        (fun p : Fin (wireStops ins out).length => End.tangle p.1) =
        skelEnds (wireStops ins out).length 0 0 := by
      unfold skelEnds
      simp only [List.range_zero, List.flatMap_nil, List.map_nil, List.append_nil]
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    rw [h3] at h2
    exact h2
  · show ((ofWiring D : Diagram σ).marks.filter fun x => x ≠ Mark.wen).Perm _
    have hm : (ofWiring D : Diagram σ).marks = [] := by
      unfold marks words ofWiring
      simp only [strands_mk, loops_mk, List.map_map]
      rw [List.flatten_eq_nil_iff]
      intro l hl
      rcases List.mem_append.1 hl with h | h
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
        rfl
      · exact List.eq_of_mem_replicate h
    rw [hm]
    exact List.Perm.refl _

/-- The action of a wiring diagram keeps a valid diagram valid. -/
theorem Valid.rewire {d : Diagram σ} (hd : d.Valid) {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) : (Diagram.rewire D d).Valid := by
  unfold Diagram.rewire
  split_ifs
  · exact ((valid_ofWiring D).juxt hd).contractLast _ _
  · exact hd

/-! ### Unzipping an edge between two vertices -/

theorem leg_inj {v v' : ℕ} {l l' : Leg} : End.leg v l = End.leg v' l' ↔ v = v' ∧ l = l' :=
  ⟨fun h => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)), fun h => by rw [h.1, h.2]⟩

theorem leg_ne_cap (v : ℕ) (l : Leg) (c : ℕ) : End.leg v l ≠ End.cap c :=
  fun h => Sum.inl_ne_inr (Sum.inr.inj h)

theorem mem_skelEndsOn_leg {T V : List ℕ} {c v : ℕ} {l : Leg} :
    End.leg v l ∈ skelEndsOn T V c → v ∈ V := by
  unfold skelEndsOn
  intro h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨k, -, hk⟩ := List.mem_map.1 h
      exact absurd hk Sum.inl_ne_inr
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, leg_inj, List.mem_nil_iff, or_false] at h
      rcases h with h | h | h <;> exact h.1 ▸ ha
  · obtain ⟨k, -, hk⟩ := List.mem_map.1 h
    exact absurd hk.symm (leg_ne_cap _ _ _)

theorem lt_of_leg_mem_skeletonEnds {d : Diagram σ} {v : ℕ} {l : Leg}
    (h : End.leg v l ∈ d.skeletonEnds) : v < d.vertices.length := by
  rw [skeletonEnds_eq, skelEnds_eq_on] at h
  exact List.mem_range.1 (mem_skelEndsOn_leg h)

theorem mem_strandEnds_of_mem_starts {d : Diagram σ} {e : End} (h : e ∈ d.starts) :
    e ∈ d.strandEnds := by
  have h1 := count_strandEnds e d
  have h2 := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by omega)

theorem mem_strandEnds_of_mem_stops {d : Diagram σ} {e : End} (h : e ∈ d.stops) :
    e ∈ d.strandEnds := by
  have h1 := count_strandEnds e d
  have h2 := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by omega)

/-- The starts and stops of a list of strands from which one strand is removed. -/
theorem count_erase_strand {L : List Strand} {s : Strand} (hs : s ∈ L) (e : End) :
    ((L.erase s).map fun t => t.1).count e + (if e = s.1 then 1 else 0) =
        (L.map fun t => t.1).count e ∧
      ((L.erase s).map fun t => t.2.2).count e + (if e = s.2.2 then 1 else 0) =
        (L.map fun t => t.2.2).count e := by
  have hp := List.perm_cons_erase hs
  have c1 := (hp.map fun t : Strand => t.1).count_eq e
  have c2 := (hp.map fun t : Strand => t.2.2).count_eq e
  simp only [List.map_cons, List.count_cons, beq_iff_eq] at c1 c2
  constructor
  · rw [c1]
    by_cases h : e = s.1
    · subst h
      simp
    · have h' : ¬s.1 = e := fun h' => h h'.symm
      simp [h, h']
  · rw [c2]
    by_cases h : e = s.2.2
    · subst h
      simp
    · have h' : ¬s.2.2 = e := fun h' => h h'.symm
      simp [h, h']

theorem count_cons_ite (e a : End) (L : List End) :
    (a :: L).count e = L.count e + (if e = a then 1 else 0) := by
  rw [List.count_cons]
  by_cases h : e = a
  · subst h
    simp
  · have h' : ¬a = e := fun h' => h h'.symm
    simp [h, h']

/-- Unzipping an edge between two vertices keeps the skeleton. -/
theorem hasSkeleton_edgeUnzipWith {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ}
    {w : List Mark} (hvv : v ≠ v') (ho1 : d.isOut (End.leg v 1) = true)
    (ho2 : d.isOut (End.leg v 2) = true) (hf1 : (d.strandFrom (End.leg v' 1)).isSome)
    (hf2 : (d.strandFrom (End.leg v' 2)).isSome)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (wi wo : List Mark) : (Diagram.edgeUnzipWith v v' wi wo d).HasSkeleton := by
  have hvv' : v' ≠ v := Ne.symm hvv
  unfold Diagram.edgeUnzipWith
  rw [hs]
  simp only
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m3 : End.leg v' 1 ∈ d.starts := strandFrom_isSome_iff.1 hf1
  have m4 : End.leg v' 2 ∈ d.starts := strandFrom_isSome_iff.1 hf2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have m6 : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have hvV : v < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds (hd.mem_iff.1 (mem_strandEnds_of_mem_starts m5))
  have hvV' : v' < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds (hd.mem_iff.1 (mem_strandEnds_of_mem_stops m6))
  have hS1 : ∀ e, (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts.count e +
      (if e = End.leg v 0 then 1 else 0) =
      d.starts.count e + (if e = End.leg v 1 then 1 else 0) +
        (if e = End.leg v 2 then 1 else 0) := by
    intro e
    have h : ((d.strands.erase (End.leg v 0, w, End.leg v' 0)).map fun t => t.1).count e +
        (if e = End.leg v 0 then 1 else 0) = (d.strands.map fun t => t.1).count e :=
      (count_erase_strand hsm e).1
    have hst : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts = End.leg v 1 ::
        End.leg v 2 :: (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map (fun t => t.1) :=
      rfl
    rw [hst, count_cons_ite, count_cons_ite]
    unfold starts
    omega
  have hT1 : ∀ e, (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops.count e +
      (if e = End.leg v' 0 then 1 else 0) =
      d.stops.count e + (if e = End.leg v' 1 then 1 else 0) +
        (if e = End.leg v' 2 then 1 else 0) := by
    intro e
    have h : ((d.strands.erase (End.leg v 0, w, End.leg v' 0)).map fun t => t.2.2).count e +
        (if e = End.leg v' 0 then 1 else 0) = (d.strands.map fun t => t.2.2).count e :=
      (count_erase_strand hsm e).2
    have hst : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops = End.leg v' 1 ::
        End.leg v' 2 :: (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map (fun t => t.2.2) :=
      rfl
    rw [hst, count_cons_ite, count_cons_ite]
    unfold stops
    omega
  have hE1 : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).ends = d.ends := rfl
  have hC1 : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).caps = d.caps := rfl
  generalize d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0)) = d₁ at hS1 hT1 hE1 hC1 ⊢
  have p1 : End.leg v 1 ∈ d₁.stops ∧ End.leg v 1 ∈ d₁.starts := by
    have a := hS1 (End.leg v 1)
    have b := hT1 (End.leg v 1)
    have c := List.count_pos_iff.2 m1
    simp [leg_inj, hvv] at a b
    exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩
  have f1 := count_fuse p1.1 p1.2
  have hE2 := (ends_fuse (End.leg v 1) d₁).trans hE1
  have hC2 := (caps_fuse (End.leg v 1) d₁).trans hC1
  generalize fuse (End.leg v 1) d₁ = d₂ at f1 hE2 hC2 ⊢
  have p2 : End.leg v' 1 ∈ d₂.stops ∧ End.leg v' 1 ∈ d₂.starts := by
    have a := hS1 (End.leg v' 1)
    have b := hT1 (End.leg v' 1)
    have a1 := (f1 (End.leg v' 1)).1
    have b1 := (f1 (End.leg v' 1)).2
    have c := List.count_pos_iff.2 m3
    simp [leg_inj, hvv'] at a b a1 b1
    exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩
  have f2 := count_fuse p2.1 p2.2
  have hE3 := (ends_fuse (End.leg v' 1) d₂).trans hE2
  have hC3 := (caps_fuse (End.leg v' 1) d₂).trans hC2
  generalize fuse (End.leg v' 1) d₂ = d₃ at f2 hE3 hC3 ⊢
  have p3 : End.leg v 2 ∈ d₃.stops ∧ End.leg v 2 ∈ d₃.starts := by
    have a := hS1 (End.leg v 2)
    have b := hT1 (End.leg v 2)
    have a1 := (f1 (End.leg v 2)).1
    have b1 := (f1 (End.leg v 2)).2
    have a2 := (f2 (End.leg v 2)).1
    have b2 := (f2 (End.leg v 2)).2
    have c := List.count_pos_iff.2 m2
    simp [leg_inj, hvv] at a b a1 b1 a2 b2
    exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩
  have f3 := count_fuse p3.1 p3.2
  have hE4 := (ends_fuse (End.leg v 2) d₃).trans hE3
  have hC4 := (caps_fuse (End.leg v 2) d₃).trans hC3
  generalize fuse (End.leg v 2) d₃ = d₄ at f3 hE4 hC4 ⊢
  have p4 : End.leg v' 2 ∈ d₄.stops ∧ End.leg v' 2 ∈ d₄.starts := by
    have a := hS1 (End.leg v' 2)
    have b := hT1 (End.leg v' 2)
    have a1 := (f1 (End.leg v' 2)).1
    have b1 := (f1 (End.leg v' 2)).2
    have a2 := (f2 (End.leg v' 2)).1
    have b2 := (f2 (End.leg v' 2)).2
    have a3 := (f3 (End.leg v' 2)).1
    have b3 := (f3 (End.leg v' 2)).2
    have c := List.count_pos_iff.2 m4
    simp [leg_inj, hvv'] at a b a1 b1 a2 b2 a3 b3
    exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩
  have f4 := count_fuse p4.1 p4.2
  have hE5 := (ends_fuse (End.leg v' 2) d₄).trans hE4
  have hC5 := (caps_fuse (End.leg v' 2) d₄).trans hC4
  generalize fuse (End.leg v' 2) d₄ = d₅ at f4 hE5 hC5 ⊢
  have hV : (List.range d.vertices.length).Perm
      (v :: v' :: ((List.range d.vertices.length).erase v).erase v') :=
    (List.perm_cons_erase (List.mem_range.2 hvV)).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne hvv').2 (List.mem_range.2 hvV'))).cons v)
  have hB : d₅.strandEnds.Perm (skelEndsOn (List.range d.ends)
      (((List.range d.vertices.length).erase v).erase v') d.caps) := by
    rw [List.perm_iff_count]
    intro e
    have hsk := (skelEndsOn_perm (List.Perm.refl (List.range d.ends)) hV d.caps).count_eq e
    rw [← skelEnds_eq_on, ← skeletonEnds_eq, ← hd.count_eq e, count_strandEnds] at hsk
    have e1 := hS1 e
    have e2 := hT1 e
    have e3 := f1 e
    have e4 := f2 e
    have e5 := f3 e
    have e6 := f4 e
    rw [count_strandEnds]
    simp only [skelEndsOn, List.flatMap_cons, List.count_append, List.cons_append,
      List.nil_append, count_cons_ite] at hsk ⊢
    omega
  have hlen : ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length =
      d.vertices.length - 2 := by
    rw [List.length_eraseIdx, List.length_eraseIdx]
    have h1 : max v v' < d.vertices.length := max_lt hvV hvV'
    have h2 : min v v' < max v v' := by
      rcases Nat.lt_or_gt_of_ne hvv with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
        exact h
      · rw [min_eq_right h.le, max_eq_left h.le]
        exact h
    rw [if_pos h1, if_pos (by omega)]
    omega
  have hsk : ((d₅.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
      ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))).skeletonEnds =
      skelEnds d₅.ends ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length
        d₅.caps := rfl
  have hse : ((d₅.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
      ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))).strandEnds =
      d₅.strandEnds.map (End.map id (shiftDown [v, v']) id) := strandEnds_mapEnds _ _
  unfold HasSkeleton
  rw [hsk, hse, hE5, hC5, hlen]
  have h9 := hB.map (End.map id (shiftDown [v, v']) id)
  rw [map_skelEndsOn, List.map_id] at h9
  rw [skelEnds_eq_on]
  exact h9.trans (skelEndsOn_perm (List.Perm.refl _) (map_shiftDown_pair_perm hvV hvV' hvv) _)

/-- Unzipping an edge that can be unzipped as an edge between two vertices keeps the
skeleton. -/
theorem HasSkeleton.edgeUnzipWith {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ}
    (hu : EdgeUnzippable v v' d) (wi wo : List Mark) :
    (Diagram.edgeUnzipWith v v' wi wo d).HasSkeleton := by
  obtain ⟨hvv, ho1, ho2, hf1, hf2, w, hs, -⟩ := hu
  exact hasSkeleton_edgeUnzipWith hd hvv ho1 ho2 hf1 hf2 hs wi wo

/-! ### Unzipping a capped edge -/

theorem skelEndsOn_succ (T V : List ℕ) (c : ℕ) :
    skelEndsOn T V (c + 1) = skelEndsOn T V c ++ [End.cap c] := by
  simp only [skelEndsOn, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc]

/-- Unzipping a capped edge keeps the skeleton. -/
theorem hasSkeleton_discUnzipWith {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ}
    {w : List Mark} (ho1 : d.isOut (End.leg v 1) = true) (ho2 : d.isOut (End.leg v 2) = true)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (wi wo : List Mark) : (Diagram.discUnzipWith v c wi wo d).HasSkeleton := by
  unfold Diagram.discUnzipWith
  rw [hs]
  simp only
  have hsm : (End.leg v 0, w, End.cap c) ∈ d.strands := List.mem_of_find?_eq_some hs
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have hvV : v < d.vertices.length :=
    lt_of_leg_mem_skeletonEnds (hd.mem_iff.1 (mem_strandEnds_of_mem_starts m5))
  have hS1 : ∀ e, (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).starts.count e + (if e = End.leg v 0 then 1 else 0) =
      d.starts.count e + (if e = End.leg v 1 then 1 else 0) +
        (if e = End.leg v 2 then 1 else 0) := by
    intro e
    have h : ((d.strands.erase (End.leg v 0, w, End.cap c)).map fun t => t.1).count e +
        (if e = End.leg v 0 then 1 else 0) = (d.strands.map fun t => t.1).count e :=
      (count_erase_strand hsm e).1
    have hst : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).starts = End.leg v 1 ::
        End.leg v 2 :: (d.strands.erase (End.leg v 0, w, End.cap c)).map (fun t => t.1) :=
      rfl
    rw [hst, count_cons_ite, count_cons_ite]
    unfold starts
    omega
  have hT1 : ∀ e, (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).stops.count e =
      d.stops.count e + (if e = End.cap d.caps then 1 else 0) := by
    intro e
    have h : ((d.strands.erase (End.leg v 0, w, End.cap c)).map fun t => t.2.2).count e +
        (if e = End.cap c then 1 else 0) = (d.strands.map fun t => t.2.2).count e :=
      (count_erase_strand hsm e).2
    have hst : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).stops = End.cap c ::
        End.cap d.caps :: (d.strands.erase (End.leg v 0, w, End.cap c)).map (fun t => t.2.2) :=
      rfl
    rw [hst, count_cons_ite, count_cons_ite]
    unfold stops
    omega
  have hE1 : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).ends = d.ends := rfl
  have hC1 : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords).caps = d.caps + 1 := rfl
  generalize mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords = d₁ at hS1 hT1 hE1 hC1 ⊢
  have p1 : End.leg v 1 ∈ d₁.stops ∧ End.leg v 1 ∈ d₁.starts := by
    have a := hS1 (End.leg v 1)
    have b := hT1 (End.leg v 1)
    have c := List.count_pos_iff.2 m1
    simp [leg_inj, leg_ne_cap] at a b
    exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩
  have f1 := count_fuse p1.1 p1.2
  have hE2 := (ends_fuse (End.leg v 1) d₁).trans hE1
  have hC2 := (caps_fuse (End.leg v 1) d₁).trans hC1
  generalize fuse (End.leg v 1) d₁ = d₂ at f1 hE2 hC2 ⊢
  have p2 : End.leg v 2 ∈ d₂.stops ∧ End.leg v 2 ∈ d₂.starts := by
    have a := hS1 (End.leg v 2)
    have b := hT1 (End.leg v 2)
    have a1 := (f1 (End.leg v 2)).1
    have b1 := (f1 (End.leg v 2)).2
    have c := List.count_pos_iff.2 m2
    simp [leg_inj, leg_ne_cap] at a b a1 b1
    exact ⟨List.count_pos_iff.1 (by omega), List.count_pos_iff.1 (by omega)⟩
  have f2 := count_fuse p2.1 p2.2
  have hE3 := (ends_fuse (End.leg v 2) d₂).trans hE2
  have hC3 := (caps_fuse (End.leg v 2) d₂).trans hC2
  generalize fuse (End.leg v 2) d₂ = d₃ at f2 hE3 hC3 ⊢
  have hV : (List.range d.vertices.length).Perm
      (v :: (List.range d.vertices.length).erase v) :=
    List.perm_cons_erase (List.mem_range.2 hvV)
  have hB : d₃.strandEnds.Perm (skelEndsOn (List.range d.ends)
      ((List.range d.vertices.length).erase v) (d.caps + 1)) := by
    rw [List.perm_iff_count]
    intro e
    have hsk := (skelEndsOn_perm (List.Perm.refl (List.range d.ends)) hV d.caps).count_eq e
    rw [← skelEnds_eq_on, ← skeletonEnds_eq, ← hd.count_eq e, count_strandEnds] at hsk
    have e1 := hS1 e
    have e2 := hT1 e
    have e3 := f1 e
    have e4 := f2 e
    rw [count_strandEnds, skelEndsOn_succ]
    simp only [skelEndsOn, List.flatMap_cons, List.count_append, List.cons_append,
      List.nil_append, count_cons_ite, List.count_nil] at hsk ⊢
    omega
  have hlen : (d.vertices.eraseIdx v).length = d.vertices.length - 1 := by
    rw [List.length_eraseIdx, if_pos hvV]
  have hsk : ((d₃.mapEnds (End.map id (shiftDown [v]) id)).setVertices
      (d.vertices.eraseIdx v)).skeletonEnds =
      skelEnds d₃.ends (d.vertices.eraseIdx v).length d₃.caps := rfl
  have hse : ((d₃.mapEnds (End.map id (shiftDown [v]) id)).setVertices
      (d.vertices.eraseIdx v)).strandEnds =
      d₃.strandEnds.map (End.map id (shiftDown [v]) id) := strandEnds_mapEnds _ _
  unfold HasSkeleton
  rw [hsk, hse, hE3, hC3, hlen]
  have h9 := hB.map (End.map id (shiftDown [v]) id)
  rw [map_skelEndsOn, List.map_id] at h9
  rw [skelEnds_eq_on]
  exact h9.trans (skelEndsOn_perm (List.Perm.refl _) (map_shiftDown_single_perm hvV) _)

/-! ### The chords of an unzipped diagram -/

/-- The marks of a diagram in which an edge is unzipped: the word of the edge is replaced by
the two words of its copies. -/
theorem marks_edgeUnzipWith_perm {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) (wi wo : List Mark) :
    ((Diagram.edgeUnzipWith v v' wi wo d).marks ++ s.2.1).Perm (wi ++ wo ++ d.marks) := by
  unfold Diagram.edgeUnzipWith
  rw [hs]
  simp only
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have hd1 : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s)).marks =
      wi ++ (wo ++ marksOf (d.strands.erase s) d.loops) := rfl
  generalize d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s) = d₁ at hd1 ⊢
  have h2 := marks_fuse_perm (End.leg v 1) d₁
  generalize fuse (End.leg v 1) d₁ = d₂ at h2 ⊢
  have h3 := marks_fuse_perm (End.leg v' 1) d₂
  generalize fuse (End.leg v' 1) d₂ = d₃ at h3 ⊢
  have h4 := marks_fuse_perm (End.leg v 2) d₃
  generalize fuse (End.leg v 2) d₃ = d₄ at h4 ⊢
  have h5 := marks_fuse_perm (End.leg v' 2) d₄
  generalize fuse (End.leg v' 2) d₄ = d₅ at h5 ⊢
  have h6 : ((d₅.mapEnds (End.map id (shiftDown [v, v']) id)).setVertices
      ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))).marks = d₅.marks :=
    marks_mapEnds' _ _
  rw [h6]
  have hp := marksOf_perm (List.perm_cons_erase hsm) d.loops
  rw [marksOf_cons, ← marks_eq] at hp
  rw [List.perm_iff_count]
  intro x
  have c0 := hp.count_eq x
  have c1 := congrArg (List.count x) hd1
  have c2 := h2.count_eq x
  have c3 := h3.count_eq x
  have c4 := h4.count_eq x
  have c5 := h5.count_eq x
  simp only [List.count_append] at c0 c1 ⊢
  omega

theorem chords_edgeUnzipWith (v v' : ℕ) (wi wo : List Mark) (d : Diagram σ) :
    (Diagram.edgeUnzipWith v v' wi wo d).chords = d.chords := by
  unfold Diagram.edgeUnzipWith
  split
  · rfl
  · have h : ∀ (x : Diagram σ) (f : End → End) (vs : List Bool),
        ((x.mapEnds f).setVertices vs).chords = x.chords := fun _ _ _ => rfl
    simp only
    rw [h, chords_fuse, chords_fuse, chords_fuse, chords_fuse]
    rfl

/-- Unzipping an edge keeps the chords when the two new words carry the passages of the
word of the edge. -/
theorem hasChords_edgeUnzipWith {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) {wi wo : List Mark}
    (hw : ((wi ++ wo).filter fun x => x ≠ Mark.wen).Perm
      (s.2.1.filter fun x => x ≠ Mark.wen)) :
    (Diagram.edgeUnzipWith v v' wi wo d).HasChords ↔ d.HasChords := by
  unfold HasChords
  rw [chords_edgeUnzipWith]
  have h := (marks_edgeUnzipWith_perm hs v' wi wo).filter fun x => x ≠ Mark.wen
  rw [List.filter_append, List.filter_append] at h
  have h' : ((Diagram.edgeUnzipWith v v' wi wo d).marks.filter fun x => x ≠ Mark.wen).Perm
      (d.marks.filter fun x => x ≠ Mark.wen) := by
    have h2 := h.trans (hw.append_right _)
    rw [List.perm_iff_count] at h2 ⊢
    intro x
    have := h2 x
    simp only [List.count_append] at this
    omega
  exact ⟨fun g => h'.symm.trans g, fun g => h'.trans g⟩

/-- The marks of a diagram in which a capped edge is unzipped. -/
theorem marks_discUnzipWith_perm {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (c : ℕ) (wi wo : List Mark) :
    ((Diagram.discUnzipWith v c wi wo d).marks ++ s.2.1).Perm (wi ++ wo ++ d.marks) := by
  unfold Diagram.discUnzipWith
  rw [hs]
  simp only
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have hd1 : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s) d.loops d.chords).marks =
      wi ++ (wo ++ marksOf (d.strands.erase s) d.loops) := rfl
  generalize mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s) d.loops d.chords = d₁ at hd1 ⊢
  have h2 := marks_fuse_perm (End.leg v 1) d₁
  generalize fuse (End.leg v 1) d₁ = d₂ at h2 ⊢
  have h3 := marks_fuse_perm (End.leg v 2) d₂
  generalize fuse (End.leg v 2) d₂ = d₃ at h3 ⊢
  have h6 : ((d₃.mapEnds (End.map id (shiftDown [v]) id)).setVertices
      (d.vertices.eraseIdx v)).marks = d₃.marks := marks_mapEnds' _ _
  rw [h6]
  have hp := marksOf_perm (List.perm_cons_erase hsm) d.loops
  rw [marksOf_cons, ← marks_eq] at hp
  rw [List.perm_iff_count]
  intro x
  have c0 := hp.count_eq x
  have c1 := congrArg (List.count x) hd1
  have c2 := h2.count_eq x
  have c3 := h3.count_eq x
  simp only [List.count_append] at c0 c1 ⊢
  omega

theorem chords_discUnzipWith (v c : ℕ) (wi wo : List Mark) (d : Diagram σ) :
    (Diagram.discUnzipWith v c wi wo d).chords = d.chords := by
  unfold Diagram.discUnzipWith
  split
  · rfl
  · have h : ∀ (x : Diagram σ) (f : End → End) (vs : List Bool),
        ((x.mapEnds f).setVertices vs).chords = x.chords := fun _ _ _ => rfl
    simp only
    rw [h, chords_fuse, chords_fuse]
    rfl

/-- Unzipping a capped edge keeps the chords when the two new words carry the passages of
the word of the edge. -/
theorem hasChords_discUnzipWith {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (c : ℕ) {wi wo : List Mark}
    (hw : ((wi ++ wo).filter fun x => x ≠ Mark.wen).Perm
      (s.2.1.filter fun x => x ≠ Mark.wen)) :
    (Diagram.discUnzipWith v c wi wo d).HasChords ↔ d.HasChords := by
  unfold HasChords
  rw [chords_discUnzipWith]
  have h := (marks_discUnzipWith_perm hs c wi wo).filter fun x => x ≠ Mark.wen
  rw [List.filter_append, List.filter_append] at h
  have h' : ((Diagram.discUnzipWith v c wi wo d).marks.filter fun x => x ≠ Mark.wen).Perm
      (d.marks.filter fun x => x ≠ Mark.wen) := by
    have h2 := h.trans (hw.append_right _)
    rw [List.perm_iff_count] at h2 ⊢
    intro x
    have := h2 x
    simp only [List.count_append] at this
    omega
  exact ⟨fun g => h'.symm.trans g, fun g => h'.trans g⟩

/-! ### Removing chords -/

/-- Striking out the numbers below `n` that fail `p`, a number `k ≤ n` gets as its new number
the number of those below it that satisfy `p`. -/
theorem shiftDown_filter_not (p : ℕ → Bool) {n k : ℕ} (hk : k ≤ n) :
    shiftDown ((List.range n).filter fun c => !p c) k = ((List.range k).filter p).length := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold shiftDown
  have h1 : (((List.range (k + m)).filter fun c => !p c).filter fun r => decide (r < k)) =
      (List.range k).filter fun c => !p c := by
    rw [List.range_add, List.filter_append, List.filter_append]
    have h2 : (((List.range m).map (k + ·)).filter fun c => !p c).filter
        (fun r => decide (r < k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ha).1
      simp
    rw [h2, List.append_nil, List.filter_eq_self]
    intro a ha
    simpa using List.mem_range.1 (List.mem_filter.1 ha).1
  rw [h1]
  have h3 := List.length_eq_length_filter_add (l := List.range k) p
  rw [List.length_range] at h3
  omega

/-- The new numbers of the numbers below `n` that satisfy `p` are the first numbers, in
order. -/
theorem map_rank_filter (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).map (fun k => ((List.range k).filter p).length) =
      List.range ((List.range n).filter p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, ih]
    cases hp : p n with
    | false => simp [hp]
    | true => simp [hp, List.range_succ]

/-- Striking out the numbers below `n` that fail `p` renumbers those that satisfy `p` as the
first numbers, in order. -/
theorem map_shiftDown_filter (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).map (shiftDown ((List.range n).filter fun c => !p c)) =
      List.range ((List.range n).filter p).length := by
  rw [← map_rank_filter]
  refine List.map_congr_left fun k hk => ?_
  exact shiftDown_filter_not p (List.mem_range.1 (List.mem_filter.1 hk).1).le

theorem mem_flatMap_over {L : List ℕ} {c : ℕ} :
    Mark.over c ∈ L.flatMap (fun c => [Mark.over c, Mark.under c]) ↔ c ∈ L := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · cases h
      exact ha
    · cases h
  · exact fun h => ⟨c, h, List.mem_cons_self⟩

theorem mem_flatMap_under {L : List ℕ} {c : ℕ} :
    Mark.under c ∈ L.flatMap (fun c => [Mark.over c, Mark.under c]) ↔ c ∈ L := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · cases h
    · cases h
      exact ha
  · exact fun h => ⟨c, h, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem strandEnds_mapMarks (f : Mark → Mark) (d : Diagram σ) :
    (d.mapMarks f).strandEnds = d.strandEnds := by
  simp [strandEnds, mapMarks, setStrands, setLoops, strands, mk, List.flatMap_map]

theorem marks_mapMarks (f : Mark → Mark) (d : Diagram σ) :
    (d.mapMarks f).marks = d.marks.map f := by
  simp [marks, words, mapMarks, setStrands, setLoops, strands, loops, mk, List.map_flatten,
    Function.comp_def]

theorem strandEnds_compact (d : Diagram σ) : (compact d).strandEnds = d.strandEnds :=
  strandEnds_mapMarks _ d

/-- Forgetting the chords without marks keeps the skeleton. -/
theorem hasSkeleton_compact (d : Diagram σ) : (compact d).HasSkeleton ↔ d.HasSkeleton := by
  unfold HasSkeleton
  rw [strandEnds_compact]
  exact Iff.rfl

theorem length_filter_zipIdx {τ : Type} (l : List τ) (q : ℕ → Bool) :
    (l.zipIdx.filter fun a => q a.2).length = ((List.range l.length).filter q).length := by
  rw [← List.length_map (f := Prod.snd), List.range_eq_range', ← List.zipIdx_map_snd 0 l,
    List.filter_map]
  rfl

/-- A diagram in which the chords that satisfy `p` have each one tail and one head among the
marks, and the others have no mark, has its chords once those without marks are forgotten. -/
theorem hasChords_compact {d : Diagram σ} (p : ℕ → Bool)
    (h : (d.marks.filter fun x => x ≠ Mark.wen).Perm
      (((List.range d.chords.length).filter p).flatMap fun c => [Mark.over c, Mark.under c])) :
    (compact d).HasChords := by
  have ho : ∀ c, Mark.over c ∈ d.marks ↔ c ∈ (List.range d.chords.length).filter p := by
    intro c
    rw [← mem_flatMap_over, ← h.mem_iff, List.mem_filter]
    exact ⟨fun g => ⟨g, decide_eq_true (fun e => by cases e)⟩, fun g => g.1⟩
  have hu : ∀ c, Mark.under c ∈ d.marks ↔ c ∈ (List.range d.chords.length).filter p := by
    intro c
    rw [← mem_flatMap_under, ← h.mem_iff, List.mem_filter]
    exact ⟨fun g => ⟨g, decide_eq_true (fun e => by cases e)⟩, fun g => g.1⟩
  have hun : ((List.range d.chords.length).filter
      (fun c => decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks))) =
      (List.range d.chords.length).filter fun c => !p c := by
    refine List.filter_congr fun c hc => ?_
    have h1 := ho c
    have h2 := hu c
    rw [List.mem_filter] at h1 h2
    cases hp : p c with
    | false =>
      exact decide_eq_true ⟨fun g => by simpa [hp] using (h1.1 g).2,
        fun g => by simpa [hp] using (h2.1 g).2⟩
    | true => exact decide_eq_false fun g => g.1 (h1.2 ⟨hc, hp⟩)
  have hq : ((List.range d.chords.length).filter fun c =>
      decide (c ∉ (List.range d.chords.length).filter fun c => !p c)) =
      (List.range d.chords.length).filter p := by
    refine List.filter_congr fun c hc => ?_
    cases hp : p c with
    | false => exact decide_eq_false fun g => g (List.mem_filter.2 ⟨hc, by simp [hp]⟩)
    | true => exact decide_eq_true fun g => by simpa [hp] using (List.mem_filter.1 g).2
  unfold compact
  simp only
  rw [hun]
  unfold HasChords
  have hm : ((d.mapMarks (Mark.map (shiftDown ((List.range d.chords.length).filter
      fun c => !p c)))).setChords ((d.chords.zipIdx.filter fun a =>
        decide (a.2 ∉ (List.range d.chords.length).filter fun c => !p c)).map Prod.fst)).marks =
      d.marks.map (Mark.map (shiftDown ((List.range d.chords.length).filter fun c => !p c))) :=
    marks_mapMarks _ d
  have hc : ((d.mapMarks (Mark.map (shiftDown ((List.range d.chords.length).filter
      fun c => !p c)))).setChords ((d.chords.zipIdx.filter fun a =>
        decide (a.2 ∉ (List.range d.chords.length).filter fun c => !p c)).map
          Prod.fst)).chords.length = ((List.range d.chords.length).filter p).length := by
    refine (List.length_map (as := d.chords.zipIdx.filter fun a =>
      decide (a.2 ∉ (List.range d.chords.length).filter fun c => !p c)) Prod.fst).trans ?_
    rw [length_filter_zipIdx d.chords
      (fun k => decide (k ∉ (List.range d.chords.length).filter fun c => !p c)), hq]
  rw [hm, hc, filter_ne_wen_map, ← map_shiftDown_filter]
  refine (h.map _).trans (List.Perm.of_eq ?_)
  rw [List.map_flatMap, List.flatMap_map]
  rfl

theorem strandEnds_removeChords (cs : List ℕ) (d : Diagram σ) :
    (removeChords cs d).strandEnds = d.strandEnds := by
  unfold removeChords
  rw [strandEnds_compact]
  simp [strandEnds, setStrands, setLoops, strands, mk, List.flatMap_map]

/-- Removing the marks of the chords listed in `cs` from the marks of the chords listed in
`L` leaves the marks of the chords of `L` that are not in `cs`. -/
theorem filter_flatMap_chord (cs L : List ℕ) :
    (L.flatMap fun c => [Mark.over c, Mark.under c]).filter
        (fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) =
      (L.filter fun c => decide (c ∉ cs)).flatMap fun c => [Mark.over c, Mark.under c] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    by_cases ha : a ∈ cs
    · have h1 : decide (∀ c ∈ cs, (Mark.over a).chord ≠ some c) = false :=
        decide_eq_false fun g => g a ha rfl
      have h2 : decide (∀ c ∈ cs, (Mark.under a).chord ≠ some c) = false :=
        decide_eq_false fun g => g a ha rfl
      have h3 : decide (a ∉ cs) = false := decide_eq_false fun g => g ha
      simp only [List.filter_cons, h1, h2, h3, List.filter_nil]
      rfl
    · have h1 : decide (∀ c ∈ cs, (Mark.over a).chord ≠ some c) = true :=
        decide_eq_true fun c hc e => ha (by cases e; exact hc)
      have h2 : decide (∀ c ∈ cs, (Mark.under a).chord ≠ some c) = true :=
        decide_eq_true fun c hc e => ha (by cases e; exact hc)
      have h3 : decide (a ∉ cs) = true := decide_eq_true ha
      simp only [List.filter_cons, h1, h2, h3, List.filter_nil, if_true, List.flatMap_cons]

/-- The marks left when the marks of the chords listed in `cs` are removed. -/
theorem marks_filterWords (q : Mark → Bool) (d : Diagram σ) :
    ((d.setStrands (d.strands.map fun s => (s.1, s.2.1.filter q, s.2.2))).setLoops
      (d.loops.map fun w => w.filter q)).marks = d.marks.filter q := by
  simp [marks, words, setStrands, setLoops, strands, loops, mk, List.filter_flatten,
    Function.comp_def]

/-- Removing the chords listed in `cs` leaves a diagram that has its chords, when the diagram
together with one more word `w` of marks has its chords and every chord with a mark in `w` is
removed. -/
theorem hasChords_removeChords {d : Diagram σ} {cs : List ℕ} {w : List Mark}
    (h : ((w ++ d.marks).filter fun x => x ≠ Mark.wen).Perm
      ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]))
    (hw : ∀ x ∈ w, x ≠ Mark.wen → ∃ c ∈ cs, x.chord = some c) :
    (removeChords cs d).HasChords := by
  unfold removeChords
  refine hasChords_compact (fun c => decide (c ∉ cs)) ?_
  rw [marks_filterWords]
  have hc : ((d.setStrands (d.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), s.2.2))).setLoops
      (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))).chords =
      d.chords := rfl
  rw [hc, ← filter_flatMap_chord]
  have h' := h.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)
  rw [List.filter_append, List.filter_append] at h'
  have hw' : ((w.filter fun x => x ≠ Mark.wen).filter
      fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨c, hc, hxc⟩ := hw x hx.1 (by simpa using hx.2)
    simpa using ⟨c, hc, hxc⟩
  rw [hw', List.nil_append] at h'
  refine List.Perm.trans (List.Perm.of_eq ?_) h'
  rw [List.filter_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  exact Bool.and_comm _ _

theorem vertices_removeChords (cs : List ℕ) (d : Diagram σ) :
    (removeChords cs d).vertices = d.vertices := rfl

theorem caps_removeChords (cs : List ℕ) (d : Diagram σ) :
    (removeChords cs d).caps = d.caps := rfl

/-- Removing a long strand from the skeleton: a diagram with the other strands of a valid
diagram and with its own chords is valid once the two tangle ends are struck out. -/
theorem valid_of_strandEnds_erase {d X : Diagram σ} (hd : d.Valid) {i j : ℕ} {w : List Mark}
    (hi : i < d.ends) (hj : j < d.ends) (hij : i ≠ j)
    (hsm : (End.tangle i, w, End.tangle j) ∈ d.strands)
    (hXs : X.strandEnds = endsOf (d.strands.erase (End.tangle i, w, End.tangle j)))
    (hXv : X.vertices = d.vertices) (hXc : X.caps = d.caps) (hXm : X.HasChords) :
    ((X.mapEnds (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2)).Valid := by
  have hp := List.perm_cons_erase hsm
  refine ⟨?_, (hasChords_congr (List.Perm.of_eq (marks_mapEnds' _ _)) rfl).2 hXm⟩
  have hse : ((X.mapEnds (End.map (shiftDown [i, j]) id id)).setEnds
      (d.ends - 2)).strandEnds = X.strandEnds.map (End.map (shiftDown [i, j]) id id) :=
    strandEnds_mapEnds _ _
  have hsk : ((X.mapEnds (End.map (shiftDown [i, j]) id id)).setEnds
      (d.ends - 2)).skeletonEnds = skelEnds (d.ends - 2) X.vertices.length X.caps := rfl
  rw [hse, hsk, hXs, hXv, hXc]
  have hT : (List.range d.ends).Perm
      (i :: j :: ((List.range d.ends).erase i).erase j) :=
    (List.perm_cons_erase (List.mem_range.2 hi)).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hij)).2
        (List.mem_range.2 hj))).cons i)
  have h1 : (End.tangle i :: End.tangle j ::
      endsOf (d.strands.erase (End.tangle i, w, End.tangle j))).Perm
      (End.tangle i :: End.tangle j :: skelEndsOn (((List.range d.ends).erase i).erase j)
        (List.range d.vertices.length) d.caps) := by
    refine (endsOf_perm hp).symm.trans ?_
    refine (hd.1.trans (List.Perm.of_eq (skeletonEnds_eq d))).trans ?_
    rw [skelEnds_eq_on]
    exact skelEndsOn_perm hT (List.Perm.refl _) _
  have h2 := (h1.cons_inv.cons_inv).map (End.map (shiftDown [i, j]) id id)
  rw [map_skelEndsOn, List.map_id] at h2
  rw [skelEnds_eq_on]
  exact h2.trans (skelEndsOn_perm (map_shiftDown_pair_perm hi hj hij) (List.Perm.refl _) _)

/-- Deleting a long strand keeps a valid diagram valid. -/
theorem Valid.delete {d : Diagram σ} (hd : d.Valid) (ε : End) : (Diagram.delete ε d).Valid := by
  unfold Diagram.delete
  split
  · rename_i i w j hs
    split_ifs with h
    · obtain ⟨hi, hj, hij⟩ := h
      have hsm : (End.tangle i, w, End.tangle j) ∈ d.strands := List.mem_of_find?_eq_some hs
      refine valid_of_strandEnds_erase hd hi hj hij hsm (strandEnds_removeChords _ _)
        (vertices_removeChords _ _) (caps_removeChords _ _) ?_
      refine hasChords_removeChords (w := w) ?_ ?_
      · have hm : d.marks.Perm (w ++ (d.setStrands
            (d.strands.erase (End.tangle i, w, End.tangle j))).marks) :=
          marksOf_perm (List.perm_cons_erase hsm) d.loops
        exact (hm.symm.filter _).trans hd.2
      · intro x hx hne
        rcases x with (c | c) | u
        · exact ⟨c, List.mem_filterMap.2 ⟨_, hx, rfl⟩, rfl⟩
        · exact ⟨c, List.mem_filterMap.2 ⟨_, hx, rfl⟩, rfl⟩
        · exact absurd rfl hne
    · exact hd
  · exact hd
  · exact hd
  · exact hd

/-! ### Replacing marks by words -/

theorem strandEnds_bindMarks (f : Mark → List Mark) (d : Diagram σ) :
    (d.bindMarks f).strandEnds = d.strandEnds := by
  simp [strandEnds, bindMarks, setStrands, setLoops, strands, mk, List.flatMap_map]

theorem marks_bindMarks (f : Mark → List Mark) (d : Diagram σ) :
    (d.bindMarks f).marks = d.marks.flatMap f := by
  have h : ∀ L : List (List Mark), (L.map fun w => w.flatMap f).flatten = L.flatten.flatMap f := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]
  simp only [marks, words, bindMarks, setStrands, setLoops, strands, loops, mk]
  rw [← h, List.map_append, List.map_map, List.map_map]
  rfl

theorem strandFrom_bindMarks (f : Mark → List Mark) (d : Diagram σ) (ε : End) :
    (d.bindMarks f).strandFrom ε =
      (d.strandFrom ε).map fun s => (s.1, s.2.1.flatMap f, s.2.2) := by
  simp only [strandFrom, bindMarks, setStrands, setLoops, strands, mk, List.find?_map]
  rfl

theorem strandInto_bindMarks (f : Mark → List Mark) (d : Diagram σ) (ε : End) :
    (d.bindMarks f).strandInto ε =
      (d.strandInto ε).map fun s => (s.1, s.2.1.flatMap f, s.2.2) := by
  simp only [strandInto, bindMarks, setStrands, setLoops, strands, mk, List.find?_map]
  rfl

/-- The passages of distinct chords are distinct. -/
theorem nodup_flatMap_passages {L : List ℕ} (hL : L.Nodup) :
    (L.flatMap fun c => [Mark.over c, Mark.under c]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => ?_, List.Pairwise.imp ?_ hL⟩
  · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
    rw [List.mem_singleton] at h
    cases h
  · intro a b hab
    refine List.disjoint_left.2 fun x hx hx' => hab ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> cases h <;> rfl

/-- The passages of chords on an edge of a diagram that has its chords are distinct. -/
theorem HasChords.nodup_filter_word {d : Diagram σ} (hd : d.HasChords) {s : Strand}
    (hs : s ∈ d.strands) : (s.2.1.filter fun x => x ≠ Mark.wen).Nodup := by
  have hp : d.marks.Perm (s.2.1 ++ marksOf (d.strands.erase s) d.loops) :=
    marksOf_perm (List.perm_cons_erase hs) d.loops
  have h := ((hp.filter fun x => x ≠ Mark.wen).symm.trans hd).nodup_iff.2
    (nodup_flatMap_passages List.nodup_range)
  rw [List.filter_append] at h
  exact (List.nodup_append.1 h).1

theorem mem_marks_of_mem_strand {d : Diagram σ} {s : Strand} (hs : s ∈ d.strands) {x : Mark}
    (hx : x ∈ s.2.1) : x ∈ d.marks :=
  List.mem_flatten.2 ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), hx⟩

/-! ### The joining of two strands and the gluing of two ends, unfolded -/

/-- Joining two different strands at the end `ε`: they are replaced by one strand that
carries the word of the first followed by the word of the second. -/
theorem fuse_of_ne {d : Diagram σ} {ε : End} {x y : Strand} (hx : d.strandInto ε = some x)
    (hy : d.strandFrom ε = some y) (h : x ≠ y) :
    fuse ε d = d.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (d.strands.erase x).erase y) := by
  unfold fuse
  rw [hx, hy]
  exact if_neg h

/-- Joining a strand to itself at the end `ε`: it becomes a closed component. -/
theorem fuse_of_eq {d : Diagram σ} {ε : End} {x : Strand} (hx : d.strandInto ε = some x)
    (hy : d.strandFrom ε = some x) :
    fuse ε d = (d.setStrands (d.strands.erase x)).setLoops (x.2.1 :: d.loops) := by
  unfold fuse
  rw [hx, hy]
  exact if_pos rfl

theorem fuse_of_strandInto_eq_none {d : Diagram σ} {ε : End} (h : d.strandInto ε = none) :
    fuse ε d = d := by
  unfold fuse
  rw [h]

theorem fuse_of_strandFrom_eq_none {d : Diagram σ} {ε : End} (h : d.strandFrom ε = none) :
    fuse ε d = d := by
  unfold fuse
  rw [h]
  cases d.strandInto ε <;> rfl

theorem map_erase_of_forall {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} {l : List α} {a : α} (h : ∀ b ∈ l, f b = f a → b = a) :
    (l.erase a).map f = (l.map f).erase (f a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      rw [List.erase_cons_head, List.map_cons, List.erase_cons_head]
    · have hfb : f b ≠ f a := fun e => hb (h b List.mem_cons_self e)
      rw [List.erase_cons_tail (by simpa using hb), List.map_cons, List.map_cons,
        List.erase_cons_tail (by simpa using hfb),
        ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- The ends of the strands of a diagram with its skeleton are pairwise different. -/
theorem HasSkeleton.nodup_strandEnds {d : Diagram σ} (hd : d.HasSkeleton) :
    d.strandEnds.Nodup :=
  hd.nodup_iff.2 (nodup_skeletonEnds d)

/-- In a diagram with its skeleton, of two tangle ends of opposite directions one is the end
where a strand stops and no strand starts, the other the end where a strand starts and no
strand stops. -/
theorem HasSkeleton.exists_strands_of_isOut_ne {d : Diagram σ} (hd : d.HasSkeleton) {i j : ℕ}
    (hi : i < d.ends) (hj : j < d.ends)
    (hout : d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)) :
    ∃ (a b : ℕ) (x y : Strand), ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧
      d.strandInto (End.tangle a) = some x ∧ d.strandFrom (End.tangle b) = some y ∧
      End.tangle a ∉ d.starts ∧ End.tangle b ∉ d.stops := by
  have hone : ∀ k, k < d.ends → d.skeletonEnds.count (End.tangle k) = 1 := fun k hk =>
    List.count_eq_one_of_mem (nodup_skeletonEnds d) (mem_skeletonEnds_tangle hk)
  have key : ∀ a b, a < d.ends → b < d.ends → d.isOut (End.tangle a) = true →
      ¬d.isOut (End.tangle b) = true →
      ∃ (x y : Strand), d.strandInto (End.tangle a) = some x ∧
        d.strandFrom (End.tangle b) = some y ∧ End.tangle a ∉ d.starts ∧
        End.tangle b ∉ d.stops := by
    intro a b ha hb hoa hob
    have h1 : End.tangle a ∈ d.stops := isOut_iff.1 hoa
    have h2 : End.tangle b ∉ d.stops := fun h' => hob (isOut_iff.2 h')
    have h3 : End.tangle b ∈ d.starts := by
      have hc := count_starts_add_stops hd (End.tangle b)
      rw [hone b hb, List.count_eq_zero_of_not_mem h2] at hc
      exact List.count_pos_iff.1 (by omega)
    have h4 : End.tangle a ∉ d.starts := by
      have hc := count_starts_add_stops hd (End.tangle a)
      rw [hone a ha] at hc
      have := List.count_pos_iff.2 h1
      exact fun h' => by
        have := List.count_pos_iff.2 h'
        omega
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2 h1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 h3)
    exact ⟨x, y, hx, hy, h4, h2⟩
  by_cases ho : d.isOut (End.tangle i) = true
  · have hoj : ¬d.isOut (End.tangle j) = true := fun h' => hout (ho.trans h'.symm)
    obtain ⟨x, y, h⟩ := key i j hi hj ho hoj
    exact ⟨i, j, x, y, Or.inl ⟨rfl, rfl⟩, h⟩
  · have hoj : d.isOut (End.tangle j) = true := by
      cases h' : d.isOut (End.tangle j) with
      | true => rfl
      | false => exact absurd ((Bool.eq_false_iff.2 ho).trans h'.symm) hout
    obtain ⟨x, y, h⟩ := key j i hj hi hoj ho
    exact ⟨j, i, x, y, Or.inr ⟨rfl, rfl⟩, h⟩

/-- The renaming of the ends when the tangle ends `i` and `j` are glued: `j` is renamed `i`,
then the two numbers are struck out. -/
def glueEnd (i j : ℕ) (e : End) : End :=
  End.map (shiftDown [i, j]) id id (End.map (fun k => if k = j then i else k) id id e)

theorem map_ite_eq_tangle {i j : ℕ} {e : End} :
    End.map (fun k => if k = j then i else k) id id e = End.tangle i ↔
      e = End.tangle i ∨ e = End.tangle j := by
  rcases e with k | ⟨v, l⟩ | c
  · change End.tangle (if k = j then i else k) = End.tangle i ↔
      End.tangle k = End.tangle i ∨ End.tangle k = End.tangle j
    constructor
    · intro h
      have h' : (if k = j then i else k) = i := Sum.inl.inj h
      by_cases hk : k = j
      · exact Or.inr (by rw [hk])
      · rw [if_neg hk] at h'
        exact Or.inl (by rw [h'])
    · rintro (h | h)
      · have h' : k = i := Sum.inl.inj h
        subst h'
        by_cases hk : k = j
        · rw [if_pos hk, hk]
        · rw [if_neg hk]
      · have h' : k = j := Sum.inl.inj h
        rw [if_pos h']
  · exact ⟨fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by rcases h with h | h <;> cases h)⟩

/-- Gluing two tangle ends of a diagram with its skeleton, in terms of the strand `x` that
stops at one of them and the strand `y` that starts at the other: if they are one strand, it
becomes a closed component; otherwise the two are replaced by one strand with the word of `x`
followed by the word of `y`. The ends are renamed by `glueEnd`. -/
theorem contract_eq_ite {d : Diagram σ} (hd : d.HasSkeleton) {i j a b : ℕ} {x y : Strand}
    (hi : i < d.ends) (hj : j < d.ends) (hij : i ≠ j)
    (hout : d.isOut (End.tangle i) ≠ d.isOut (End.tangle j))
    (hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i))
    (hx : d.strandInto (End.tangle a) = some x) (hy : d.strandFrom (End.tangle b) = some y)
    (ha : End.tangle a ∉ d.starts) (hb : End.tangle b ∉ d.stops) :
    contract i j d = if x = y then
      mk (d.ends - 2) d.vertices d.caps
        ((d.strands.erase x).map fun s => (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))
        (x.2.1 :: d.loops) d.chords
    else
      mk (d.ends - 2) d.vertices d.caps
        ((glueEnd i j x.1, x.2.1 ++ y.2.1, glueEnd i j y.2.2) ::
          ((d.strands.erase x).erase y).map fun s =>
            (glueEnd i j s.1, s.2.1, glueEnd i j s.2.2))
        d.loops d.chords := by
  have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
  have hxe : x.2.2 = End.tangle a := by simpa using List.find?_some hx
  have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
  have hye : y.1 = End.tangle b := by simpa using List.find?_some hy
  have hnd := hd.nodup_strandEnds
  have hta : ∀ e : End, e = End.tangle i ∨ e = End.tangle j ↔
      e = End.tangle a ∨ e = End.tangle b := by
    intro e
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact Or.comm
  have hstop : ∀ s ∈ d.strands,
      (End.map (fun k => if k = j then i else k) id id s.2.2 = End.tangle i ↔
        s.2.2 = End.tangle a) := by
    intro s hs
    rw [map_ite_eq_tangle, hta]
    exact ⟨fun h => h.resolve_right fun h' => hb (List.mem_map.2 ⟨s, hs, h'⟩), Or.inl⟩
  have hstart : ∀ s ∈ d.strands,
      (End.map (fun k => if k = j then i else k) id id s.1 = End.tangle i ↔
        s.1 = End.tangle b) := by
    intro s hs
    rw [map_ite_eq_tangle, hta]
    exact ⟨fun h => h.resolve_left fun h' => ha (List.mem_map.2 ⟨s, hs, h'⟩), Or.inr⟩
  have hI : (d.mapEnds (End.map (fun k => if k = j then i else k) id id)).strandInto
      (End.tangle i) = some (End.map (fun k => if k = j then i else k) id id x.1, x.2.1,
        End.map (fun k => if k = j then i else k) id id x.2.2) := by
    change List.find? _ (d.strands.map _) = _
    rw [List.find?_map]
    have e : d.strands.find? ((fun s : Strand => decide (s.2.2 = End.tangle i)) ∘ fun s =>
        (End.map (fun k => if k = j then i else k) id id s.1, s.2.1,
          End.map (fun k => if k = j then i else k) id id s.2.2)) =
        d.strands.find? (fun s => decide (s.2.2 = End.tangle a)) := by
      refine List.find?_congr fun s hs => ?_
      exact decide_eq_decide.2 (hstop s hs)
    rw [e]
    change Option.map _ (d.strandInto (End.tangle a)) = _
    rw [hx]
    rfl
  have hF : (d.mapEnds (End.map (fun k => if k = j then i else k) id id)).strandFrom
      (End.tangle i) = some (End.map (fun k => if k = j then i else k) id id y.1, y.2.1,
        End.map (fun k => if k = j then i else k) id id y.2.2) := by
    change List.find? _ (d.strands.map _) = _
    rw [List.find?_map]
    have e : d.strands.find? ((fun s : Strand => decide (s.1 = End.tangle i)) ∘ fun s =>
        (End.map (fun k => if k = j then i else k) id id s.1, s.2.1,
          End.map (fun k => if k = j then i else k) id id s.2.2)) =
        d.strands.find? (fun s => decide (s.1 = End.tangle b)) := by
      refine List.find?_congr fun s hs => ?_
      exact decide_eq_decide.2 (hstart s hs)
    rw [e]
    change Option.map _ (d.strandFrom (End.tangle b)) = _
    rw [hy]
    rfl
  have hinjx : ∀ s ∈ d.strands,
      (End.map (fun k => if k = j then i else k) id id s.1, s.2.1,
        End.map (fun k => if k = j then i else k) id id s.2.2) =
      (End.map (fun k => if k = j then i else k) id id x.1, x.2.1,
        End.map (fun k => if k = j then i else k) id id x.2.2) → s = x := by
    intro s hs h
    have h2 : End.map (fun k => if k = j then i else k) id id s.2.2 = End.tangle i :=
      (congrArg (fun t : Strand => t.2.2) h).trans ((hstop x hxm).2 hxe)
    exact eq_of_common_end hnd hs hxm (Or.inr ((hstop s hs).1 h2)) (Or.inr hxe)
  have hinjy : ∀ s ∈ d.strands.erase x,
      (End.map (fun k => if k = j then i else k) id id s.1, s.2.1,
        End.map (fun k => if k = j then i else k) id id s.2.2) =
      (End.map (fun k => if k = j then i else k) id id y.1, y.2.1,
        End.map (fun k => if k = j then i else k) id id y.2.2) → s = y := by
    intro s hs h
    have hs' := List.mem_of_mem_erase hs
    have h2 : End.map (fun k => if k = j then i else k) id id s.1 = End.tangle i :=
      (congrArg (fun t : Strand => t.1) h).trans ((hstart y hym).2 hye)
    exact eq_of_common_end hnd hs' hym (Or.inl ((hstart s hs').1 h2)) (Or.inl hye)
  unfold contract
  rw [if_pos ⟨hi, hj, hij, hout⟩]
  simp only
  by_cases hxy : x = y
  · subst hxy
    rw [fuse_of_eq hI hF, if_pos rfl]
    have he : (d.mapEnds (End.map (fun k => if k = j then i else k) id id)).strands.erase
        (End.map (fun k => if k = j then i else k) id id x.1, x.2.1,
          End.map (fun k => if k = j then i else k) id id x.2.2) =
        (d.strands.erase x).map fun s =>
          (End.map (fun k => if k = j then i else k) id id s.1, s.2.1,
            End.map (fun k => if k = j then i else k) id id s.2.2) := by
      change (d.strands.map _).erase _ = _
      rw [← map_erase_of_forall hinjx]
    rw [he]
    simp only [mapEnds, setStrands, setLoops, setEnds, strands_mk, List.map_map]
    rfl
  · have hne : (End.map (fun k => if k = j then i else k) id id x.1, x.2.1,
          End.map (fun k => if k = j then i else k) id id x.2.2) ≠
        (End.map (fun k => if k = j then i else k) id id y.1, y.2.1,
          End.map (fun k => if k = j then i else k) id id y.2.2) :=
      fun h => hxy (hinjx y hym h.symm).symm
    rw [fuse_of_ne hI hF hne, if_neg hxy]
    have he : ((d.mapEnds (End.map (fun k => if k = j then i else k) id id)).strands.erase
        (End.map (fun k => if k = j then i else k) id id x.1, x.2.1,
          End.map (fun k => if k = j then i else k) id id x.2.2)).erase
        (End.map (fun k => if k = j then i else k) id id y.1, y.2.1,
          End.map (fun k => if k = j then i else k) id id y.2.2) =
        ((d.strands.erase x).erase y).map fun s =>
          (End.map (fun k => if k = j then i else k) id id s.1, s.2.1,
            End.map (fun k => if k = j then i else k) id id s.2.2) := by
      change ((d.strands.map _).erase _).erase _ = _
      rw [← map_erase_of_forall hinjx, ← map_erase_of_forall hinjy]
    rw [he]
    simp only [mapEnds, setStrands, setEnds, strands_mk, List.map_cons, List.map_map]
    rfl

/-- Gluing two tangle ends of a diagram without validity conditions on them does nothing. -/
theorem contract_of_not {d : Diagram σ} {i j : ℕ}
    (h : ¬(i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j))) : contract i j d = d := by
  unfold contract
  rw [if_neg h]

end WFoamB.Diagram

namespace WFoamB

open List Diagram

/-! ### The unzip of foam diagrams -/

/-- The copies of a tail on the inner copy of a doubled edge, up to their order. -/
theorem unzipMark_over_false_perm (signs : List Bool) (t : Bool) (w : List Mark) (c : ℕ) :
    (unzipMark signs t w false (Mark.over c)).Perm
      (if Mark.under c ∈ w then [Mark.over c, Mark.over (c + 2 * signs.length)]
        else [Mark.over c]) := by
  unfold unzipMark
  simp only [Bool.false_eq_true, if_false, Nat.add_zero]
  split_ifs
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- The copies of a tail on the outer copy of a doubled edge, up to their order. -/
theorem unzipMark_over_true_perm (signs : List Bool) (t : Bool) (w : List Mark) (c : ℕ) :
    (unzipMark signs t w true (Mark.over c)).Perm
      (if Mark.under c ∈ w then
        [Mark.over (c + signs.length), Mark.over (c + signs.length + 2 * signs.length)]
        else [Mark.over (c + signs.length)]) := by
  unfold unzipMark
  simp only [if_true]
  split_ifs
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- The copies of a head on the inner copy of a doubled edge, up to their order. -/
theorem unzipMark_under_false_perm (signs : List Bool) (t : Bool) (w : List Mark) (c : ℕ) :
    (unzipMark signs t w false (Mark.under c)).Perm
      (if Mark.over c ∈ w then [Mark.under c, Mark.under (c + signs.length)]
        else [Mark.under c]) := by
  unfold unzipMark
  simp only [Bool.false_eq_true, if_false, Nat.add_zero]
  split_ifs
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

/-- The copies of a head on the outer copy of a doubled edge, up to their order. -/
theorem unzipMark_under_true_perm (signs : List Bool) (t : Bool) (w : List Mark) (c : ℕ) :
    (unzipMark signs t w true (Mark.under c)).Perm
      (if Mark.over c ∈ w then
        [Mark.under (c + 2 * signs.length), Mark.under (c + 2 * signs.length + signs.length)]
        else [Mark.under (c + 2 * signs.length)]) := by
  unfold unzipMark
  simp only [if_true]
  split_ifs
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

/-- The copies of a passage of a chord are passages of chords. -/
theorem filter_unzipMark (signs : List Bool) (t : Bool) (w : List Mark) (o : Bool) {x : Mark}
    (hx : x ≠ Mark.wen) :
    ((unzipMark signs t w o x).filter fun y => y ≠ Mark.wen) = unzipMark signs t w o x := by
  rw [List.filter_eq_self]
  intro y hy
  rcases x with (c | c) | u
  · change y ∈ unzipMark signs t w o (Mark.over c) at hy
    unfold unzipMark at hy
    simp only at hy
    split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
      rcases hy with rfl | rfl <;> exact decide_eq_true (fun e => by cases e)
  · change y ∈ unzipMark signs t w o (Mark.under c) at hy
    unfold unzipMark at hy
    simp only at hy
    split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
      rcases hy with rfl | rfl <;> exact decide_eq_true (fun e => by cases e)
  · exact absurd rfl hx

/-- Doubling an edge commutes with forgetting the wens. -/
theorem filter_flatMap_unzipMark (signs : List Bool) (t : Bool) (w : List Mark) (o : Bool)
    (L : List Mark) :
    ((L.flatMap (unzipMark signs t w o)).filter fun x => x ≠ Mark.wen) =
      (L.filter fun x => x ≠ Mark.wen).flatMap (unzipMark signs t w o) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases hx : x = Mark.wen
    · subst hx
      rfl
    · rw [filter_unzipMark signs t w o hx, List.filter_cons_of_pos (by simpa using hx),
        List.flatMap_cons]

/-- The numbers `c`, `c + n`, `c + 2 n`, `c + 3 n` for `c < n` are the numbers below `4 n`. -/
theorem flatMap_quad_perm (n : ℕ) :
    ((List.range n).flatMap fun c => [c, c + n, c + 2 * n, c + 3 * n]).Perm
      (List.range (4 * n)) := by
  have h4 : 4 * n = n + n + n + n := by omega
  rw [h4, List.range_add, List.range_add, List.range_add]
  have e : ((List.range n).flatMap fun c => [c, c + n, c + 2 * n, c + 3 * n]) =
      (List.range n).flatMap fun c => [c] ++ ([n + c] ++ ([n + n + c] ++ [n + n + n + c])) := by
    refine List.flatMap_congr fun c _ => ?_
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and]
    refine ⟨by omega, by omega, by omega⟩
  rw [e]
  refine (List.flatMap_append_perm _ _ _).symm.trans ?_
  rw [List.append_assoc, List.append_assoc]
  refine List.Perm.append (List.Perm.of_eq ?_) ?_
  · simp [List.flatMap_singleton']
  refine (List.flatMap_append_perm _ _ _).symm.trans ?_
  refine List.Perm.append (List.Perm.of_eq ?_) ?_
  · simp [List.map_eq_flatMap]
  refine (List.flatMap_append_perm _ _ _).symm.trans ?_
  refine List.Perm.append (List.Perm.of_eq ?_) (List.Perm.of_eq ?_)
  · simp [List.map_eq_flatMap]
  · simp [List.map_eq_flatMap]

/-- Whether `k` numbers a crossing after the edge with word `w` is doubled in a diagram with
`n` crossings: a crossing `c < n` keeps its number; `c + n` is used when the tail of `c` is on
the edge, `c + 2 n` when its head is, and `c + 3 n` when both are. -/
def copyUsed (n : ℕ) (w : List Mark) (k : ℕ) : Bool :=
  decide (k < n ∨ (k < 2 * n ∧ Mark.over (k - n) ∈ w) ∨
    (2 * n ≤ k ∧ k < 3 * n ∧ Mark.under (k - 2 * n) ∈ w) ∨
    (3 * n ≤ k ∧ Mark.over (k - 3 * n) ∈ w ∧ Mark.under (k - 3 * n) ∈ w))

theorem copyUsed_self {n c : ℕ} (h : c < n) (w : List Mark) : copyUsed n w c = true :=
  decide_eq_true (Or.inl h)

theorem copyUsed_add {n c : ℕ} (h : c < n) (w : List Mark) :
    copyUsed n w (c + n) = decide (Mark.over c ∈ w) := by
  unfold copyUsed
  refine decide_eq_decide.2 ⟨fun g => ?_, fun g => Or.inr (Or.inl ⟨by omega, by simpa using g⟩)⟩
  rcases g with g | g | g | g
  · omega
  · simpa using g.2
  · exact absurd h (by omega)
  · omega

theorem copyUsed_add_two {n c : ℕ} (h : c < n) (w : List Mark) :
    copyUsed n w (c + 2 * n) = decide (Mark.under c ∈ w) := by
  unfold copyUsed
  refine decide_eq_decide.2 ⟨fun g => ?_,
    fun g => Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by simpa using g⟩))⟩
  rcases g with g | g | g | g
  · omega
  · omega
  · simpa using g.2.2
  · omega

theorem copyUsed_add_three (n c : ℕ) (w : List Mark) :
    copyUsed n w (c + 3 * n) = decide (Mark.over c ∈ w ∧ Mark.under c ∈ w) := by
  unfold copyUsed
  refine decide_eq_decide.2 ⟨fun g => ?_,
    fun g => Or.inr (Or.inr (Or.inr ⟨by omega, by simpa using g⟩))⟩
  rcases g with g | g | g | g
  · omega
  · omega
  · omega
  · simpa using g.2

/-- The copies of the two passages of the crossing `c` when an edge with word `w` is doubled
are the passages of the crossings that number its copies. -/
theorem unzipMark_passages_perm (signs : List Bool) (t : Bool) (w : List Mark) {c : ℕ}
    (hc : c < signs.length) :
    (([Mark.over c, Mark.under c].filter fun x => decide (x ∈ w)).flatMap
        (unzipMark signs t w true) ++
      (unzipMark signs t w false (Mark.over c) ++ unzipMark signs t w false (Mark.under c))).Perm
      (([c, c + signs.length, c + 2 * signs.length, c + 3 * signs.length].filter
        (copyUsed signs.length w)).flatMap fun k => [Mark.over k, Mark.under k]) := by
  have e1 : c + signs.length + 2 * signs.length = c + 3 * signs.length := by omega
  have e2 : c + 2 * signs.length + signs.length = c + 3 * signs.length := by omega
  have h1 := unzipMark_over_false_perm signs t w c
  have h2 := unzipMark_over_true_perm signs t w c
  have h3 := unzipMark_under_false_perm signs t w c
  have h4 := unzipMark_under_true_perm signs t w c
  rw [e1] at h2
  rw [e2] at h4
  simp only [List.filter_cons, List.filter_nil, copyUsed_self hc, copyUsed_add hc,
    copyUsed_add_two hc, copyUsed_add_three, if_true]
  by_cases hA : Mark.over c ∈ w <;> by_cases hB : Mark.under c ∈ w
  · rw [if_pos hA] at h3 h4
    rw [if_pos hB] at h1 h2
    simp only [hA, hB, decide_true, if_true, and_self, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ((h2.append h4).append (h1.append h3)).trans ?_
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]
    omega
  · rw [if_pos hA] at h3 h4
    rw [if_neg hB] at h1 h2
    simp only [hA, hB, decide_true, decide_false, if_true, and_false, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Bool.false_eq_true, if_false]
    refine (h2.append (h1.append h3)).trans ?_
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]
    omega
  · rw [if_neg hA] at h3 h4
    rw [if_pos hB] at h1 h2
    simp only [hA, hB, decide_true, decide_false, if_true, false_and, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Bool.false_eq_true, if_false]
    refine (h4.append (h1.append h3)).trans ?_
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]
    omega
  · rw [if_neg hA] at h3 h4
    rw [if_neg hB] at h1 h2
    simp only [hA, hB, decide_false, and_self, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Bool.false_eq_true, if_false, List.nil_append]
    exact h1.append h3

/-- The passages of crossings among the marks of the two copies of a doubled edge and of the
rest of the diagram: every crossing that numbers a copy has one tail and one head. Here the
marks are those of the outer copy together with the doubled marks of the whole diagram, the
inner copy among them. -/
theorem doubled_passages_perm {d : Diagram Bool} (hd : d.HasChords) (t : Bool) {w : List Mark}
    (hw : ∀ x ∈ w, x ∈ d.marks) (hwn : (w.filter fun x => x ≠ Mark.wen).Nodup) :
    ((w.flatMap (unzipMark d.chords t w true) ++
        d.marks.flatMap (unzipMark d.chords t w false)).filter fun x => x ≠ Mark.wen).Perm
      (((List.range (4 * d.chords.length)).filter (copyUsed d.chords.length w)).flatMap
        fun k => [Mark.over k, Mark.under k]) := by
  have hCn : ((List.range d.chords.length).flatMap
      fun c => [Mark.over c, Mark.under c]).Nodup := nodup_flatMap_passages List.nodup_range
  have hW : (w.filter fun x => x ≠ Mark.wen).Perm
      (((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).filter
        fun x => decide (x ∈ w)) := by
    refine (List.perm_ext_iff_of_nodup hwn (hCn.filter _)).2 fun x => ?_
    rw [List.mem_filter, List.mem_filter]
    constructor
    · rintro ⟨hx, hne⟩
      exact ⟨hd.mem_iff.1 (List.mem_filter.2 ⟨hw x hx, hne⟩), decide_eq_true hx⟩
    · rintro ⟨hx, hxw⟩
      exact ⟨of_decide_eq_true hxw, (List.mem_filter.1 (hd.mem_iff.2 hx)).2⟩
  rw [List.filter_append, filter_flatMap_unzipMark, filter_flatMap_unzipMark]
  refine ((hW.flatMap_right _).append (List.Perm.flatMap_right _ hd)).trans ?_
  rw [List.filter_flatMap, List.flatMap_assoc, List.flatMap_assoc]
  refine (List.flatMap_append_perm _ _ _).trans ?_
  refine List.Perm.trans ?_
    (((flatMap_quad_perm d.chords.length).filter (copyUsed d.chords.length w)).flatMap_right _)
  rw [List.filter_flatMap, List.flatMap_assoc]
  refine List.Perm.flatMap_left _ fun c hc => ?_
  have h := unzipMark_passages_perm d.chords t w (List.mem_range.1 hc)
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

/-! ### Doubling an edge -/

theorem strandFrom_doubled (v : ℕ) (w : List Mark) (d : Diagram Bool) (ε : End) :
    (doubled v w d).1.strandFrom ε = (d.strandFrom ε).map fun s =>
      (s.1, s.2.1.flatMap (unzipMark d.chords (d.vertices.getD v true) w false), s.2.2) :=
  strandFrom_bindMarks _ d ε

theorem isOut_doubled (v : ℕ) (w : List Mark) (d : Diagram Bool) (ε : End) :
    (doubled v w d).1.isOut ε = d.isOut ε := by
  have h : (doubled v w d).1.strandInto ε = (d.strandInto ε).map fun s =>
      (s.1, s.2.1.flatMap (unzipMark d.chords (d.vertices.getD v true) w false), s.2.2) :=
    strandInto_bindMarks _ d ε
  unfold isOut
  rw [h, Option.isSome_map]

/-- Doubling the marks of an edge keeps the skeleton. -/
theorem hasSkeleton_doubled (v : ℕ) (w : List Mark) (d : Diagram Bool) :
    (doubled v w d).1.HasSkeleton ↔ d.HasSkeleton := by
  have h : (doubled v w d).1.strandEnds = d.strandEnds := strandEnds_bindMarks _ d
  unfold HasSkeleton
  rw [h]
  exact Iff.rfl

/-- A diagram whose marks, with those of the inner copy of a doubled edge, are the marks of
the two copies of the edge and of the doubled diagram, and whose crossings are those of the
doubled diagram, has its chords once the crossings without marks are forgotten. -/
theorem hasChords_compact_of_doubled {d : Diagram Bool} (hd : d.HasChords) (v : ℕ) {s : Strand}
    (hs : s ∈ d.strands) {X : Diagram Bool} (hXc : X.chords = (doubled v s.2.1 d).1.chords)
    (hXm : (X.marks ++ (doubled v s.2.1 d).2.1).Perm
      ((doubled v s.2.1 d).2.1 ++ (doubled v s.2.1 d).2.2 ++ (doubled v s.2.1 d).1.marks)) :
    (compact X).HasChords := by
  refine hasChords_compact (copyUsed d.chords.length s.2.1) ?_
  have hlen : X.chords.length = 4 * d.chords.length := by
    rw [hXc]
    change (d.chords ++ d.chords ++ d.chords ++ d.chords).length = _
    simp only [List.length_append]
    omega
  rw [hlen]
  have h1 : X.marks.Perm ((doubled v s.2.1 d).2.2 ++ (doubled v s.2.1 d).1.marks) := by
    rw [List.append_assoc] at hXm
    exact (List.perm_append_right_iff _).1 (hXm.trans List.perm_append_comm)
  have h2 : (doubled v s.2.1 d).1.marks =
      d.marks.flatMap (unzipMark d.chords (d.vertices.getD v true) s.2.1 false) :=
    marks_bindMarks _ d
  rw [h2] at h1
  exact (h1.filter _).trans (doubled_passages_perm hd _
    (fun x hx => mem_marks_of_mem_strand hs hx) (hd.nodup_filter_word hs))

/-- The unzip of an edge between two vertices keeps a valid foam diagram valid. -/
theorem valid_edgeUnzipFrom {d : Diagram Bool} (hd : d.Valid) (v : ℕ) :
    (edgeUnzipFrom v d).Valid := by
  unfold edgeUnzipFrom
  split
  · rename_i a w v' l hs
    split_ifs with h
    · obtain ⟨-, hvv, ho1, ho2, hf1, hf2, w', hs', -⟩ := h
      have hsm : (a, w, End.leg v' l) ∈ d.strands := List.mem_of_find?_eq_some hs
      have e : (a, w, End.leg v' l) = (End.leg v 0, w', End.leg v' 0) :=
        Option.some.inj (hs.symm.trans hs')
      have ew : w' = w := (congrArg (fun s : Strand => s.2.1) e).symm
      subst ew
      have hs₁ : (doubled v w' d).1.strandFrom (End.leg v 0) =
          some (End.leg v 0, (doubled v w' d).2.1, End.leg v' 0) := by
        rw [strandFrom_doubled, hs']
        rfl
      refine ⟨(hasSkeleton_compact _).2 (hasSkeleton_edgeUnzipWith
        ((hasSkeleton_doubled v w' d).2 hd.1) hvv ?_ ?_ ?_ ?_ hs₁ _ _),
        hasChords_compact_of_doubled hd.2 v hsm (chords_edgeUnzipWith _ _ _ _ _)
          (marks_edgeUnzipWith_perm hs₁ v' _ _)⟩
      · rw [isOut_doubled, ho1]
      · rw [isOut_doubled, ho2]
      · rw [strandFrom_doubled, Option.isSome_map]
        exact hf1
      · rw [strandFrom_doubled, Option.isSome_map]
        exact hf2
    · exact hd
  · exact hd

/-- The unzip of a capped edge keeps a valid foam diagram valid. -/
theorem valid_discUnzipFrom {d : Diagram Bool} (hd : d.Valid) (v : ℕ) :
    (discUnzipFrom v d).Valid := by
  unfold discUnzipFrom
  split
  · rename_i a w c hs
    split_ifs with h
    · obtain ⟨ho1, ho2, w', hs'⟩ := h
      have hsm : (a, w, End.cap c) ∈ d.strands := List.mem_of_find?_eq_some hs
      have e : (a, w, End.cap c) = (End.leg v 0, w', End.cap c) :=
        Option.some.inj (hs.symm.trans hs')
      have ew : w' = w := (congrArg (fun s : Strand => s.2.1) e).symm
      subst ew
      have hs₁ : (doubled v w' d).1.strandFrom (End.leg v 0) =
          some (End.leg v 0, (doubled v w' d).2.1, End.cap c) := by
        rw [strandFrom_doubled, hs']
        rfl
      refine ⟨(hasSkeleton_compact _).2 (hasSkeleton_discUnzipWith
        ((hasSkeleton_doubled v w' d).2 hd.1) ?_ ?_ hs₁ _ _),
        hasChords_compact_of_doubled hd.2 v hsm (chords_discUnzipWith _ _ _ _ _)
          (marks_discUnzipWith_perm hs₁ c _ _)⟩
      · rw [isOut_doubled, ho1]
      · rw [isOut_doubled, ho2]
    · exact hd
  · exact hd

/-! ### The auxiliary operations on foam diagrams -/

/-- The orientation switch of an edge keeps exactly the valid foam diagrams valid. -/
theorem valid_switchEdge (ε : End) (d : Diagram Bool) : (switchEdge ε d).Valid ↔ d.Valid :=
  valid_switch not ε d

/-- Wenjugation keeps exactly the valid foam diagrams valid. -/
theorem valid_wenjugate (d : Diagram Bool) : (wenjugate d).Valid ↔ d.Valid := by
  unfold wenjugate
  refine (valid_setVertices (d.setChords (d.chords.map not)) (d.vertices.map not)
    (List.length_map _)).trans ?_
  exact and_congr Iff.rfl (hasChords_congr (List.Perm.refl _) (List.length_map _))

/-- The unzip of an edge keeps a valid foam diagram valid. -/
theorem valid_unzip {d : Diagram Bool} (hd : d.Valid) (ε : End) : (unzip ε d).Valid := by
  unfold unzip
  split
  · split_ifs
    · split
      · exact valid_edgeUnzipFrom hd _
      · split_ifs
        · exact valid_edgeUnzipFrom hd _
        · exact hd
      · exact hd
    · exact hd
  · exact hd

/-- The disc unzip keeps a valid foam diagram valid. -/
theorem valid_discUnzip {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    (discUnzip ε d).Valid := by
  unfold discUnzip
  split
  · split_ifs
    · split
      · exact valid_discUnzipFrom hd _
      · simp only
        split_ifs
        · exact (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 (valid_discUnzipFrom
            ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2
              ((valid_switchEdge _ _).2 hd))) _))
        · exact hd
      · exact hd
    · exact hd
  · exact hd

/-- The unzip of either sort keeps a valid foam diagram valid. -/
theorem valid_unzipAt {d : Diagram Bool} (hd : d.Valid) (ε : End) : (unzipAt ε d).Valid := by
  unfold unzipAt
  split_ifs
  · exact valid_discUnzip hd ε
  · exact valid_unzip hd ε

/-- The auxiliary operations of w-tangled foams keep valid diagrams valid. -/
theorem valid_foamAux {d : Diagram Bool} (hd : d.Valid) (i : End ⊕ End ⊕ End) :
    (foamAux i d).Valid := by
  rcases i with ε | ε | ε
  · exact (valid_switchEdge ε d).2 hd
  · exact valid_unzipAt hd ε
  · exact hd.delete ε

/-- The auxiliary operations of orientable w-tangled foams keep valid diagrams valid. -/
theorem valid_ofoamAux {d : Diagram Bool} (hd : d.Valid) (i : (End ⊕ End ⊕ End) ⊕ Unit) :
    (ofoamAux i d).Valid := by
  rcases i with i | u
  · exact valid_foamAux hd i
  · exact (valid_wenjugate d).2 hd

end WFoamB
