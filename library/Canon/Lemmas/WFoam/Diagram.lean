import Canon.WFoam.Foam

/-!
# The fields of a diagram on a foam skeleton

`WFoamB.Diagram σ` is a tuple with named accessors. These are the simp lemmas that read the
fields of a diagram given by `WFoamB.Diagram.mk`; the functions that replace one field unfold
under `simp`. First facts follow: joining two strands keeps the tangle ends, the ends of a
skeleton are pairwise different, and the disjoint union of valid diagrams is valid. The last
part is about the operations on valid diagrams (`WFoamB.Diagram.proper`,
`WFoamB.Diagram.properOp`, `WFoamB.Diagram.properJuxt`): their values are valid, on valid
diagrams they are the operations themselves, every generated diagram is valid, and a diagram
that is not valid is congruent to itself only.
-/

namespace WFoamB.Diagram

variable {σ : Type}

section

variable (e : ℕ) (v : List Bool) (c : ℕ) (s : List Strand) (l : List (List Mark)) (ch : List σ)

@[simp] theorem ends_mk : (mk e v c s l ch).ends = e := rfl

@[simp] theorem vertices_mk : (mk e v c s l ch).vertices = v := rfl

@[simp] theorem caps_mk : (mk e v c s l ch).caps = c := rfl

@[simp] theorem strands_mk : (mk e v c s l ch).strands = s := rfl

@[simp] theorem loops_mk : (mk e v c s l ch).loops = l := rfl

@[simp] theorem chords_mk : (mk e v c s l ch).chords = ch := rfl

end

@[simp] theorem mk_eta (d : Diagram σ) :
    mk d.ends d.vertices d.caps d.strands d.loops d.chords = d := rfl

attribute [simp] setEnds setVertices setStrands setLoops setChords

/-- Joining two strands at an end keeps the tangle ends. -/
theorem ends_fuse (ε : End) (d : Diagram σ) : (fuse ε d).ends = d.ends := by
  unfold fuse
  split
  · split_ifs <;> rfl
  all_goals rfl

/-- The ends of a skeleton are pairwise different. -/
theorem nodup_skeletonEnds (d : Diagram σ) : d.skeletonEnds.Nodup := by
  have hleg : ∀ {v v' : ℕ} {l l' : Leg}, End.leg v l = End.leg v' l' → v = v' ∧ l = l' :=
    fun h => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  have hmem : ∀ (v : ℕ) (x : End), x ∈ [End.leg v 0, End.leg v 1, End.leg v 2] →
      ∃ l, x = End.leg v l := by
    intro v x hx
    rcases List.mem_cons.1 hx with h | hx
    · exact ⟨0, h⟩
    · rcases List.mem_cons.1 hx with h | hx
      · exact ⟨1, h⟩
      · exact ⟨2, List.mem_singleton.1 hx⟩
  have h1 : ((List.range d.ends).map End.tangle).Nodup :=
    (List.nodup_range).map fun a b h => Sum.inl.inj h
  have h3 : ((List.range d.caps).map End.cap).Nodup :=
    (List.nodup_range).map fun a b h => Sum.inr.inj (Sum.inr.inj h)
  have h2 : ((List.range d.vertices.length).flatMap
      fun v => [End.leg v 0, End.leg v 1, End.leg v 2]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩⟩
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact absurd (hleg h).2 (by decide)
        · exact absurd (hleg (List.mem_singleton.1 h)).2 (by decide)
      · intro h
        exact absurd (hleg (List.mem_singleton.1 h)).2 (by decide)
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := d.vertices.length))
      intro a b _ _ hab x hxa hxb
      obtain ⟨l, rfl⟩ := hmem a x hxa
      obtain ⟨l', h⟩ := hmem b _ hxb
      exact hab (hleg h).1
  unfold skeletonEnds
  refine List.Nodup.append (List.Nodup.append h1 h2 ?_) h3 ?_
  · intro x hx1 hx2
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx1
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hx2
    obtain ⟨l, h⟩ := hmem v _ hv
    exact Sum.inl_ne_inr h
  · intro x hx1 hx2
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx2
    rcases List.mem_append.1 hx1 with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact Sum.inl_ne_inr hi
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 h
      obtain ⟨l, h⟩ := hmem v _ hv
      exact Sum.inr_ne_inl (Sum.inr.inj h)

/-! ### Disjoint unions of valid diagrams -/

theorem strandEnds_juxt (a b : Diagram σ) :
    (juxt a b).strandEnds = a.strandEnds ++
      b.strandEnds.map (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) := by
  simp [strandEnds, juxt, List.flatMap_append, List.flatMap_map, List.map_flatMap]

theorem skeletonEnds_juxt_perm (a b : Diagram σ) :
    (juxt a b).skeletonEnds.Perm (a.skeletonEnds ++
      b.skeletonEnds.map (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps))) := by
  have h1 : (List.range (a.ends + b.ends)).map End.tangle =
      (List.range a.ends).map End.tangle ++ ((List.range b.ends).map End.tangle).map
        (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) := by
    rw [List.range_add, List.map_append, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [End.map, Nat.add_comm]
  have h2 : (List.range (a.vertices.length + b.vertices.length)).flatMap
        (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) =
      (List.range a.vertices.length).flatMap (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) ++
        ((List.range b.vertices.length).flatMap
          (fun v => [End.leg v 0, End.leg v 1, End.leg v 2])).map
          (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) := by
    rw [List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun i _ => ?_
    simp [End.map, Nat.add_comm]
  have h3 : (List.range (a.caps + b.caps)).map End.cap =
      (List.range a.caps).map End.cap ++ ((List.range b.caps).map End.cap).map
        (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) := by
    rw [List.range_add, List.map_append, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [End.map, Nat.add_comm]
  have e : (juxt a b).skeletonEnds =
      (List.range (a.ends + b.ends)).map End.tangle ++
        (List.range (a.vertices.length + b.vertices.length)).flatMap
          (fun v => [End.leg v 0, End.leg v 1, End.leg v 2]) ++
        (List.range (a.caps + b.caps)).map End.cap := by
    simp [skeletonEnds, juxt]
  rw [e, h1, h2, h3]
  simp only [skeletonEnds, List.map_append, List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
  refine List.Perm.trans ?_ (List.perm_append_comm_assoc _ _ _)
  refine List.Perm.append_left _ ?_
  exact List.perm_append_comm_assoc _ _ _

theorem marks_juxt_perm (a b : Diagram σ) :
    (juxt a b).marks.Perm (a.marks ++ b.marks.map (Mark.map (· + a.chords.length))) := by
  have e : (juxt a b).marks = (a.strands.map fun s => s.2.1).flatten ++
      ((b.strands.map fun s => s.2.1).flatten.map (Mark.map (· + a.chords.length)) ++
        (a.loops.flatten ++ b.loops.flatten.map (Mark.map (· + a.chords.length)))) := by
    simp [marks, words, juxt, List.map_flatten, Function.comp_def]
  rw [e]
  simp only [marks, words, List.flatten_append, List.map_append, List.append_assoc]
  refine List.Perm.append_left _ ?_
  exact List.perm_append_comm_assoc _ _ _

theorem filter_ne_wen_map (f : ℕ → ℕ) (l : List Mark) :
    (l.map (Mark.map f)).filter (fun x => x ≠ Mark.wen) =
      (l.filter (fun x => x ≠ Mark.wen)).map (Mark.map f) := by
  rw [List.filter_map]
  congr 2
  funext x
  rcases x with (c | c) | _ <;> rfl

/-- The disjoint union of two valid diagrams is valid. -/
theorem Valid.juxt {a b : Diagram σ} (ha : a.Valid) (hb : b.Valid) :
    (Diagram.juxt a b).Valid := by
  refine ⟨?_, ?_⟩
  · rw [strandEnds_juxt]
    exact ((ha.1.append (hb.1.map _))).trans (skeletonEnds_juxt_perm a b).symm
  · have hc : (Diagram.juxt a b).chords.length = a.chords.length + b.chords.length := by
      simp [Diagram.juxt]
    rw [hc, List.range_add, List.flatMap_append]
    refine ((marks_juxt_perm a b).filter _).trans ?_
    rw [List.filter_append, filter_ne_wen_map]
    refine (ha.2.append (hb.2.map _)).trans ?_
    refine List.Perm.append_left _ (List.Perm.of_eq ?_)
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun c _ => ?_
    simp [Mark.map, Nat.add_comm]

/-! ### The operations on valid diagrams -/

/-- The empty diagram is valid. -/
theorem valid_empty : (empty : Diagram σ).Valid :=
  ⟨List.Perm.refl _, List.Perm.refl _⟩

theorem proper_of_valid {d : Diagram σ} (h : d.Valid) : d.proper = d :=
  if_pos h

theorem proper_of_not_valid {d : Diagram σ} (h : ¬ d.Valid) : d.proper = empty :=
  if_neg h

theorem valid_proper (d : Diagram σ) : d.proper.Valid := by
  unfold proper
  split_ifs with h
  · exact h
  · exact valid_empty

theorem valid_properOp (f : Diagram σ → Diagram σ) (d : Diagram σ) : (properOp f d).Valid := by
  unfold properOp
  split_ifs with h
  · exact h
  · exact valid_proper d

theorem valid_properJuxt (a b : Diagram σ) : (properJuxt a b).Valid :=
  (valid_proper a).juxt (valid_proper b)

/-- On a valid diagram whose image is valid, the operation on valid diagrams is the operation
itself. -/
theorem properOp_of_valid {f : Diagram σ → Diagram σ} {d : Diagram σ} (h : d.Valid)
    (h' : (f d).Valid) : properOp f d = f d := by
  unfold properOp
  rw [proper_of_valid h, if_pos h']

/-- On valid diagrams, the disjoint union on valid diagrams is the disjoint union. -/
theorem properJuxt_of_valid {a b : Diagram σ} (ha : a.Valid) (hb : b.Valid) :
    properJuxt a b = juxt a b := by
  unfold properJuxt
  rw [proper_of_valid ha, proper_of_valid hb]

theorem proper_proper (d : Diagram σ) : d.proper.proper = d.proper :=
  proper_of_valid (valid_proper d)

theorem proper_empty : (empty : Diagram σ).proper = empty :=
  proper_of_valid valid_empty

/-- The empty diagram is a unit for the disjoint union. -/
theorem juxt_empty (d : Diagram σ) : juxt d empty = d := by
  obtain ⟨e, v, c, s, l, ch⟩ := d
  simp [juxt, empty, mk, ends, vertices, caps, strands, loops, chords]
  rfl

theorem properJuxt_empty (d : Diagram σ) : properJuxt d empty = d.proper := by
  unfold properJuxt
  rw [proper_empty, juxt_empty]

theorem properJuxt_proper_right (a b : Diagram σ) : properJuxt a b.proper = properJuxt a b := by
  unfold properJuxt
  rw [proper_proper]

theorem properOp_proper (f : Diagram σ → Diagram σ) (d : Diagram σ) :
    properOp f d.proper = properOp f d := by
  unfold properOp
  rw [proper_proper]

end WFoamB.Diagram

namespace WFoamB

open Diagram

variable {σ κ γ : Type} {M : Diagram σ → Diagram σ → Prop} {u : κ → Diagram σ → Diagram σ}
  {G : γ → Diagram σ}

/-- Every diagram generated by valid diagrams is valid. -/
theorem Generated.valid (hG : ∀ g, (G g).Valid) {d : Diagram σ} (h : Generated G u d) :
    d.Valid :=
  h Valid hG valid_empty (fun a b _ _ => valid_properJuxt a b)
    (fun _ _ _ a _ => valid_properOp _ a) (fun _ a _ => valid_properOp _ a)

/-- Congruent diagrams are equal or both valid, when the relation holds between valid diagrams
only: a diagram that is not valid is congruent to itself only. -/
theorem Cong.eq_or_valid (hM : ∀ a b, M a b → a.Valid ∧ b.Valid) {d d' : Diagram σ}
    (h : Cong M u d d') : d = d' ∨ (d.Valid ∧ d'.Valid) := by
  refine h (fun a b => a = b ∨ (a.Valid ∧ b.Valid)) ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    (fun a b hab => Or.inr (hM a b hab)) (fun a a' b b' _ _ => Or.inr
      ⟨valid_properJuxt a b, valid_properJuxt a' b'⟩)
    (fun _ _ D a b _ => Or.inr ⟨valid_properOp _ a, valid_properOp _ b⟩)
    (fun i a b _ => Or.inr ⟨valid_properOp _ a, valid_properOp _ b⟩)
  · rintro a b (rfl | ⟨ha, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha⟩
  · rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb', hc⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hc⟩

/-- On valid diagrams the congruence is respected by the disjoint union itself. -/
theorem Cong.juxt_of_valid {a a' b b' : Diagram σ} (ha : a.Valid) (ha' : a'.Valid)
    (hb : b.Valid) (hb' : b'.Valid) (h : Cong M u a a') (h' : Cong M u b b') :
    Cong M u (Diagram.juxt a b) (Diagram.juxt a' b') := by
  have h2 := Cong.juxt M u h h'
  rwa [properJuxt_of_valid ha hb, properJuxt_of_valid ha' hb'] at h2

/-- On valid diagrams with valid images the congruence is respected by the action of a wiring
diagram itself. -/
theorem Cong.rewire_of_valid {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) {a b : Diagram σ} (ha : a.Valid) (hb : b.Valid)
    (ha' : (Diagram.rewire D a).Valid) (hb' : (Diagram.rewire D b).Valid)
    (h : Cong M u a b) : Cong M u (Diagram.rewire D a) (Diagram.rewire D b) := by
  have h2 := Cong.rewire M u D h
  rwa [properOp_of_valid ha ha', properOp_of_valid hb hb'] at h2

/-- On valid diagrams with valid images the congruence is respected by an auxiliary operation
itself. -/
theorem Cong.aux_of_valid (i : κ) {a b : Diagram σ} (ha : a.Valid) (hb : b.Valid)
    (ha' : (u i a).Valid) (hb' : (u i b).Valid) (h : Cong M u a b) :
    Cong M u (u i a) (u i b) := by
  have h2 := Cong.aux M u i h
  rwa [properOp_of_valid ha ha', properOp_of_valid hb hb'] at h2

end WFoamB
