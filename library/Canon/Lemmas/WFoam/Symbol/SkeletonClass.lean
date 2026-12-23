import Canon.Lemmas.WFoam.Symbol.KeptOps
import Canon.Lemmas.WFoam.Symbol.WenPairs
import Canon.Lemmas.WFoam.Symbol.OnOwnSkeleton
import Canon.Lemmas.WFoam.Symbol.AltClass

/-!
# Diagrams without crossings on one skeleton are congruent

The skeleta of two foam diagrams with the same class among the skeleta are congruent by the
relations of foams alone (`WFoamB.cong_skeleton_of_cong`,
`WFoamB.classOf_skeleton_eq_wTF`, `WFoamB.classOf_skeleton_eq_wTFo`): the relations respect
forgetting all crossings, and so do the operations. So a foam skeleton carries one foam without
crossings.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ τ : Type}

/-- A change of the words that keeps the wens of every word keeps the skeleton. -/
theorem skeleton_mapWords (d : Diagram σ) {g : List Mark → List Mark}
    (hg : ∀ w, wenCount (g w) = wenCount w) :
    ((d.mapWords g).skeleton : Diagram τ) = d.skeleton := by
  have h : ∀ w : List Mark, ((g w).filter fun x => decide (x = Mark.wen)) =
      w.filter fun x => decide (x = Mark.wen) := fun w => by
    rw [List.filter_eq, List.filter_eq]
    exact congrArg (List.replicate · Mark.wen) (hg w)
  unfold skeleton mapWords setStrands setLoops
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, List.map_map]
  congr 1
  · exact List.map_congr_left fun s _ => congrArg (fun w => (s.1, w, s.2.2)) (h s.2.1)
  · exact List.map_congr_left fun w _ => h w

/-- Renaming the marks, wens to wens only, keeps the skeleton. -/
theorem skeleton_mapMarks (d : Diagram σ) {f : Mark → Mark}
    (hf : ∀ z, f z = Mark.wen ↔ z = Mark.wen) :
    ((d.mapMarks f).skeleton : Diagram τ) = d.skeleton :=
  skeleton_mapWords d (WFoamB.wenCount_map f hf)

/-- Exchanging two passages keeps the skeleton. -/
theorem skeleton_swapMarks (d : Diagram σ) {x y : Mark} (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) :
    ((d.swapMarks x y).skeleton : Diagram τ) = d.skeleton := by
  refine skeleton_mapMarks d fun z => ?_
  by_cases hz : z = Mark.wen
  · subst hz
    simp [Ne.symm hx, Ne.symm hy]
  · simp only [hz, iff_false]
    split_ifs <;> assumption

/-- Putting a passage on an edge keeps the skeleton. -/
theorem skeleton_insertAt (d : Diagram σ) (ε : End) {x : Mark} (hx : x ≠ Mark.wen) :
    ((insertAt ε x d).skeleton : Diagram τ) = d.skeleton := by
  unfold skeleton insertAt setStrands
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [List.filter_append, hx]

/-- Removing a wen that is the mark nearest to an end commutes with keeping chords, and the
wen stays the mark nearest to the end. -/
theorem kept_dropAt {d : Diagram σ} (hd : d.strandEnds.Nodup) {ε : End}
    (h : NextTo Mark.wen ε d) (S : Finset ℕ) :
    NextTo Mark.wen ε (d.kept S) ∧ (dropAt ε d).kept S = dropAt ε (d.kept S) := by
  obtain ⟨s', hs', h'⟩ := h
  have hw : ∀ t : List Mark, Mark.keep S (Mark.wen :: t) = Mark.wen :: Mark.keep S t :=
    fun t => Mark.keep_cons_of_within (Mark.within_wen S) t
  have hlast : ∀ t : List Mark, t.getLast? = some Mark.wen →
      Mark.keep S t = Mark.keep S t.dropLast ++ [Mark.wen] := fun t ht => by
    obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.1 ht
    rw [List.dropLast_concat, Mark.keep_append]
    rfl
  refine ⟨⟨(s'.1, Mark.keep S s'.2.1, s'.2.2), List.mem_map.2 ⟨s', hs', rfl⟩, ?_⟩, ?_⟩
  · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h2
      exact Or.inl ⟨h1, by rw [ht, hw]; rfl⟩
    · exact Or.inr ⟨h1, by rw [hlast _ h2]; simp⟩
  · unfold dropAt kept reword setStrands
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply]
    by_cases h1 : s.1 = ε
    · rw [if_pos h1, if_pos h1]
      obtain rfl : s = s' := eq_of_common_end hd hs hs' (Or.inl h1) (h'.imp And.left And.left)
      obtain ⟨-, h2⟩ | ⟨h2, -⟩ := h'
      · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h2
        rw [ht, hw]
        rfl
      · exact absurd (h1.trans h2.symm) (ends_ne_of_nodup hd hs)
    · by_cases h2 : s.2.2 = ε
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        obtain rfl : s = s' := eq_of_common_end hd hs hs' (Or.inr h2) (h'.imp And.left And.left)
        obtain ⟨h3, -⟩ | ⟨-, h3⟩ := h'
        · exact absurd h3 h1
        · rw [hlast _ h3, List.dropLast_concat]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

/-- The removal of the mark nearest to an end keeps the ends of the edges. -/
theorem strandEnds_dropAt (d : Diagram σ) (ε : End) :
    (dropAt ε d).strandEnds = d.strandEnds := by
  unfold strandEnds dropAt setStrands
  rw [strands_mk, List.flatMap_map]
  exact List.flatMap_congr fun s _ => by split_ifs <;> rfl

/-- The skeleton is a skeleton. -/
theorem skeleton_skeleton (d : Diagram σ) :
    ((d.skeleton : Diagram σ).skeleton : Diagram τ) = d.skeleton := by
  rw [← kept_empty, skeleton_kept]

/-- The move CW is compatible with keeping some of the crossings. -/
theorem kept_moveCW {d d' : Diagram Bool} (hd : d.Valid) (h : MoveCW d d') (S : Finset ℕ) :
    MoveCW (d.kept S) (d'.kept S) := by
  obtain ⟨k, hk, hn, rfl⟩ := h
  obtain ⟨h1, h2⟩ := kept_dropAt (HasSkeleton.nodup_strandEnds hd.1) hn S
  exact ⟨k, hk, h1, h2⟩

/-- The move TV is compatible with keeping some of the crossings. -/
theorem kept_moveTV {d d' : Diagram Bool} (hd : d.Valid) (h : MoveTV d d') (S : Finset ℕ) :
    MoveTV (d.kept S) (d'.kept S) := by
  obtain ⟨v, hv, h0, h1, h2, rfl⟩ := h
  have n0 := (HasSkeleton.nodup_strandEnds hd.1)
  have n1 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by rw [strandEnds_dropAt]; exact n0
  have n2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
    rw [strandEnds_dropAt]; exact n1
  obtain ⟨a0, b0⟩ := kept_dropAt n0 h0 S
  obtain ⟨a1, b1⟩ := kept_dropAt n1 h1 S
  obtain ⟨a2, b2⟩ := kept_dropAt n2 h2 S
  rw [b0] at a1
  rw [b1, b0] at a2
  refine ⟨v, hv, a0, a1, a2, ?_⟩
  rw [← b0, ← b1, ← b2]
  rfl

end Diagram

/-- A relation of orientable w-tangled foams does not change the skeleton, up to equality on a
skeleton. -/
theorem ORel.same_skeleton {d d' : Diagram Bool} (h : ORel d d') :
    Same (d.skeleton : Diagram Bool) d'.skeleton := by
  have key : ∀ {e : Diagram Bool}, (e.skeleton : Diagram Bool) = d.skeleton →
      Same (d.skeleton : Diagram Bool) e.skeleton := fun he => by
    rw [he]
    exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  obtain ⟨hd, -, h | h | h | h | h | h | h | h⟩ := h
  · exact h.skeleton
  · obtain ⟨a, -, b, -, rfl⟩ := h
    exact key (skeleton_mapMarks d (mark_map_eq_wen _))
  · obtain ⟨c, -, -, rfl⟩ := h
    exact key (skeleton_swapMarks d (over_ne_wen c) (under_ne_wen c))
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    exact key (by rw [removeChords_eq_kept hd, skeleton_kept])
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    exact key (by rw [skeleton_swapMarks _ (under_ne_wen b) (under_ne_wen c),
      skeleton_swapMarks _ (under_ne_wen a) (over_ne_wen c),
      skeleton_swapMarks _ (over_ne_wen a) (over_ne_wen b)])
  · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
    refine key ?_
    unfold moveR4
    dsimp only
    have h1 : ∀ (X : Diagram Bool) (cs : List Bool),
        ((X.setChords cs).skeleton : Diagram Bool) = X.skeleton := fun _ _ => rfl
    rw [h1, skeleton_insertAt _ _ (by cases up <;> exact Sum.inl_ne_inr),
      skeleton_insertAt _ _ (by cases up <;> exact Sum.inl_ne_inr)]
    refine skeleton_mapWords d (WFoamB.wenCount_flatMap _ fun z => ?_)
    by_cases hz : z = Mark.wen
    · subst hz
      cases up <;> rfl
    · simp only [hz, if_false]
      split_ifs <;> cases up <;>
        first | rfl | exact List.count_eq_zero.mpr (by simpa using Ne.symm hz)
  · obtain ⟨a, -, b, -, -, rfl⟩ := h
    exact key (skeleton_swapMarks d (over_ne_wen a) (over_ne_wen b))
  · obtain ⟨c, -, k, -, -, rfl⟩ := h
    exact key (by rw [removeChords_eq_kept hd, skeleton_kept])

/-- The skeleta of diagrams related by a relation of orientable w-tangled foams are related
in the same way. -/
theorem ORel.skeleton {d d' : Diagram Bool} (h : ORel d d') :
    ORel d.skeleton d'.skeleton :=
  ⟨h.1.skeleton, h.2.1.skeleton, Or.inl h.same_skeleton⟩

/-- The skeleta of diagrams related by a relation of w-tangled foams are congruent. -/
theorem WRel.cong_skeleton {κ : Type} {u : κ → Diagram Bool → Diagram Bool}
    {d d' : Diagram Bool} (h : WRel d d') : Cong WRel u d.skeleton d'.skeleton := by
  rcases h with h | ⟨hd, hd', h | h | h | h⟩
  · exact Cong.of _ _ (Or.inl h.skeleton)
  · obtain ⟨c, -, rfl | ⟨-, rfl⟩⟩ := h
    · rw [skeleton_mapWords d (wenCount_swapAdj _ _)]
      exact Cong.refl _ _ _
    · rw [show ∀ X : Diagram Bool, ((X.modifyChord not c).skeleton : Diagram Bool) = X.skeleton
        from fun _ => rfl, skeleton_mapWords d (wenCount_swapAdj _ _)]
      exact Cong.refl _ _ _
  · obtain rfl := h
    rw [← kept_empty, ← kept_empty]
    exact cong_kept_mapWords_dropWens hd ∅
  · refine Cong.of _ _ (Or.inr ⟨hd.skeleton, hd'.skeleton, Or.inr (Or.inr (Or.inl ?_))⟩)
    rw [← kept_empty, ← kept_empty]
    exact kept_moveCW hd h ∅
  · refine Cong.of _ _ (Or.inr ⟨hd.skeleton, hd'.skeleton, Or.inr (Or.inr (Or.inr ?_))⟩)
    rw [← kept_empty, ← kept_empty]
    exact kept_moveTV hd h ∅

/-- Forgetting the crossings commutes with the disjoint union on valid diagrams. -/
theorem proper_skeleton_properJuxt (x y : Diagram Bool) :
    (properJuxt x y).proper.skeleton =
      properJuxt (x.proper.skeleton : Diagram Bool) y.proper.skeleton := by
  rw [proper_of_valid (valid_properJuxt x y),
    properJuxt_of_valid (valid_proper x).skeleton (valid_proper y).skeleton]
  unfold properJuxt
  rw [← kept_empty, ← kept_empty, ← kept_empty, kept_juxt]
  rfl

/-- Forgetting the crossings commutes with the action of a wiring diagram on valid diagrams. -/
theorem proper_skeleton_properOp_rewire {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (x : Diagram Bool) :
    (properOp (Diagram.rewire D) x).proper.skeleton =
      properOp (Diagram.rewire D) (x.proper.skeleton : Diagram Bool) := by
  rw [proper_of_valid (valid_properOp _ x),
    properOp_of_valid (valid_proper x).skeleton ((valid_proper x).skeleton.rewire D)]
  have h1 : properOp (Diagram.rewire D) x = Diagram.rewire D x.proper :=
    if_pos ((valid_proper x).rewire D)
  rw [h1, ← kept_empty, ← kept_empty, kept_rewire]

/-- An operation that keeps valid diagrams valid and commutes with keeping some of the crossings
commutes with forgetting the crossings on valid diagrams. -/
theorem proper_skeleton_properOp_of_commutesKept {f : Diagram Bool → Diagram Bool}
    (hf : ∀ a, a.Valid → (f a).Valid) (hc : ∀ a, a.Valid → CommutesKept f a) (x : Diagram Bool) :
    (properOp f x).proper.skeleton = properOp f (x.proper.skeleton : Diagram Bool) := by
  rw [proper_of_valid (valid_properOp _ x)]
  have h1 : properOp f x = f x.proper := if_pos (hf _ (valid_proper x))
  obtain ⟨B, -, -, h3⟩ := hc _ (valid_proper x)
  have h2 := h3 ∅ (Finset.empty_subset _)
  rw [Finset.biUnion_empty, kept_empty, kept_empty] at h2
  rw [h1, ← h2, properOp_of_valid (valid_proper x).skeleton]
  rw [h2]
  exact (hf _ (valid_proper x)).skeleton

/-- When the relations and the operations respect forgetting the crossings, diagrams with the
same class among the skeleta have congruent skeleta. -/
theorem cong_skeleton_of_cong {κ : Type} {M : Diagram Bool → Diagram Bool → Prop}
    {u : κ → Diagram Bool → Diagram Bool} (hM : ∀ a b, M a b → a.Valid ∧ b.Valid)
    (hMs : ∀ a b, M a b → Cong M u a.skeleton b.skeleton)
    (hu : ∀ i a, a.Valid → (u i a).Valid)
    (hc : ∀ i a, a.Valid → CommutesKept (u i) a) {a b : Diagram Bool}
    (h : Cong (fun d d' => M d d' ∨ Forget d d') u a b) :
    Cong M u a.proper.skeleton b.proper.skeleton := by
  refine h (fun x y => Cong M u x.proper.skeleton y.proper.skeleton)
    ⟨fun _ => Cong.refl _ _ _, fun h => Cong.symm _ _ h, fun h h' => Cong.trans _ _ h h'⟩
    ?_ ?_ ?_ ?_
  · rintro x y (hxy | ⟨hx, rfl⟩)
    · rw [proper_of_valid (hM x y hxy).1, proper_of_valid (hM x y hxy).2]
      exact hMs x y hxy
    · rw [proper_of_valid hx, proper_of_valid hx.skeleton, skeleton_skeleton]
      exact Cong.refl _ _ _
  · intro x x' y y' h1 h2
    rw [proper_skeleton_properJuxt, proper_skeleton_properJuxt]
    exact Cong.juxt _ _ h1 h2
  · intro ins out D x y h1
    rw [proper_skeleton_properOp_rewire, proper_skeleton_properOp_rewire]
    exact Cong.rewire _ _ D h1
  · intro i x y h1
    rw [proper_skeleton_properOp_of_commutesKept (hu i) (hc i),
      proper_skeleton_properOp_of_commutesKept (hu i) (hc i)]
    exact Cong.aux _ _ i h1

/-- Valid diagrams on one skeleton of w-tangled foams have the same foam without crossings. -/
theorem classOf_skeleton_eq_wTF {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : (Quot.mk _ a : Skeleton WRel foamAux) = Quot.mk _ b) :
    classOf WRel foamAux a.skeleton = classOf WRel foamAux b.skeleton := by
  have h' := cong_skeleton_of_cong (M := WRel) (u := foamAux)
    (fun _ _ hab => valid_of_wRel hab) (fun _ _ hab => hab.cong_skeleton)
    (fun i a ha => valid_foamAux ha i) (fun i a ha => commutesKept_foamAux ha i)
    ((Cong.equivalence _ foamAux).eqvGen_iff.1 (Quot.eqvGen_exact h))
  rw [proper_of_valid ha, proper_of_valid hb] at h'
  exact classOf_eq h'

/-- Valid diagrams on one skeleton of orientable w-tangled foams have the same foam without
crossings. -/
theorem classOf_skeleton_eq_wTFo {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : (Quot.mk _ a : Skeleton ORel ofoamAux) = Quot.mk _ b) :
    classOf ORel ofoamAux a.skeleton = classOf ORel ofoamAux b.skeleton := by
  have h' := cong_skeleton_of_cong (M := ORel) (u := ofoamAux)
    (fun _ _ hab => ⟨hab.1, hab.2.1⟩) (fun _ _ hab => Cong.of _ _ hab.skeleton)
    (fun i a ha => valid_ofoamAux ha i) (fun i a ha => commutesKept_ofoamAux ha i)
    ((Cong.equivalence _ ofoamAux).eqvGen_iff.1 (Quot.eqvGen_exact h))
  rw [proper_of_valid ha, proper_of_valid hb] at h'
  exact classOf_eq h'

end WFoamB
