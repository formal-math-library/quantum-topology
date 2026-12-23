import Canon.Lemmas.WFoam.SKTG.Graph
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen
import Canon.Lemmas.WFoam.WenCancel

/-!
# A chord between two places as two unzips of an inserted twist

Cut the one or two edges or closed components at two places, let the two incoming halves meet at
a new vertex `n`, the two outgoing halves start at a new vertex `n + 1`, and join the new
vertices by their distinguished edge. Inserting the twisted bubble with a chord between its two
strands into that edge and unzipping twice gives back the edges, with a chord between the two
places.

## Main results

* `WFoamB.SKTG.twistChord`, `WFoamB.SKTG.reglue`: the twisted bubble with a chord and the
  composite of the three operations.
* `WFoamB.SKTG.insert_twistChord`, `WFoamB.SKTG.unzipWith_inserted`: the two intermediate
  diagrams.
* `WFoamB.SKTG.reglue_two_edges`, `WFoamB.SKTG.reglue_one_edge`, `WFoamB.SKTG.reglue_edge_loop`,
  `WFoamB.SKTG.reglue_two_loops`, `WFoamB.SKTG.reglue_one_loop`.
-/

namespace WFoamB

open Diagram

namespace SKTG

/-- The twisted bubble with one chord between its two strands. -/
def twistChord : Diagram Unit :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [Mark.over 0], End.leg 1 2),
      (End.leg 0 1, [Mark.under 0], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] [()]

/-- The graph `g` with the twisted bubble with a chord inserted at the new vertex `n` and both
new edges unzipped. -/
def reglue (n : ℕ) (g : Diagram Unit) : Diagram Unit :=
  unzipWith (n + 1) n [] [] (unzipWith n (n + 2) [] [] (insert (End.leg n 0) g twistChord))

/-- The edges of a graph cut at two places: the incoming halves from `a` and `c` meet at the
vertex `n`, the other edges are `R`. -/
def cutStrands (n : ℕ) (a c : End) (R : List Strand) : List Strand :=
  (End.leg n 0, [], End.leg (n + 1) 0) :: (a, [], End.leg n 1) :: (c, [], End.leg n 2) :: R

variable {k : ℕ} {vs : List Bool} {R : List Strand} {loops : List (List Mark)} {a c : End}

/-- An end of a skeleton with `k` tangle ends and `n` vertices, or the leg `1` or `2` of one more
vertex. -/
def OldEnd (k n : ℕ) (ε : End) : Prop :=
  ε ∈ skelEnds k n 0 ∨ ε = End.leg (n + 1) 1 ∨ ε = End.leg (n + 1) 2

theorem tangle_inj' {i j : ℕ} : End.tangle i = End.tangle j ↔ i = j :=
  ⟨Sum.inl.inj, congrArg _⟩

theorem OldEnd.ne_leg {n v : ℕ} {ε : End} (h : OldEnd k n ε) (l : Leg) (hv : n ≤ v)
    (hv' : v ≠ n + 1) : ε ≠ End.leg v l := by
  rintro rfl
  rcases h with h | h | h
  · simp [skelEnds, leg_inj, tangle_ne_leg] at h
    omega
  · exact hv' (leg_inj.1 h).1
  · exact hv' (leg_inj.1 h).1

theorem OldEnd.ne_tangle {n i : ℕ} {ε : End} (h : OldEnd k n ε) (hi : k ≤ i) :
    ε ≠ End.tangle i := by
  rintro rfl
  rcases h with h | h | h
  · simp [skelEnds, tangle_inj', tangle_ne_leg] at h
    omega
  · exact tangle_ne_leg _ _ _ h
  · exact tangle_ne_leg _ _ _ h

theorem map_tangle' (f g h : ℕ → ℕ) (i : ℕ) : End.map f g h (End.tangle i) = End.tangle (f i) :=
  rfl

theorem map_leg' (f g h : ℕ → ℕ) (v : ℕ) (l : Leg) :
    End.map f g h (End.leg v l) = End.leg (g v) l :=
  rfl

/-- The ends of a skeleton with one more vertex. -/
theorem skelEnds_succ (k n : ℕ) :
    skelEnds k (n + 1) 0 = skelEnds k n 0 ++ [End.leg n 0, End.leg n 1, End.leg n 2] := by
  simp [skelEnds, List.range_succ]

/-- Renumbering above a skeleton keeps its ends. -/
theorem map_skelEnds_shiftDown {n : ℕ} {us : List ℕ} (hu : ∀ u ∈ us, n ≤ u) :
    (skelEnds k n 0).map (End.map id (shiftDown us) id) = skelEnds k n 0 := by
  refine (List.map_congr_left fun ε hε => ?_).trans (List.map_id _)
  rcases ε with i | ⟨v, l⟩ | c
  · rfl
  · have hε' : End.leg v l ∈ skelEnds k n 0 := hε
    have hv : v < n := by
      simp [skelEnds, leg_inj, tangle_ne_leg] at hε'
      omega
    have e : shiftDown us v = v := by
      rw [shiftDown, List.filter_eq_nil_iff.2 fun u hu' => by have := hu u hu'; simp; omega]
      rfl
    exact congrArg (fun v => (Sum.inr (Sum.inl (v, l)) : End)) e
  · rfl

theorem eraseIdx_vertices (vs : List Bool) :
    ((vs ++ [true, false, false, true]).eraseIdx (vs.length + 2)).eraseIdx vs.length =
        vs ++ [false, true] ∧
      ((vs ++ [false, true]).eraseIdx (vs.length + 1)).eraseIdx vs.length = vs := by
  simp [List.eraseIdx_append_of_length_le]

theorem shiftDown_new (n : ℕ) :
    shiftDown [n, n + 2] (n + 1) = n ∧ shiftDown [n, n + 2] (n + 3) = n + 1 := by
  simp [shiftDown]

section Cut

variable (hh : (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops
  ([] : List Unit)).HasSkeleton)

include hh

/-- The two starts and the other ends of the cut edges. -/
theorem cut_ends_perm :
    (a :: c :: endsOf R).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]) := by
  have h : (endsOf (cutStrands vs.length a c R)).Perm (skelEnds k (vs ++ [true, false]).length 0) :=
    hh
  rw [List.length_append, show [true, false].length = 1 + 1 from rfl, ← Nat.add_assoc,
    skelEnds_succ, skelEnds_succ] at h
  rw [List.perm_iff_count] at h ⊢
  intro x
  have := h x
  simp only [cutStrands, endsOf_cons, List.count_cons, List.count_append, List.count_nil] at this ⊢
  omega

theorem cut_old :
    OldEnd k vs.length a ∧ OldEnd k vs.length c ∧
      ∀ s ∈ R, OldEnd k vs.length s.1 ∧ OldEnd k vs.length s.2.2 := by
  have h : ∀ ε ∈ a :: c :: endsOf R, OldEnd k vs.length ε := fun ε hε => by
    simpa [OldEnd] using (cut_ends_perm hh).subset hε
  exact ⟨h a (by simp), h c (by simp), fun s hs =>
    ⟨h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩))),
      h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩)))⟩⟩

/-- The twisted bubble with a chord inserted into the edge between the two new vertices. -/
theorem insert_twistChord :
    insert (End.leg vs.length 0) (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length a c R) loops []) twistChord =
      Diagram.mk k (vs ++ [true, false, false, true]) 0
        ((End.leg (vs.length + 3) 0, [], End.leg (vs.length + 1) 0) ::
          (End.leg vs.length 0, [], End.leg (vs.length + 2) 0) ::
          (a, [], End.leg vs.length 1) :: (c, [], End.leg vs.length 2) ::
          (R ++ [(End.leg (vs.length + 2) 2, [Mark.over 0], End.leg (vs.length + 3) 2),
            (End.leg (vs.length + 2) 1, [Mark.under 0], End.leg (vs.length + 3) 1)]))
        loops [()] := by
  obtain ⟨ha, hc, hR⟩ := cut_old hh
  have hT : ∀ i, k ≤ i → R.find? (fun s => decide (s.1 = End.tangle i)) = none ∧
      R.find? (fun s => decide (s.2.2 = End.tangle i)) = none := fun i hi =>
    ⟨List.find?_eq_none.2 fun s hs => by simp [(hR s hs).1.ne_tangle hi],
      List.find?_eq_none.2 fun s hs => by simp [(hR s hs).2.ne_tangle hi]⟩
  have hM1 : ∀ w e, (End.tangle k, w, e) ∉ R := fun w e h => (hR _ h).1.ne_tangle le_rfl rfl
  have hM2 : ∀ w e, (e, w, End.tangle (k + 1)) ∉ R := fun w e h =>
    (hR _ h).2.ne_tangle (Nat.le_succ k) rfl
  simp [cutStrands, insert, twistChord, strandAt, juxt, Insertable, isOut, strandInto, strandFrom,
    map_tangle', map_leg', tangle_inj', leg_inj, leg_ne_tangle, tangle_ne_leg, Mark.map, fuse,
    ha.ne_tangle le_rfl, hc.ne_tangle le_rfl, hT k le_rfl, hT (k + 1) (Nat.le_succ k), hM1, hM2,
    List.erase_append, Nat.add_comm 1 k, show 1 + (vs.length + 2) = vs.length + 3 by omega]

/-- After the first unzip the two places lie on the edges into the vertex `n + 1`, which is the
last new vertex. -/
theorem unzipWith_inserted :
    unzipWith vs.length (vs.length + 2) [] [] (insert (End.leg vs.length 0)
        (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops []) twistChord) =
      Diagram.mk k (vs ++ [false, true]) 0
        ((End.map id (shiftDown [vs.length, vs.length + 2]) id c, [Mark.under 0],
            End.leg (vs.length + 1) 1) ::
          (End.map id (shiftDown [vs.length, vs.length + 2]) id a, [Mark.over 0],
            End.leg (vs.length + 1) 2) ::
          (End.leg (vs.length + 1) 0, [], End.leg vs.length 0) ::
          R.map fun s => (End.map id (shiftDown [vs.length, vs.length + 2]) id s.1, s.2.1,
            End.map id (shiftDown [vs.length, vs.length + 2]) id s.2.2))
        loops [()] := by
  obtain ⟨ha, hc, hR⟩ := cut_old hh
  have hL : ∀ j, j ≠ 1 → ∀ l,
      R.find? (fun s => decide (s.1 = End.leg (vs.length + j) l)) = none ∧
      R.find? (fun s => decide (s.2.2 = End.leg (vs.length + j) l)) = none := fun j hj l =>
    ⟨List.find?_eq_none.2 fun s hs => by
        simp [(hR s hs).1.ne_leg l (Nat.le_add_right _ j) (by omega)],
      List.find?_eq_none.2 fun s hs => by
        simp [(hR s hs).2.ne_leg l (Nat.le_add_right _ j) (by omega)]⟩
  have hM3 : ∀ l w e, (End.leg (vs.length + 2) l, w, e) ∉ R := fun l w e h =>
    (hR _ h).1.ne_leg l (Nat.le_add_right _ 2) (by omega) rfl
  obtain ⟨hv1, -⟩ := eraseIdx_vertices vs
  obtain ⟨hsa, hsb⟩ := shiftDown_new vs.length
  rw [insert_twistChord hh]
  simp [unzipWith, strandInto, strandFrom, leg_inj, fuse, ha.ne_leg, hc.ne_leg, hL, hM3,
    List.erase_append, mapEnds, map_leg', hsa, hsb, hv1]

end Cut

/-- Renumbering above a skeleton keeps edges between its ends. -/
theorem map_rest {n : ℕ} {rest : List Strand}
    (hb : ∀ s ∈ rest, s.1 ∈ skelEnds k n 0 ∧ s.2.2 ∈ skelEnds k n 0) (us : List ℕ)
    (hu : ∀ u ∈ us, n ≤ u) :
    rest.map (fun s => (End.map id (shiftDown us) id s.1, s.2.1,
      End.map id (shiftDown us) id s.2.2)) = rest :=
  (List.map_congr_left fun s hs => by
    have e := List.map_inj_left.1 ((map_skelEnds_shiftDown (k := k) hu).trans (List.map_id _).symm)
    obtain ⟨h1, h2⟩ := hb s hs
    rw [e _ h1, e _ h2]
    rfl).trans (List.map_id' _)

/-- An end of a skeleton is no leg of a later vertex. -/
theorem ne_of_mem_skelEnds {n v : ℕ} {ε : End} (h : ε ∈ skelEnds k n 0) (l : Leg) (hv : n ≤ v) :
    ε ≠ End.leg v l := by
  rintro rfl
  simp [skelEnds, leg_inj, tangle_ne_leg] at h
  omega

/-- Renumbering above a skeleton fixes its ends. -/
theorem map_mem_skelEnds {n : ℕ} {us : List ℕ} {ε : End} (h : ε ∈ skelEnds k n 0)
    (hu : ∀ u ∈ us, n ≤ u) : End.map id (shiftDown us) id ε = ε :=
  List.map_inj_left.1 ((map_skelEnds_shiftDown (k := k) hu).trans (List.map_id _).symm) ε h

section Glue

variable {rest : List Strand} {b e : End}
  (hrest : ∀ s ∈ rest, s.1 ∈ skelEnds k vs.length 0 ∧ s.2.2 ∈ skelEnds k vs.length 0)

include hrest

/-- **A chord between two edges.** -/
theorem reglue_two_edges
    (ha : a ∈ skelEnds k vs.length 0) (hb : b ∈ skelEnds k vs.length 0)
    (hc : c ∈ skelEnds k vs.length 0) (he : e ∈ skelEnds k vs.length 0)
    (hh : (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c
        ((End.leg (vs.length + 1) 1, [], b) ::
          (End.leg (vs.length + 1) 2, [], e) ::
          rest)) loops ([] : List Unit)).HasSkeleton) :
    reglue vs.length (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c
        ((End.leg (vs.length + 1) 1, [], b) ::
          (End.leg (vs.length + 1) 2, [], e) ::
          rest)) loops []) =
      Diagram.mk k vs 0 ((a, [Mark.over 0], b) :: (c, [Mark.under 0], e) :: rest) loops
        [()] := by
  obtain ⟨-, hv2⟩ := eraseIdx_vertices vs
  obtain ⟨hsa, -⟩ := shiftDown_new vs.length
  have fa := fun us hu => map_mem_skelEnds (us := us) ha hu
  have na := fun v l hv => ne_of_mem_skelEnds (v := v) ha l hv
  have fb := fun us hu => map_mem_skelEnds (us := us) hb hu
  have fc := fun us hu => map_mem_skelEnds (us := us) hc hu
  have nc := fun v l hv => ne_of_mem_skelEnds (v := v) hc l hv
  have fe := fun us hu => map_mem_skelEnds (us := us) he hu
  have ne := fun v l hv => ne_of_mem_skelEnds (v := v) he l hv
  unfold reglue
  rw [unzipWith_inserted hh]
  simp [unzipWith, strandInto, strandFrom, leg_inj, fuse, mapEnds, map_leg', map_rest hrest, hsa,
    hv2, fa, fb, fc, fe, na, nc, ne]

/-- **A chord on one edge.** -/
theorem reglue_one_edge
    (ha : a ∈ skelEnds k vs.length 0) (hb : b ∈ skelEnds k vs.length 0)
    (hh : (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a (End.leg (vs.length + 1) 1)
        ((End.leg (vs.length + 1) 2, [], b) ::
          rest)) loops ([] : List Unit)).HasSkeleton) :
    reglue vs.length (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length a (End.leg (vs.length + 1) 1)
        ((End.leg (vs.length + 1) 2, [], b) ::
          rest)) loops []) =
      Diagram.mk k vs 0 ((a, [Mark.over 0, Mark.under 0], b) :: rest) loops
        [()] := by
  obtain ⟨-, hv2⟩ := eraseIdx_vertices vs
  obtain ⟨hsa, -⟩ := shiftDown_new vs.length
  have fa := fun us hu => map_mem_skelEnds (us := us) ha hu
  have na := fun v l hv => ne_of_mem_skelEnds (v := v) ha l hv
  have fb := fun us hu => map_mem_skelEnds (us := us) hb hu
  have nb := fun v l hv => ne_of_mem_skelEnds (v := v) hb l hv
  unfold reglue
  rw [unzipWith_inserted hh]
  simp [unzipWith, strandInto, strandFrom, leg_inj, fuse, mapEnds, map_leg', map_rest hrest, hsa,
    hv2, fa, fb, na, nb]

/-- **A chord between an edge and a closed component.** -/
theorem reglue_edge_loop
    (ha : a ∈ skelEnds k vs.length 0) (hb : b ∈ skelEnds k vs.length 0)
    (hh : (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a (End.leg (vs.length + 1) 2)
        ((End.leg (vs.length + 1) 1, [], b) ::
          rest)) loops ([] : List Unit)).HasSkeleton) :
    reglue vs.length (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length a (End.leg (vs.length + 1) 2)
        ((End.leg (vs.length + 1) 1, [], b) ::
          rest)) loops []) =
      Diagram.mk k vs 0 ((a, [Mark.over 0], b) :: rest) ([Mark.under 0] :: loops)
        [()] := by
  obtain ⟨-, hv2⟩ := eraseIdx_vertices vs
  obtain ⟨hsa, -⟩ := shiftDown_new vs.length
  have fa := fun us hu => map_mem_skelEnds (us := us) ha hu
  have na := fun v l hv => ne_of_mem_skelEnds (v := v) ha l hv
  have fb := fun us hu => map_mem_skelEnds (us := us) hb hu
  unfold reglue
  rw [unzipWith_inserted hh]
  simp [unzipWith, strandInto, strandFrom, leg_inj, fuse, mapEnds, map_leg', map_rest hrest, hsa,
    hv2, fa, fb, na]

/-- **A chord between two closed components.** -/
theorem reglue_two_loops
    (hh : (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length (End.leg (vs.length + 1) 1) (End.leg (vs.length + 1) 2)
        rest) loops ([] : List Unit)).HasSkeleton) :
    reglue vs.length (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length (End.leg (vs.length + 1) 1) (End.leg (vs.length + 1) 2)
        rest) loops []) =
      Diagram.mk k vs 0 rest ([Mark.over 0] :: [Mark.under 0] :: loops)
        [()] := by
  obtain ⟨-, hv2⟩ := eraseIdx_vertices vs
  obtain ⟨hsa, -⟩ := shiftDown_new vs.length
  unfold reglue
  rw [unzipWith_inserted hh]
  simp [unzipWith, strandInto, strandFrom, leg_inj, fuse, mapEnds, map_leg', map_rest hrest, hsa,
    hv2]

/-- **A chord on one closed component.** -/
theorem reglue_one_loop
    (hh : (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length (End.leg (vs.length + 1) 2) (End.leg (vs.length + 1) 1)
        rest) loops ([] : List Unit)).HasSkeleton) :
    reglue vs.length (Diagram.mk k (vs ++ [true, false]) 0
        (cutStrands vs.length (End.leg (vs.length + 1) 2) (End.leg (vs.length + 1) 1)
        rest) loops []) =
      Diagram.mk k vs 0 rest ([Mark.under 0, Mark.over 0] :: loops)
        [()] := by
  obtain ⟨-, hv2⟩ := eraseIdx_vertices vs
  obtain ⟨hsa, -⟩ := shiftDown_new vs.length
  unfold reglue
  rw [unzipWith_inserted hh]
  simp [unzipWith, strandInto, strandFrom, leg_inj, fuse, mapEnds, map_leg', map_rest hrest, hsa,
    hv2]

end Glue

end SKTG

end WFoamB
