import Canon.Lemmas.WFoam.SKTG.StickBinary

/-!
# The foam of a stick-on with the closed components cut open

The foam of a stick-on of knotted graphs, with the closed components cut open, is the closing
step of the stick-on of the two foams so cut open, the place being the edge cut open at the
start or the pair of the closed component. The new foam vertex has the type of the direction
of the edge that is stuck on.

## Main definitions

* `WFoamB.StickShape.ofStick`: the shape of a stick-on of knotted graphs.

## Main results

* `WFoamB.SKTG.same_openLoops_toFoam_stick`: the stick-on at an edge.
* `WFoamB.SKTG.same_openLoops_toFoam_stickLoop`: the stick-on at a closed component.
-/

namespace WFoamB

open Diagram ChordRel ArrowFlow SKTG
open IsFoamOf (toFoam foamType)

/-- The leg of a knotted graph on the foam vertex of type `β`. -/
def StickShape.foamLeg (β : Bool) (l : Leg) : Leg :=
  if β then -l else l

/-- The shape of a stick-on at a vertex of sign `sg`: the edge that is stuck on stops at the
tangle end of its diagram when `β` holds. -/
def StickShape.ofStick (bd : List Bool) (below above inner : ℕ) (β sg : Bool) : StickShape where
  bd := bd
  below := below
  above := above
  inner := inner
  β := β
  tv := β
  la := StickShape.foamLeg β (if sg then 1 else 0)
  lb := StickShape.foamLeg β (if sg then 0 else 2)
  lS := StickShape.foamLeg β (if sg then 2 else 1)
  legs := by cases β <;> cases sg <;> decide

namespace SKTG

variable {σ : Type}

/-- The edges of closed components cut open, the pairs counted from the end `n`. -/
def pairEdges (n : ℕ) (L : List (List Mark)) : List Strand :=
  L.zipIdx.map fun a => (End.tangle (n + 2 * a.2 + 1), a.1, End.tangle (n + 2 * a.2))

/-- The pairs of a list of components follow one another. -/
theorem pairEdges_append (n : ℕ) (L L' : List (List Mark)) :
    pairEdges n (L ++ L') = pairEdges n L ++ pairEdges (n + 2 * L.length) L' := by
  unfold pairEdges
  rw [List.zipIdx_append, List.map_append, List.zipIdx_eq_map_add (i := 0 + L.length),
    List.map_map]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, Nat.zero_add]
  congr 2
  all_goals congr 1
  all_goals omega

/-- Renaming the ends of the pairs. -/
theorem map_pairEdges {n n' : ℕ} {L : List (List Mark)} {r : End → End} (g : List Mark → List Mark)
    (h : ∀ i < 2 * L.length, r (End.tangle (n + i)) = End.tangle (n' + i)) :
    (pairEdges n L).map (fun s => (r s.1, g s.2.1, r s.2.2)) = pairEdges n' (L.map g) := by
  unfold pairEdges
  rw [List.zipIdx_map, List.map_map, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  have := (List.mem_zipIdx' ha).1
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [show n + 2 * a.2 + 1 = n + (2 * a.2 + 1) by omega, h _ (by omega), h _ (by omega)]
  rfl

/-- The closed components cut open are pairs after the ends. -/
theorem strands_openLoops (d : Diagram σ) :
    (openLoops d).strands = d.strands ++ pairEdges d.ends d.loops.reverse :=
  rfl

/-- The foam of a diagram has the directions of the diagram. -/
theorem boundary_toFoam (d : Diagram σ) : (toFoam d).boundary = d.boundary := by
  refine List.map_congr_left fun i _ => ?_
  rw [toFoam_eq_relabel, Bool.eq_iff_iff, isOut_iff, isOut_iff]
  show End.tangle i ∈ (relabel (foamType d) d).strands.map _ ↔ _
  simp only [relabel, setVertices, Diagram.mapEnds, setStrands, strands_mk, List.map_map,
    Diagram.stops, List.mem_map, Function.comp_apply]
  refine exists_congr fun s => and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  exact flipEnd_injective (foamType d) (h.trans rfl)

/-- The directions of a diagram with the closed components cut open. -/
theorem boundary_openLoops {d : Diagram σ} (hd : d.HasSkeleton) :
    (openLoops d).boundary = d.boundary ++ Diagram.pairs d.loops.length := by
  have hl : (openLoops d).ends = d.ends + 2 * d.loops.length := rfl
  refine List.ext_getElem (by simp [length_boundary, hl]) fun i hi hi' => ?_
  simp only [length_boundary, hl] at hi
  rw [← List.getD_eq_getElem _ false, ← List.getD_eq_getElem _ false, getD_boundary (by omega),
    Diagram.getD_append_pairs, length_boundary, Bool.eq_iff_iff, isOut_iff]
  have hst : End.tangle i ∈ (openLoops d).stops ↔ End.tangle i ∈ d.stops ∨
      ∃ j < d.loops.length, d.ends + 2 * j = i := by
    simp only [Diagram.stops, strands_openLoops, List.map_append, List.mem_append, pairEdges,
      List.map_map, List.mem_map, Function.comp_apply, ChordRel.tangle_inj]
    refine or_congr_right ⟨fun ⟨a, ha, e⟩ => ?_, fun ⟨j, hj, e⟩ => ?_⟩
    · exact ⟨a.2, by simpa using (List.mem_zipIdx' ha).1, e⟩
    · exact ⟨⟨d.loops.reverse[j]'(by simpa using hj), j⟩,
        List.mem_zipIdx_iff_getElem?.2 (by simp [hj]), e⟩
  rw [hst]
  split_ifs with h
  · rw [getD_boundary h, isOut_iff]
    exact or_iff_left fun ⟨j, _, e⟩ => by omega
  · rw [decide_eq_true_iff]
    refine ⟨?_, fun h' => Or.inr ⟨(i - d.ends) / 2, by omega, by omega⟩⟩
    rintro (h' | ⟨j, hj, e⟩)
    · exact absurd h' (HasSkeleton.tangle_not_mem hd (by omega)).2
    · omega

/-- The edges of the second diagram in a stick-on. -/
def stuckEdge (a b : Diagram σ) (l : Leg) (s : Strand) : Strand :=
  let g := fun x : End => if x = End.tangle a.ends then
    End.leg (a.vertices.length + b.vertices.length) l else x
  (g (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1),
    s.2.1.map (Mark.map (· + a.chords.length)),
    g (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2))

variable {a b : Diagram σ}

/-- The renaming of a stick-on touches the second diagram only. -/
theorem strands_juxt_stuck (ha : a.HasSkeleton) (l : Leg) :
    ((Diagram.juxt a b).mapEnds fun x => if x = End.tangle a.ends then
        End.leg (a.vertices.length + b.vertices.length) l else x).strands =
      a.strands ++ b.strands.map (stuckEdge a b l) := by
  simp only [Diagram.mapEnds, setStrands, Diagram.juxt, strands_mk, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) ((List.map_congr_left fun t ht => ?_).trans (List.map_id' _)) rfl
  have hne : ∀ e ∈ [t.1, t.2.2], e ≠ End.tangle a.ends := fun e he h => by
    have := tangle_lt_of_mem (ha.subset (List.mem_flatMap.2 ⟨t, ht, h ▸ he⟩))
    omega
  simp [hne t.1 (by simp), hne t.2.2 (by simp)]

/-- The stuck edge has the names of the second diagram, shifted, but for its first end. -/
theorem stuck_name (hb : b.HasSkeleton) (hb1 : b.ends = 1) {e : End} (he : e ∈ b.strandEnds) :
    (e = End.tangle 0) ∨ (∃ v l, e = End.leg v l ∧ v < b.vertices.length) ∨
      ∃ c, e = End.cap c := by
  rcases e with i | ⟨v, l⟩ | c
  · left
    have : i < b.ends := tangle_lt_of_mem (hb.subset he)
    exact congrArg End.tangle (by omega)
  · exact Or.inr (Or.inl ⟨v, l, rfl, lt_of_leg_mem_skeletonEnds (hb.subset he)⟩)
  · exact Or.inr (Or.inr ⟨c, rfl⟩)

variable {sg : Bool} {R : Diagram σ}

/-- The types of the vertices of a stick-on: those of the two graphs, and the new one has the
direction of the edge that is stuck on. -/
theorem foamType_stuck (ha : a.HasSkeleton) (hb : b.HasSkeleton) (hb1 : b.ends = 1)
    (hV : R.vertices = a.vertices ++ b.vertices ++ [sg])
    (hR : ∀ e, e ∈ R.starts ↔ e ∈ a.starts ∨
      e = End.leg (a.vertices.length + b.vertices.length) (if sg then 0 else 2) ∨
      e ∈ (b.strands.map (stuckEdge a b (if sg then 2 else 1))).map fun s => s.1) :
    (∀ v < a.vertices.length, foamType R v = foamType a v) ∧
      (∀ v < b.vertices.length, foamType R (v + a.vertices.length) = foamType b v) ∧
      foamType R (a.vertices.length + b.vertices.length) = b.isOut (End.tangle 0) := by
  have hlb : ∀ e, e ∈ b.starts → e ∈ b.strandEnds := fun e h => mem_strandEnds_of_mem_starts h
  have hla : ∀ v l, End.leg v l ∈ a.starts → v < a.vertices.length := fun v l h =>
    lt_of_leg_mem_skeletonEnds (ha.subset (mem_strandEnds_of_mem_starts h))
  have hbs : ∀ v l, (End.leg v l ∈ (b.strands.map (stuckEdge a b (if sg then 2 else 1))).map
      fun s => s.1) ↔
      (v = a.vertices.length + b.vertices.length ∧ l = (if sg then 2 else 1) ∧
        End.tangle 0 ∈ b.starts) ∨
      ∃ u, v = u + a.vertices.length ∧ u < b.vertices.length ∧ End.leg u l ∈ b.starts := by
    intro v l
    have hm0 : End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) (End.tangle 0) =
        End.tangle a.ends := congrArg End.tangle (Nat.zero_add _)
    have hmL : ∀ u l, End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) (End.leg u l) =
        End.leg (u + a.vertices.length) l := fun _ _ => rfl
    have hmC : ∀ c, End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) (End.cap c) =
        End.cap (c + a.caps) := fun _ => rfl
    rw [List.map_map, List.mem_map]
    constructor
    · rintro ⟨s, hs, e⟩
      have hst : s.1 ∈ b.starts := List.mem_map_of_mem hs
      rcases stuck_name hb hb1 (hlb _ hst) with h | ⟨u, l', h, hu⟩ | ⟨c, h⟩ <;>
        simp only [stuckEdge, Function.comp_apply, h, hm0, hmL, hmC] at e
      · rw [if_pos trivial] at e
        obtain ⟨rfl, rfl⟩ := leg_inj.1 e
        exact Or.inl ⟨rfl, rfl, h ▸ hst⟩
      · rw [if_neg (Diagram.leg_ne_tangle _ _ _)] at e
        obtain ⟨rfl, rfl⟩ := leg_inj.1 e
        exact Or.inr ⟨u, rfl, hu, h ▸ hst⟩
      · rw [if_neg (Diagram.cap_ne_tangle _ _)] at e
        exact absurd e.symm (leg_ne_cap _ _ _)
    · rintro (⟨rfl, rfl, h⟩ | ⟨u, rfl, -, h⟩) <;> obtain ⟨s, hs, e⟩ := List.mem_map.1 h <;>
        refine ⟨s, hs, ?_⟩ <;> simp only [stuckEdge, Function.comp_apply, e, hm0, hmL]
      · exact if_pos trivial
      · exact if_neg (Diagram.leg_ne_tangle _ _ _)
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_⟩
  · have h : ∀ l, (R.strandFrom (End.leg v l)).isSome = (a.strandFrom (End.leg v l)).isSome :=
      fun l => by
      rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, hR]
      refine or_iff_left ?_
      rintro (e | e)
      · have := (leg_inj.1 e).1
        omega
      · rcases (hbs v l).1 e with ⟨e, -⟩ | ⟨u, e, -⟩ <;> omega
    unfold foamType
    rw [h, h, hV, List.append_assoc, List.getD_append _ _ _ _ hv]
  · have h : ∀ l, (R.strandFrom (End.leg (v + a.vertices.length) l)).isSome =
        (b.strandFrom (End.leg v l)).isSome := fun l => by
      rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, hR]
      constructor
      · rintro (e | e | e)
        · have := hla _ _ e
          omega
        · have := (leg_inj.1 e).1
          omega
        · rcases (hbs _ l).1 e with ⟨e, -⟩ | ⟨u, e, -, hu⟩
          · omega
          · obtain rfl : u = v := by omega
            exact hu
      · exact fun e => Or.inr (Or.inr ((hbs _ l).2 (Or.inr ⟨v, rfl, hv, e⟩)))
    unfold foamType
    rw [h, h, hV, List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
  · set nv := a.vertices.length + b.vertices.length with hnv
    have h : ∀ l, (R.strandFrom (End.leg nv l)).isSome =
        (decide (l = if sg then 0 else 2) ||
          (decide (l = if sg then 2 else 1) && !b.isOut (End.tangle 0))) := fun l => by
      have hbs0 : End.tangle 0 ∈ b.starts ↔ b.isOut (End.tangle 0) = false := by
        rw [Bool.eq_false_iff, Ne, isOut_iff]
        refine ⟨fun h => HasSkeleton.not_mem_stops hb h, fun h => ?_⟩
        have hm := (hb.symm.subset (mem_skeletonEnds_tangle (k := 0) (by omega)) :
          End.tangle 0 ∈ b.strandEnds)
        obtain ⟨s, hs, e⟩ := List.mem_flatMap.1 hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        rcases e with e | e
        · exact List.mem_map.2 ⟨s, hs, e.symm⟩
        · exact absurd (List.mem_map.2 ⟨s, hs, e.symm⟩) h
      rw [Bool.eq_iff_iff, strandFrom_isSome_iff, hR, hbs nv l, hbs0]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro (e | e | ⟨-, e, e'⟩ | ⟨u, e, hu, -⟩)
        · have := hla _ _ e
          omega
        · exact Or.inl (leg_inj.1 e).2
        · exact Or.inr ⟨e, e'⟩
        · omega
      · rintro (rfl | ⟨rfl, e⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, e⟩))
    unfold foamType
    rw [h, h, hV, List.getD_append_right _ _ _ _ (by simp [hnv]), List.length_append, hnv,
      Nat.sub_self]
    cases sg <;> cases b.isOut (End.tangle 0) <;> rfl

/-- The names of the ends of the first graph after the stick-on of the foams. -/
theorem ren_flipEnd {S : StickShape} {nv : ℕ} (hn : S.bd.length = a.ends) (ha : a.HasSkeleton)
    {F : ℕ → Bool} (hF : ∀ v < a.vertices.length, F v = foamType a v) {e : End}
    (he : e ∈ a.strandEnds) :
    S.ren nv (flipEnd (foamType a) e) = flipEnd F e := by
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  rcases e with i | ⟨v, l⟩ | c
  · have hi : i < a.ends := tangle_lt_of_mem (ha.subset he)
    show S.ren nv (End.tangle i) = End.tangle i
    rw [S.ren_tangle, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact congrArg End.tangle (if_pos (hn ▸ hi))
  · have hv : v < a.vertices.length := lt_of_leg_mem_skeletonEnds (ha.subset he)
    show S.ren nv (End.leg v _) = End.leg v _
    rw [hF v hv]
    exact (if_neg (Diagram.leg_ne_tangle _ _ _)).trans ((if_neg
      (Diagram.leg_ne_tangle _ _ _)).trans (if_neg (Diagram.leg_ne_tangle _ _ _)))
  · show S.ren nv (End.cap c) = End.cap c
    exact (if_neg (Diagram.cap_ne_tangle _ _)).trans ((if_neg
      (Diagram.cap_ne_tangle _ _)).trans (if_neg (Diagram.cap_ne_tangle _ _)))

/-- The names of the ends of the second graph after the stick-on of the foams. -/
theorem ren_shift_flipEnd {S : StickShape} (hb : b.HasSkeleton) (hb1 : b.ends = 1)
    {F : ℕ → Bool} {l : Leg}
    (hF : ∀ v < b.vertices.length, F (v + a.vertices.length) = foamType b v)
    (hl : S.lS = if F (a.vertices.length + b.vertices.length) then -l else l) {e : End}
    (he : e ∈ b.strandEnds) {ci : ℕ} (hci : ci = a.caps) :
    S.ren (a.vertices.length + b.vertices.length)
        (End.map (· + S.endsA) (· + a.vertices.length) (· + ci) (flipEnd (foamType b) e)) =
      flipEnd F ((fun x : End => if x = End.tangle a.ends then
        End.leg (a.vertices.length + b.vertices.length) l else x)
          (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e)) := by
  subst hci
  rcases stuck_name hb hb1 he with rfl | ⟨v, l', rfl, hv⟩ | ⟨c, rfl⟩
  · have hm : ∀ n, End.map (· + n) (· + a.vertices.length) (· + a.caps) (End.tangle 0) =
        End.tangle n := fun n => congrArg End.tangle (Nat.zero_add n)
    have hP : S.place = S.bd.length + 2 * S.below := rfl
    have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
    show S.ren _ (End.map (· + S.endsA) _ _ (End.tangle 0)) = _
    simp only [hm, if_pos]
    rw [S.ren_tangle, if_neg (by omega), if_neg (by omega), if_pos rfl, flipEnd_leg, hl]
  · show S.ren _ (End.leg (v + a.vertices.length) _) =
      flipEnd F (if End.leg (v + a.vertices.length) l' = _ then _
        else End.leg (v + a.vertices.length) l')
    rw [if_neg (Diagram.leg_ne_tangle _ _ _), flipEnd_leg, hF v hv]
    exact (if_neg (Diagram.leg_ne_tangle _ _ _)).trans ((if_neg
      (Diagram.leg_ne_tangle _ _ _)).trans (if_neg (Diagram.leg_ne_tangle _ _ _)))
  · show S.ren _ (End.cap (c + a.caps)) =
      flipEnd F (if End.cap (c + a.caps) = _ then _ else End.cap (c + a.caps))
    rw [if_neg (Diagram.cap_ne_tangle _ _)]
    exact (if_neg (Diagram.cap_ne_tangle _ _)).trans ((if_neg
      (Diagram.cap_ne_tangle _ _)).trans (if_neg (Diagram.cap_ne_tangle _ _)))

/-- The pairs of the two diagrams after a stick-on. -/
theorem ren_pairs {S : StickShape} (nv : ℕ) :
    (∀ i < 2 * S.below,
      S.ren nv (End.tangle (S.bd.length + i)) = End.tangle (S.bd.length + 2 * S.inner + i)) ∧
    (∀ i < 2 * S.above, S.ren nv (End.tangle (S.place + 2 + i)) =
      End.tangle (S.bd.length + 2 * (S.inner + S.below) + i)) ∧
    ∀ i < 2 * S.inner,
      S.ren nv (End.tangle (S.endsA + 1 + i)) = End.tangle (S.bd.length + i) := by
  have hP : S.place = S.bd.length + 2 * S.below := rfl
  have hA : S.endsA = S.bd.length + 2 * (S.below + 1 + S.above) := rfl
  have hC : S.endsC = S.bd.length + 2 * (S.inner + S.below + S.above) := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [S.ren_tangle, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine congrArg End.tangle ?_
    rcases S.perm_cases (k := S.bd.length + i) (by omega) with
      h | h | h | h | h | h | h | h | h | h
    all_goals omega
  · rw [S.ren_tangle, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine congrArg End.tangle ?_
    rcases S.perm_cases (k := S.place + 2 + i) (by omega) with
      h | h | h | h | h | h | h | h | h | h
    all_goals omega
  · rw [S.ren_tangle, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine congrArg End.tangle ?_
    rcases S.perm_cases (k := S.endsA + 1 + i) (by omega) with
      h | h | h | h | h | h | h | h | h | h
    all_goals omega

/-- The edges of the second foam, placed after the first and renamed. -/
theorem map_ren_second {S : StickShape} (hb : b.HasSkeleton) (hb1 : b.ends = 1)
    (hi : S.inner = b.loops.length) {F : ℕ → Bool} {l : Leg}
    (hF : ∀ v < b.vertices.length, F (v + a.vertices.length) = foamType b v)
    (hl : S.lS = if F (a.vertices.length + b.vertices.length) then -l else l) :
    ((openLoops (toFoam b)).strands.map fun s : Strand =>
      ((S.ren (a.vertices.length + b.vertices.length)
          (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) s.1),
        s.2.1.map (Mark.map (· + a.chords.length)),
        S.ren (a.vertices.length + b.vertices.length)
          (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) s.2.2)) : Strand)) =
      ((b.strands.map (stuckEdge a b l)).map fun s : Strand =>
          (flipEnd F s.1, s.2.1, flipEnd F s.2.2)) ++
        pairEdges S.bd.length
          (b.loops.map fun w => w.map (Mark.map (· + a.chords.length))).reverse := by
  rw [strands_openLoops, List.map_append, toFoam_eq_relabel]
  have hends : (relabel (foamType b) b).ends = 1 := hb1
  have hloops : (relabel (foamType b) b).loops = b.loops := rfl
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [relabel, setVertices, Diagram.mapEnds, setStrands, strands_mk, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply, stuckEdge]
    rw [ren_shift_flipEnd hb hb1 hF hl (List.mem_flatMap.2 ⟨s, hs, by simp⟩) rfl,
      ren_shift_flipEnd hb hb1 hF hl (List.mem_flatMap.2 ⟨s, hs, by simp⟩) rfl]
  · rw [hends, hloops, ← List.map_reverse]
    refine map_pairEdges (r := fun x => S.ren (a.vertices.length + b.vertices.length)
      (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) x)) _ fun i hi' => ?_
    rw [List.length_reverse] at hi'
    show S.ren _ (End.tangle (1 + i + S.endsA)) = _
    rw [show 1 + i + S.endsA = S.endsA + 1 + i by omega]
    exact (ren_pairs _).2.2 i (by omega)

/-- **The foam of a stick-on at an edge**, with the closed components cut open. -/
theorem same_openLoops_toFoam_stick (ha : a.HasSkeleton) (hb : b.HasSkeleton) (hb1 : b.ends = 1)
    {ε : End} (hε : (a.strandAt ε).isSome) (sg : Bool) {C : Diagram σ}
    (hC : C = Diagram.juxt (openEdge (flipEnd (foamType a) ε) (openLoops (toFoam a)))
      (openLoops (toFoam b))) :
    Same (openLoops (toFoam (SKTG.stick ε sg a b)))
      (((StickShape.ofStick a.boundary a.loops.length 0 b.loops.length
        (b.isOut (End.tangle 0)) sg).closing C.vertices).finish C) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  have hsm := (strandAt_some hs).1
  set S := StickShape.ofStick a.boundary a.loops.length 0 b.loops.length
    (b.isOut (End.tangle 0)) sg with hS
  set nv := a.vertices.length + b.vertices.length with hnv
  set lIn : Leg := if sg then 1 else 0 with hlIn
  set lOut : Leg := if sg then 0 else 2 with hlOut
  set lS : Leg := if sg then 2 else 1 with hlS
  have hD : SKTG.stick ε sg a b = Diagram.mk a.ends (a.vertices ++ b.vertices ++ [sg])
      (a.caps + b.caps)
      ((s.1, [], End.leg nv lIn) :: (End.leg nv lOut, s.2.1, s.2.2) ::
        (a.strands.erase s ++ b.strands.map (stuckEdge a b lS)))
      (a.loops ++ b.loops.map fun w => w.map (Mark.map (· + a.chords.length)))
      (a.chords ++ b.chords) := by
    unfold SKTG.stick
    rw [hs]
    simp only [if_pos hb1]
    rw [strands_juxt_stuck ha, List.erase_append_left _ hsm]
    rfl
  obtain ⟨fA, fB, fN⟩ := foamType_stuck (R := SKTG.stick ε sg a b) (sg := sg) ha hb hb1
    (by rw [hD]; rfl) (fun e => by
      rw [hD]
      simp only [Diagram.starts, strands_mk, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append]
      have hp : ((a.strands.map fun t => t.1)).Perm (s.1 :: (a.strands.erase s).map fun t => t.1) :=
        (List.perm_cons_erase hsm).map _
      rw [hp.mem_iff, List.mem_cons]
      tauto)
  set F := foamType (SKTG.stick ε sg a b) with hF
  rw [← hnv] at fN
  have hle : ∀ l : Leg, StickShape.foamLeg (b.isOut (End.tangle 0)) l =
      if F nv then -l else l := fun l => by rw [fN]; rfl
  have hla : S.la = if F nv then -lIn else lIn := hle _
  have hlb : S.lb = if F nv then -lOut else lOut := hle _
  have hlS' : S.lS = if F nv then -lS else lS := hle _
  -- the first foam cut open
  set A₀ := openLoops (toFoam a) with hA₀
  set s' : Strand := (flipEnd (foamType a) s.1, s.2.1, flipEnd (foamType a) s.2.2) with hs'
  have hrs : (toFoam a).strands = a.strands.map fun t : Strand =>
      ((flipEnd (foamType a) t.1, t.2.1, flipEnd (foamType a) t.2.2) : Strand) := rfl
  have hat : A₀.strandAt (flipEnd (foamType a) ε) = some s' := by
    have h0 : (toFoam a).strandAt (flipEnd (foamType a) ε) = some s' := by
      show List.find? _ (toFoam a).strands = _
      rw [hrs, List.find?_map]
      have e : ((fun t : Strand => decide (t.1 = flipEnd (foamType a) ε ∨
          t.2.2 = flipEnd (foamType a) ε)) ∘ fun t : Strand =>
          ((flipEnd (foamType a) t.1, t.2.1, flipEnd (foamType a) t.2.2) : Strand)) =
          fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε) := by
        funext t
        simp [(flipEnd_injective (foamType a)).eq_iff]
      rw [e, show a.strands.find? (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) = some s from hs]
      rfl
    show List.find? _ A₀.strands = _
    rw [hA₀, strands_openLoops, List.find?_append]
    rw [show List.find? _ (toFoam a).strands = some s' from h0]
    rfl
  have herase : A₀.strands.erase s' = ((a.strands.erase s).map fun t : Strand =>
      ((flipEnd (foamType a) t.1, t.2.1, flipEnd (foamType a) t.2.2) : Strand)) ++
        pairEdges a.ends a.loops.reverse := by
    rw [hA₀, strands_openLoops, hrs, List.erase_append_left _
      (List.mem_map.2 ⟨s, hsm, hs'.symm⟩), hs']
    refine congrArg₂ (· ++ ·) (List.map_erase ?_ _).symm rfl
    intro x y h
    simp only [Prod.mk.injEq, (flipEnd_injective (foamType a)).eq_iff] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hA : openEdge (flipEnd (foamType a) ε) A₀ = Diagram.mk (A₀.ends + 2)
      ((List.range a.vertices.length).map (foamType a)) a.caps
      ((s'.1, [], End.tangle A₀.ends) :: (End.tangle (A₀.ends + 1), s'.2.1, s'.2.2) ::
        A₀.strands.erase s') [] a.chords := by
    unfold openEdge
    rw [hat]
    rfl
  have hA₀e : A₀.ends = a.ends + 2 * a.loops.length := rfl
  have hn : S.bd.length = a.ends := length_boundary a
  have hEA : S.endsA = A₀.ends + 2 := by
    show a.boundary.length + 2 * (a.loops.length + 1 + 0) = _
    rw [length_boundary, hA₀e]
    omega
  have hP : S.place = A₀.ends := by
    show a.boundary.length + 2 * a.loops.length = _
    rw [length_boundary, hA₀e]
  obtain ⟨rx, ry, -⟩ := S.ren_place nv
  have hCv : C.vertices.length = nv := by
    rw [hC, hA]
    simp [Diagram.juxt, openLoops, toFoam_eq_relabel, relabel, setVertices, hnv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.endsC = _
    rw [hD]
    show a.boundary.length + 2 * (b.loops.length + a.loops.length + 0) = _
    simp [openLoops, toFoam_eq_relabel, relabel, setVertices, Diagram.mapEnds, setStrands,
      length_boundary]
    omega
  · show C.vertices ++ [b.isOut (End.tangle 0)] = _
    rw [hC, hA, hD]
    show (List.range a.vertices.length).map (foamType a) ++
      (List.range b.vertices.length).map (foamType b) ++ [b.isOut (End.tangle 0)] = _
    rw [← hD]
    show _ = (List.range (SKTG.stick ε sg a b).vertices.length).map F
    rw [show (SKTG.stick ε sg a b).vertices.length = nv + 1 by rw [hD]; simp [hnv]; omega,
      List.range_succ, List.map_append, hnv, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
      (List.map_congr_left fun v hv => (fA v (List.mem_range.1 hv)).symm)
      (List.map_congr_left fun v hv => ?_)) ?_
    · rw [Function.comp_apply, Nat.add_comm, fB v (List.mem_range.1 hv)]
    · simp [← hnv, fN]
  · show ((S.closing C.vertices).finish C).caps = _
    rw [Closing.caps_finish, hC, hA, hD]
    rfl
  · rw [Closing.chords_finish, hC, hA, hD]
    rfl
  · show (((S.closing C.vertices).finish C).strands).Perm _
    have hfin : ((S.closing C.vertices).finish C).strands = C.strands.map fun t : Strand =>
        ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand) := by
      rw [← hCv]
      rfl
    have hRl : (toFoam (SKTG.stick ε sg a b)).loops =
        a.loops ++ b.loops.map fun w => w.map (Mark.map (· + a.chords.length)) := by
      rw [hD]; rfl
    have hRe : (toFoam (SKTG.stick ε sg a b)).ends = a.ends := by rw [hD]; rfl
    have hRs : (toFoam (SKTG.stick ε sg a b)).strands = (SKTG.stick ε sg a b).strands.map
        fun t : Strand => ((flipEnd F t.1, t.2.1, flipEnd F t.2.2) : Strand) := rfl
    rw [hfin, strands_openLoops (toFoam (SKTG.stick ε sg a b)), hRl, hRe, hRs, hD]
    simp only [strands_mk, List.map_cons, List.map_append, List.reverse_append]
    rw [pairEdges_append, hC, hA]
    show List.Perm (List.map _ (_ ++ (openLoops (toFoam b)).strands.map fun t : Strand =>
      ((End.map (· + (A₀.ends + 2)) (· + ((List.range a.vertices.length).map (foamType a)).length)
          (· + a.caps) t.1, t.2.1.map (Mark.map (· + a.chords.length)),
        End.map (· + (A₀.ends + 2)) (· + ((List.range a.vertices.length).map (foamType a)).length)
          (· + a.caps) t.2.2) : Strand))) _
    rw [List.map_append, List.map_map, List.length_map, List.length_range, ← hEA]
    rw [show ((fun t : Strand => ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand)) ∘
        fun t : Strand => ((End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.1,
          t.2.1.map (Mark.map (· + a.chords.length)),
          End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.2.2) : Strand)) =
      fun t : Strand => ((S.ren nv (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.1),
          t.2.1.map (Mark.map (· + a.chords.length)),
          S.ren nv (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.2.2)) : Strand)
      from rfl, hnv, map_ren_second hb hb1 rfl fB hlS', ← hnv]
    simp only [strands_mk, List.map_cons, herase, List.map_append, List.map_map]
    have hsa : ∀ t ∈ a.strands.erase s,
        ((fun t : Strand => ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand)) ∘ fun t : Strand =>
          ((flipEnd (foamType a) t.1, t.2.1, flipEnd (foamType a) t.2.2) : Strand)) t =
          ((flipEnd F t.1, t.2.1, flipEnd F t.2.2) : Strand) := fun t ht => by
      simp only [Function.comp_apply]
      rw [ren_flipEnd hn ha fA (List.mem_flatMap.2 ⟨t, List.mem_of_mem_erase ht, by simp⟩),
        ren_flipEnd hn ha fA (List.mem_flatMap.2 ⟨t, List.mem_of_mem_erase ht, by simp⟩)]
    rw [List.map_congr_left hsa]
    have hpA : (pairEdges a.ends a.loops.reverse).map
        (fun t : Strand => ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand)) =
        pairEdges (a.ends + 2 * (b.loops.map fun w =>
          w.map (Mark.map (· + a.chords.length))).reverse.length) a.loops.reverse := by
      refine (map_pairEdges id (n' := a.ends + 2 * S.inner) fun i hi => ?_).trans ?_
      · rw [List.length_reverse] at hi
        rw [← hn]
        exact (ren_pairs nv).1 i hi
      · rw [List.map_id, List.length_reverse, List.length_map]
        rfl
    rw [show (pairEdges a.ends a.loops.reverse).map _ = _ from hpA]
    rw [hs']
    simp only [hP.symm ▸ rx, hP.symm ▸ ry, flipEnd_leg, ← hla, ← hlb]
    rw [ren_flipEnd hn ha fA (List.mem_flatMap.2 ⟨s, hsm, by simp⟩),
      ren_flipEnd hn ha fA (List.mem_flatMap.2 ⟨s, hsm, by simp⟩), hn]
    simp only [List.cons_append, List.append_assoc]
    refine ((List.Perm.append_left _ ?_).cons _).cons _
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append]
    omega
  · rw [hD, hC, hA]
    simp [Closing.finish, StickShape.closing, Diagram.juxt, openLoops,
      Diagram.mapEnds, setVertices, setStrands, setEnds]

/-- The vertices of the foam of a stick-on. -/
theorem map_range_stuck {F : ℕ → Bool} {nA nB : ℕ} {f g : ℕ → Bool} {β : Bool}
    (hA : ∀ v < nA, F v = f v) (hB : ∀ v < nB, F (v + nA) = g v) (hN : F (nA + nB) = β) :
    (List.range nA).map f ++ (List.range nB).map g ++ [β] = (List.range (nA + nB + 1)).map F := by
  rw [List.range_succ, List.map_append, List.range_add, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (List.map_congr_left fun v hv => (hA v (List.mem_range.1 hv)).symm)
    (List.map_congr_left fun v hv => ?_)) ?_
  · rw [Function.comp_apply, Nat.add_comm, hB v (List.mem_range.1 hv)]
  · simp [hN]

/-- **The foam of a stick-on at a closed component**, with the closed components cut open: the
place is the pair of that component. -/
theorem same_openLoops_toFoam_stickLoop (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hb1 : b.ends = 1) {k : ℕ} (hk : k < a.loops.length) (sg : Bool) {C : Diagram σ}
    (hC : C = Diagram.juxt (openLoops (toFoam a)) (openLoops (toFoam b))) :
    Same (openLoops (toFoam (SKTG.stickLoop k sg a b)))
      (((StickShape.ofStick a.boundary (a.loops.length - 1 - k) k b.loops.length
        (b.isOut (End.tangle 0)) sg).closing C.vertices).finish C) := by
  obtain ⟨l₁, w, l₂, hl, hlen⟩ : ∃ l₁ w l₂, a.loops = l₁ ++ w :: l₂ ∧ l₁.length = k :=
    ⟨a.loops.take k, a.loops[k], a.loops.drop (k + 1), by
      rw [← List.drop_eq_getElem_cons hk, List.take_append_drop], by
      rw [List.length_take]; omega⟩
  set S := StickShape.ofStick a.boundary (a.loops.length - 1 - k) k b.loops.length
    (b.isOut (End.tangle 0)) sg with hS
  set nv := a.vertices.length + b.vertices.length with hnv
  set lIn : Leg := if sg then 1 else 0 with hlIn
  set lOut : Leg := if sg then 0 else 2 with hlOut
  set lS : Leg := if sg then 2 else 1 with hlS
  have hD : SKTG.stickLoop k sg a b = Diagram.mk a.ends (a.vertices ++ b.vertices ++ [sg])
      (a.caps + b.caps)
      ((End.leg nv lOut, w, End.leg nv lIn) :: (a.strands ++ b.strands.map (stuckEdge a b lS)))
      (l₁ ++ l₂ ++ b.loops.map fun w => w.map (Mark.map (· + a.chords.length)))
      (a.chords ++ b.chords) := by
    unfold SKTG.stickLoop
    rw [List.getElem?_eq_getElem hk,
      show a.loops[k] = w by simp [hl, ← hlen]]
    simp only [if_pos hb1]
    rw [strands_juxt_stuck ha,
      show (Diagram.juxt a b).loops.eraseIdx k =
        l₁ ++ l₂ ++ b.loops.map (fun w => w.map (Mark.map (· + a.chords.length))) by
      show (a.loops ++ b.loops.map _).eraseIdx k = _
      rw [List.eraseIdx_append_of_lt_length hk, hl, ← hlen,
        List.eraseIdx_append_of_length_le le_rfl]
      simp]
    rfl
  obtain ⟨fA, fB, fN⟩ := foamType_stuck (R := SKTG.stickLoop k sg a b) (sg := sg) ha hb hb1
    (by rw [hD]; rfl) (fun e => by
      rw [hD]
      simp only [Diagram.starts, strands_mk, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append]
      tauto)
  set F := foamType (SKTG.stickLoop k sg a b) with hF
  rw [← hnv] at fN
  have hle : ∀ l : Leg, StickShape.foamLeg (b.isOut (End.tangle 0)) l =
      if F nv then -l else l := fun l => by rw [fN]; rfl
  have hla : S.la = if F nv then -lIn else lIn := hle _
  have hlb : S.lb = if F nv then -lOut else lOut := hle _
  have hlS' : S.lS = if F nv then -lS else lS := hle _
  set A₀ := openLoops (toFoam a) with hA₀
  have hrs : (toFoam a).strands = a.strands.map fun t : Strand =>
      ((flipEnd (foamType a) t.1, t.2.1, flipEnd (foamType a) t.2.2) : Strand) := rfl
  have hn : S.bd.length = a.ends := length_boundary a
  have hbe : S.below = l₂.length := by
    show a.loops.length - 1 - k = _
    rw [hl, List.length_append, List.length_cons, hlen]
    omega
  have hP : S.place = a.ends + 2 * l₂.length := by
    rw [← hbe, ← hn]
    rfl
  have hA₀e : A₀.ends = S.endsA := by
    show a.ends + 2 * a.loops.length =
      a.boundary.length + 2 * (a.loops.length - 1 - k + 1 + k)
    rw [length_boundary]
    omega
  have hA₀v : A₀.vertices.length = a.vertices.length := by
    simp [hA₀, openLoops, toFoam_eq_relabel, relabel, setVertices]
  obtain ⟨rx, ry, -⟩ := S.ren_place nv
  have hCv : C.vertices.length = nv := by
    rw [hC]
    simp [hA₀, Diagram.juxt, openLoops, toFoam_eq_relabel, relabel, setVertices, hnv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.endsC = _
    rw [hD]
    show a.boundary.length + 2 * (b.loops.length + (a.loops.length - 1 - k) + k) = _
    simp [openLoops, toFoam_eq_relabel, relabel, setVertices, Diagram.mapEnds, setStrands,
      length_boundary, hlen, hl]
    omega
  · show C.vertices ++ [b.isOut (End.tangle 0)] = _
    rw [hC]
    show (List.range a.vertices.length).map (foamType a) ++
      (List.range b.vertices.length).map (foamType b) ++ [b.isOut (End.tangle 0)] =
      (List.range (SKTG.stickLoop k sg a b).vertices.length).map F
    rw [show (SKTG.stickLoop k sg a b).vertices.length = nv + 1 by
      rw [hD]; simp [hnv]; omega]
    exact map_range_stuck fA fB fN
  · show ((S.closing C.vertices).finish C).caps = _
    rw [Closing.caps_finish, hC, hD]
    rfl
  · rw [Closing.chords_finish, hC, hD]
    rfl
  · show (((S.closing C.vertices).finish C).strands).Perm _
    have hfin : ((S.closing C.vertices).finish C).strands = C.strands.map fun t : Strand =>
        ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand) := by
      rw [← hCv]
      rfl
    have hRl : (toFoam (SKTG.stickLoop k sg a b)).loops =
        l₁ ++ l₂ ++ b.loops.map fun w => w.map (Mark.map (· + a.chords.length)) := by
      rw [hD]; rfl
    have hRe : (toFoam (SKTG.stickLoop k sg a b)).ends = a.ends := by rw [hD]; rfl
    have hRs : (toFoam (SKTG.stickLoop k sg a b)).strands =
        (SKTG.stickLoop k sg a b).strands.map
          fun t : Strand => ((flipEnd F t.1, t.2.1, flipEnd F t.2.2) : Strand) := rfl
    rw [hfin, strands_openLoops (toFoam (SKTG.stickLoop k sg a b)), hRl, hRe, hRs, hD, hC]
    show List.Perm (List.map _ (A₀.strands ++ (openLoops (toFoam b)).strands.map fun t : Strand =>
      ((End.map (· + A₀.ends) (· + A₀.vertices.length) (· + a.caps) t.1,
        t.2.1.map (Mark.map (· + a.chords.length)),
        End.map (· + A₀.ends) (· + A₀.vertices.length) (· + a.caps) t.2.2) : Strand))) _
    simp only [strands_mk, List.map_cons, List.map_append, List.reverse_append]
    rw [List.map_map, hA₀e, hA₀v,
      show ((fun t : Strand => ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand)) ∘
        fun t : Strand => ((End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.1,
          t.2.1.map (Mark.map (· + a.chords.length)),
          End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.2.2) : Strand)) =
      fun t : Strand => ((S.ren nv (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.1),
          t.2.1.map (Mark.map (· + a.chords.length)),
          S.ren nv (End.map (· + S.endsA) (· + a.vertices.length) (· + a.caps) t.2.2)) : Strand)
      from rfl, hnv, map_ren_second hb hb1 rfl fB hlS', ← hnv, hA₀, strands_openLoops, hrs,
      show (toFoam a).loops = a.loops from rfl, show (toFoam a).ends = a.ends from rfl, hl,
      List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hsa : ∀ t ∈ a.strands,
        ((fun t : Strand => ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand)) ∘ fun t : Strand =>
          ((flipEnd (foamType a) t.1, t.2.1, flipEnd (foamType a) t.2.2) : Strand)) t =
          ((flipEnd F t.1, t.2.1, flipEnd F t.2.2) : Strand) := fun t ht => by
      simp only [Function.comp_apply]
      rw [ren_flipEnd hn ha fA (List.mem_flatMap.2 ⟨t, ht, by simp⟩),
        ren_flipEnd hn ha fA (List.mem_flatMap.2 ⟨t, ht, by simp⟩)]
    set f := fun t : Strand => ((S.ren nv t.1, t.2.1, S.ren nv t.2.2) : Strand) with hf
    set lB := (b.loops.map fun w => w.map (Mark.map (· + a.chords.length))).reverse with hlB
    have hlBl : lB.length = S.inner := by
      rw [hlB, List.length_reverse, List.length_map]; rfl
    have hlow : (pairEdges a.ends l₂.reverse).map f =
        pairEdges (a.ends + 2 * lB.length) l₂.reverse := by
      refine (map_pairEdges id fun i hi => ?_).trans (by rw [List.map_id])
      rw [List.length_reverse] at hi
      rw [hlBl, ← hn]
      exact (ren_pairs nv).1 i (hbe ▸ hi)
    have hmid : (pairEdges (a.ends + 2 * l₂.reverse.length) (w :: l₁.reverse)).map f =
        (End.leg nv S.lb, w, End.leg nv S.la) ::
          pairEdges (a.ends + 2 * lB.length + 2 * l₂.length) l₁.reverse := by
      rw [show w :: l₁.reverse = [w] ++ l₁.reverse from rfl, pairEdges_append, List.map_append,
        List.length_reverse, ← hP]
      refine (congrArg₂ (· ++ ·) ?_ ?_).trans List.singleton_append
      · show [((S.ren nv (End.tangle (S.place + 1)), w,
          S.ren nv (End.tangle S.place)) : Strand)] = _
        rw [rx, ry]
      · refine (map_pairEdges id fun i hi => ?_).trans (by rw [List.map_id])
        rw [List.length_reverse, hlen] at hi
        rw [hlBl, ← hn, ← hbe, show S.bd.length + 2 * S.inner + 2 * S.below =
          S.bd.length + 2 * (S.inner + S.below) by omega]
        exact (ren_pairs nv).2.1 i hi
    rw [pairEdges_append a.ends l₂.reverse, pairEdges_append a.ends lB, pairEdges_append,
      List.map_append, List.map_append, hlow, hmid, List.map_map, List.map_congr_left hsa, hn,
      flipEnd_leg, flipEnd_leg, ← hla, ← hlb]
    simp only [hlB, List.length_reverse, List.length_map]
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons]
    omega
  · rw [hD, hC]
    simp [Closing.finish, StickShape.closing, Diagram.juxt, hA₀, openLoops,
      Diagram.mapEnds, setVertices, setStrands, setEnds]

end SKTG

end WFoamB
