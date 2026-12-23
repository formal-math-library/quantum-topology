import Canon.Lemmas.WFoam.ChordRel.Stable
import Canon.Lemmas.WFoam.UnzipRenumber

/-!
# Renumbering the vertices and the operations of knotted trivalent graphs

The operations of signed knotted trivalent graphs, on diagrams with chords of any sort, name an edge
by one of its ends, hence by the number of a vertex. They commute with a renumbering of the vertices
when the edges are named by the new numbers.

## Main results

* `WFoamB.ChordRel.switchWith_renumber`, `WFoamB.ChordRel.switchLoop_renumber`: orientation switches
* `WFoamB.ChordRel.unzipWith_renumber`: unzips
* `WFoamB.ChordRel.glue_renumber`: insertions, disjoint unions and stick-ons; exchanging the numbers
  of two consecutive vertices of one input exchanges the numbers of two consecutive vertices of the
  result (`WFoamB.ChordRel.glue_renumber_left`, `WFoamB.ChordRel.glue_renumber_right`)

-/

namespace WFoamB.ChordRel

open Diagram SKTG Function

variable {σ : Type} {g g₂ g' : ℕ → ℕ} {d a b : Diagram σ} {v v' : ℕ}

theorem bindMarks_renumber {h : ℕ → ℕ} (φ : Mark → List Mark) :
    (d.renumber g h).bindMarks φ = (d.bindMarks φ).renumber g h :=
  congrArg (fun y => y.setVertices (renumberTypes g d.vertices)) (bindMarks_mapEnds _ φ d)

/-- The renaming of the ends by an involution is injective. -/
theorem map_injective_of_involutive (hg : ∀ k, g (g k) = k) : Injective (End.map id g id) :=
  End.map_injective injective_id (Involutive.injective hg) injective_id

/-! ### Orientation switches -/

/-- The signs of the vertices after a reversal at an end, renumbered. -/
theorem flipAt_renumber (hg : ∀ k, g (g k) = k) {vs : List Bool}
    (hlt : ∀ k < vs.length, g k < vs.length) (e : End) :
    SKTG.flipAt (End.map id g id e) (renumberTypes g vs) = renumberTypes g (SKTG.flipAt e vs) := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · change (if l = 0 then _ else _) = renumberTypes g (if l = 0 then _ else _)
    split_ifs
    · rfl
    · by_cases hv : v < vs.length
      · exact renumberTypes_modify hg hv
      · have hgv : ¬ g v < vs.length := fun h => hv (hg v ▸ hlt _ h)
        rw [List.modify_eq_self (by simpa [length_renumberTypes] using hgv),
          List.modify_eq_self (by simpa using hv)]
  · rfl

/-- The edge at a renamed end of a renumbered diagram. -/
theorem strandAt_renumber (hf : Injective (End.map id g id)) (ε : End) (d : Diagram σ) :
    (d.renumber g id).strandAt (End.map id g id ε) =
      (d.strandAt ε).map fun s => (End.map id g id s.1, s.2.1, End.map id g id s.2.2) :=
  strandAt_mapEnds hf ε d

/-- The orientation switch of an edge commutes with a renumbering of the vertices. -/
theorem switchWith_renumber (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (flip : σ → σ) (ε : End) :
    switchWith flip (End.map id g id ε) (d.renumber g id) =
      (switchWith flip ε d).renumber g id := by
  have hf := map_injective_of_involutive hg
  unfold switchWith
  rw [strandAt_renumber hf, switch_renumber hf]
  cases d.strandAt ε with
  | none => rfl
  | some s =>
    have h : SKTG.flipAt (End.map id g id s.2.2) (SKTG.flipAt (End.map id g id s.1)
        (renumberTypes g d.vertices)) =
          renumberTypes g (SKTG.flipAt s.2.2 (SKTG.flipAt s.1 d.vertices)) := by
      rw [flipAt_renumber hg hlt, flipAt_renumber hg (by rwa [length_flipAt])]
    exact congrArg ((d.switch flip ε).renumber g id).setVertices h

/-- The orientation switch of a closed component commutes with a renumbering of the vertices. -/
theorem switchLoop_renumber (flip : σ → σ) (k : ℕ) :
    switchLoop flip k (d.renumber g id) = (switchLoop flip k d).renumber g id := by
  unfold switchLoop
  rw [show (d.renumber g id).loops = d.loops from rfl]
  cases d.loops[k]? <;> rfl

/-! ### Unzips -/

/-- Whether an edge can be unzipped does not depend on the numbers of the vertices. -/
theorem unzippable_renumber (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (v v' : ℕ) :
    Unzippable (g v) (g v') (d.renumber g id) ↔ Unzippable v v' d := by
  have hf := map_injective_of_involutive hg
  have o : ∀ u l, (d.renumber g id).isOut (End.leg (g u) l) = d.isOut (End.leg u l) := fun u l =>
    isOut_renumber hf (End.leg u l) d
  have s : ∀ u l, ((d.renumber g id).strandFrom (End.leg (g u) l)).isSome =
      (d.strandFrom (End.leg u l)).isSome := fun u l =>
    (congrArg Option.isSome (strandFrom_renumber hf (End.leg u l) d)).trans (Option.isSome_map ..)
  have t : ∀ u, (d.renumber g id).vertices.getD (g u) true = d.vertices.getD u true :=
    getD_renumberTypes hg hlt
  unfold Unzippable
  rw [o, o, s, s, t, t, (Involutive.injective hg).ne_iff]

/-- The edge between two vertices can be unzipped, whatever their numbers. -/
theorem unzipAt_renumber (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (v v' : ℕ) :
    UnzipAt (g v) (g v') (d.renumber g id) ↔ UnzipAt v v' d := by
  have hf := map_injective_of_involutive hg
  refine and_congr (unzippable_renumber hg hlt v v') ?_
  have e : ((d.renumber g id).strands.map fun s => (s.1, s.2.2)) =
      (d.strands.map fun s => (s.1, s.2.2)).map
        fun p => (End.map id g id p.1, End.map id g id p.2) := by
    change (d.strands.map _).map _ = _
    rw [List.map_map, List.map_map]
    rfl
  rw [e]
  exact List.mem_map_of_injective (a := (End.leg v 0, End.leg v' 0)) fun p q h =>
    Prod.ext (hf (Prod.mk.inj h).1) (hf (Prod.mk.inj h).2)

/-- After an unzip no end of an edge is left at a leg of the two vertices that disappear. -/
theorem ne_leg_of_mem_unzipPre {Z : Diagram σ} (hZ : EdgeCut v v' Z) {a b : List Mark} {e : End}
    {ne : ℕ} {vs : List Bool}
    (he : e ∈ ((unzipClosing v v' ne vs).fused.foldr fuse (unzipPre v v' a b Z)).starts ∨
      e ∈ ((unzipClosing v v' ne vs).fused.foldr fuse (unzipPre v v' a b Z)).stops) (l : Leg) :
    e ≠ End.leg v l ∧ e ≠ End.leg v' l := by
  obtain ⟨h1, h2, h3, h4⟩ := ready_unzipPre hZ ne vs a b
  have hm := mem_foldr_fuse h3 h1 h2 h4 e
  rw [hm.1, hm.2, ← or_and_right] at he
  obtain ⟨he, hn⟩ := he
  refine hZ.ne_leg ?_ (fun h => hn ?_) l
  · simp only [unzipClosing, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rcases he with he | he <;>
      rcases List.mem_cons.1 he with rfl | he <;> [skip; rcases List.mem_cons.1 he with rfl | he;
        skip; rcases List.mem_cons.1 he with rfl | he]
    exacts [absurd rfl hn.2.2.2, absurd rfl hn.2.1, Or.inl he, absurd rfl hn.2.2.1,
      absurd rfl hn.1, Or.inr he]
  · rw [edgeLegs_eq] at h
    revert h
    simp only [unzipClosing, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h) <;> simp [h]

/-- The unzip of an edge of a renumbered diagram: the unzip of the diagram, renumbered by a
renumbering of the vertices that remain which agrees with the given one on them. -/
theorem unzipWith_renumber (hd : d.HasSkeleton) (hu : UnzipAt v v' d)
    (hw : Mark.wen ∉ edgeWord v d) (hf : Injective (End.map id g id)) (a b : List Mark)
    (hE : ∀ x, x ≠ v → x ≠ v' → shiftDown [g v, g v'] (g x) = g' (shiftDown [v, v'] x))
    (hT : ((renumberTypes g d.vertices).eraseIdx (max (g v) (g v'))).eraseIdx (min (g v) (g v')) =
      renumberTypes g' ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))) :
    unzipWith (g v) (g v') a b (d.renumber g id) = (unzipWith v v' a b d).renumber g' id := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hu.isSome
  have hs' : (d.renumber g id).strandFrom (End.leg (g v) 0) =
      some (End.map id g id s.1, s.2.1, End.map id g id s.2.2) := by
    have := strandFrom_renumber hf (End.leg v 0) d
    rw [hs] at this
    exact this
  rw [unzipWith_eq (Option.isSome_iff_exists.2 ⟨_, hs'⟩), unzipWith_eq hu.isSome]
  have h2 : edgeRest (g v) (d.renumber g id) = (edgeRest v d).renumber g id := by
    unfold edgeRest
    rw [hs, hs']
    exact congrArg (fun L => (d.renumber g id).setStrands L)
      (List.map_erase (strandMap_injective hf) (a := s) d.strands).symm
  have h3 : unzipPre (g v) (g v') a b ((edgeRest v d).renumber g id) =
      (unzipPre v v' a b (edgeRest v d)).renumber g id := rfl
  have h4 := foldr_fuse_renumber hf (unzipClosing v v' d.ends d.vertices).fused
    (unzipPre v v' a b (edgeRest v d))
  rw [h2, h3]
  unfold Closing.finish
  change (((List.foldr fuse _ ((unzipClosing v v' d.ends d.vertices).fused.map
    (End.map id g id))).mapEnds (End.map id (shiftDown [g v, g v']) id)).setVertices
      (((renumberTypes g d.vertices).eraseIdx (max (g v) (g v'))).eraseIdx
        (min (g v) (g v')))).setEnds d.ends = _
  have h5 : ∀ (Y : Diagram σ) (n : ℕ),
      (Y.renumber g' id).setEnds n = (Y.setEnds n).renumber g' id := fun _ _ => rfl
  rw [h4, hT, mapEnds_renumber_eq (g' := g') (r := shiftDown [v, v'])]
  · exact h5 _ _
  · have hu' := hu.edgeCut hd hw
    have key : ∀ e : End, (∀ l, e ≠ End.leg v l ∧ e ≠ End.leg v' l) →
        End.map id (shiftDown [g v, g v']) id (End.map id g id e) =
          End.map id g' id (End.map id (shiftDown [v, v']) id e) := by
      rintro (i | ⟨u, l⟩ | c) he
      exacts [rfl, congrArg (End.leg · l) (hE u (fun h => (he l).1 (h ▸ rfl))
        fun h => (he l).2 (h ▸ rfl)), rfl]
    exact fun s hs => ⟨key _ (ne_leg_of_mem_unzipPre hu' (Or.inl (List.mem_map_of_mem hs))),
      key _ (ne_leg_of_mem_unzipPre hu' (Or.inr (List.mem_map_of_mem hs)))⟩

/-! ### Operations with two inputs -/

/-- The renumbering of the vertices of two diagrams side by side, the first with `n` and the
second with `m` vertices. -/
def juxtMap (g g₂ : ℕ → ℕ) (n m : ℕ) (x : ℕ) : ℕ :=
  if x < n then g x else if x < n + m then g₂ (x - n) + n else x

/-- The renumbering of two diagrams side by side is an involution. -/
theorem juxtMap_involutive {n m : ℕ} (hg : ∀ k, g (g k) = k) (hlt : ∀ k < n, g k < n)
    (hg₂ : ∀ k, g₂ (g₂ k) = k) (hlt₂ : ∀ k < m, g₂ k < m) (x : ℕ) :
    juxtMap g g₂ n m (juxtMap g g₂ n m x) = x := by
  unfold juxtMap
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  all_goals first
    | exact hg x
    | (have := hlt x h1; omega)
    | (rw [Nat.add_sub_cancel, hg₂]; omega)
    | (have := hlt₂ (x - n) (by omega); omega)

/-- The renumbering of two diagrams side by side keeps the numbers of their vertices. -/
theorem juxtMap_lt {n m : ℕ} (hlt : ∀ k < n, g k < n) (hlt₂ : ∀ k < m, g₂ k < m) {x : ℕ}
    (hx : x < n + m) : juxtMap g g₂ n m x < n + m := by
  unfold juxtMap
  split_ifs with h
  · exact (hlt x h).trans_le (Nat.le_add_right n m)
  · have := hlt₂ (x - n) (by omega)
    omega

/-- The renumbering of two diagrams side by side fixes the numbers after both. -/
theorem juxtMap_of_le {n m x : ℕ} (h : n + m ≤ x) : juxtMap g g₂ n m x = x := by
  unfold juxtMap
  rw [if_neg (by omega), if_neg (by omega)]

/-- The renaming of the ends by a renumbering agrees, on the edges of the first of two diagrams
side by side, with that of the two diagrams together. -/
theorem map_juxtMap_left (ha : a.HasSkeleton) (m : ℕ) {s : Strand} (hs : s ∈ a.strands) :
    (End.map id (juxtMap g g₂ a.vertices.length m) id s.1, s.2.1,
      End.map id (juxtMap g g₂ a.vertices.length m) id s.2.2) =
        (End.map id g id s.1, s.2.1, End.map id g id s.2.2) := by
  have h : ∀ e ∈ a.strandEnds,
      End.map id (juxtMap g g₂ a.vertices.length m) id e = End.map id g id e := by
    rintro (i | ⟨v, l⟩ | c) he
    exacts [rfl, congrArg (End.leg · l) (if_pos (lt_of_leg_mem_skeletonEnds (ha.mem_iff.1 he))),
      rfl]
  rw [h _ (mem_strandEnds_of_mem_starts (List.mem_map_of_mem hs)),
    h _ (mem_strandEnds_of_mem_stops (List.mem_map_of_mem hs))]

/-- The renumbering of two diagrams side by side, on the first of them. -/
theorem renumber_juxtMap_left (ha : a.HasSkeleton) (m : ℕ) :
    a.renumber (juxtMap g g₂ a.vertices.length m) id = a.renumber g id := by
  change mk a.ends (renumberTypes _ a.vertices) a.caps (a.strands.map fun s => _) a.loops a.chords =
    mk a.ends (renumberTypes g a.vertices) a.caps (a.strands.map _) a.loops a.chords
  rw [List.map_congr_left fun s hs => map_juxtMap_left ha m hs]
  have : renumberTypes (juxtMap g g₂ a.vertices.length m) a.vertices = renumberTypes g a.vertices :=
    List.map_congr_left fun i hi => congrArg (a.vertices.getD · true) (if_pos (List.mem_range.1 hi))
  rw [this]

/-- Two renumbered diagrams side by side are the two diagrams side by side, renumbered. -/
theorem juxt_renumber (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hlt : ∀ k < a.vertices.length, g k < a.vertices.length) :
    juxt (a.renumber g id) (b.renumber g₂ id) =
      (juxt a b).renumber (juxtMap g g₂ a.vertices.length b.vertices.length) id := by
  have hv : renumberTypes g a.vertices ++ renumberTypes g₂ b.vertices =
      renumberTypes (juxtMap g g₂ a.vertices.length b.vertices.length)
        (a.vertices ++ b.vertices) := by
    refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
    simp only [renumberTypes, List.getElem_append, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, List.getD_eq_getElem?_getD, juxtMap]
    split_ifs with h3 h4
    · rw [List.getElem?_append_left (hlt i h3)]
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    · simp [renumberTypes] at h1
      omega
  have he : ∀ e ∈ b.strandEnds,
      End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) (End.map id g₂ id e) =
        End.map id (juxtMap g g₂ a.vertices.length b.vertices.length) id
          (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e) := by
    rintro (i | ⟨v, l⟩ | c) he
    · rfl
    · have := lt_of_leg_mem_skeletonEnds (hb.mem_iff.1 he)
      refine congrArg (End.leg · l) (show g₂ v + _ = juxtMap g g₂ _ _ (v + _) from ?_)
      unfold juxtMap
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
    · rfl
  unfold juxt Diagram.renumber
  simp only [Diagram.vertices, Diagram.ends, Diagram.caps, Diagram.chords, Diagram.loops,
    Diagram.strands, setVertices, setStrands, mapEnds, Diagram.mk, List.map_append, List.map_map,
    length_renumberTypes, Function.comp_def]
  refine Prod.ext rfl (Prod.ext hv (Prod.ext rfl (Prod.ext ?_ rfl)))
  change _ ++ _ = _ ++ _
  exact congr (congrArg _ (List.map_congr_left fun s hs => (map_juxtMap_left ha _ hs).symm))
    (List.map_congr_left fun s hs =>
      Prod.ext (he _ (mem_strandEnds_of_mem_starts (List.mem_map_of_mem hs)))
        (Prod.ext rfl (he _ (mem_strandEnds_of_mem_stops (List.mem_map_of_mem hs)))))

/-- Whether a tangle can be inserted does not depend on the numbers of its vertices. -/
theorem insertable_renumber (hf : Injective (End.map id g id)) (d : Diagram σ) :
    Insertable (d.renumber g id) ↔ Insertable d := by
  have h : ∀ i, (d.renumber g id).isOut (End.tangle i) = d.isOut (End.tangle i) := fun i =>
    isOut_renumber hf (End.tangle i) d
  unfold Insertable
  rw [h, h]
  exact Iff.rfl

/-- The insertion, the disjoint union and the stick-on commute with renumberings of the vertices of
both diagrams. -/
theorem glue_renumber (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hg : ∀ k, g (g k) = k) (hlt : ∀ k < a.vertices.length, g k < a.vertices.length)
    (hg₂ : ∀ k, g₂ (g₂ k) = k) (hlt₂ : ∀ k < b.vertices.length, g₂ k < b.vertices.length)
    (j : Op₂) :
    glue (Sum.map (Sum.map (End.map id g id) id)
        (Sum.map id (Prod.map (Sum.map (End.map id g id) id) id)) j)
        (a.renumber g id) (b.renumber g₂ id) =
      (glue j a b).renumber (juxtMap g g₂ a.vertices.length b.vertices.length) id := by
  have hf := map_injective_of_involutive (juxtMap_involutive hg hlt hg₂ hlt₂)
  have hJ := juxt_renumber (g₂ := g₂) ha hb hlt
  have ha' := renumber_juxtMap_left (g := g) (g₂ := g₂) ha b.vertices.length
  have hv : ∀ sg, ((juxt a b).renumber (juxtMap g g₂ a.vertices.length b.vertices.length)
      id).vertices ++ [sg] = renumberTypes (juxtMap g g₂ a.vertices.length b.vertices.length)
        ((juxt a b).vertices ++ [sg]) := fun sg => by
    have hl : (juxt a b).vertices.length = a.vertices.length + b.vertices.length :=
      List.length_append
    exact (renumberTypes_append_left _ (fun k hk => juxtMap_of_le (hl ▸ hk))
      fun k hk => hl ▸ juxtMap_lt hlt hlt₂ (hl ▸ hk)).symm
  have hleg : ∀ l : Leg, End.leg (a.vertices.length + b.vertices.length) l =
      End.map id (juxtMap g g₂ a.vertices.length b.vertices.length) id
        (End.leg (a.vertices.length + b.vertices.length) l) := fun l =>
    congrArg (End.leg · l) (juxtMap_of_le le_rfl).symm
  have hs : ∀ ε, (a.renumber (juxtMap g g₂ a.vertices.length b.vertices.length) id).strandAt
      (End.map id g id ε) = (a.strandAt ε).map fun s =>
        (End.map id (juxtMap g g₂ a.vertices.length b.vertices.length) id s.1, s.2.1,
          End.map id (juxtMap g g₂ a.vertices.length b.vertices.length) id s.2.2) := fun ε => by
    rw [ha', strandAt_renumber (map_injective_of_involutive hg)]
    cases hs : a.strandAt ε with
    | none => rfl
    | some s => exact congrArg some (map_juxtMap_left ha _ (List.mem_of_find?_eq_some hs)).symm
  have hnv : (a.renumber g id).vertices.length + (b.renumber g₂ id).vertices.length =
      a.vertices.length + b.vertices.length :=
    congrArg₂ (· + ·) (length_renumberTypes _ _) (length_renumberTypes _ _)
  rw [← ha'] at hJ hnv ⊢
  have hI := insertable_renumber (map_injective_of_involutive hg₂) b
  have ho : ∀ i, (b.renumber g₂ id).isOut (End.tangle i) = b.isOut (End.tangle i) := fun i =>
    isOut_renumber (map_injective_of_involutive hg₂) (End.tangle i) b
  generalize juxtMap g g₂ a.vertices.length b.vertices.length = G at *
  have he : ∀ {g : ℕ → ℕ} (x : Diagram σ), (x.renumber g id).ends = x.ends := fun _ => rfl
  have hfu : ∀ (p q : ℕ) (x : Diagram σ), (fuse (End.tangle p) (fuse (End.tangle q)
      (x.renumber G id))).setEnds a.ends =
        ((fuse (End.tangle p) (fuse (End.tangle q) x)).setEnds a.ends).renumber G id := fun p q x =>
    congrArg (fun y => y.setEnds a.ends) ((congrArg (fuse (End.tangle p))
      (fuse_renumber hf (End.tangle q) x)).trans (fuse_renumber hf (End.tangle p) _))
  have hst : ∀ l : Leg, (((juxt a b).renumber G id).mapEnds fun x => if x = End.tangle a.ends then
      End.leg (a.vertices.length + b.vertices.length) l else x).strands =
        ((juxt a b).mapEnds fun x => if x = End.tangle a.ends then
          End.leg (a.vertices.length + b.vertices.length) l else x).strands.map fun s =>
            (End.map id G id s.1, s.2.1, End.map id G id s.2.2) := fun l => by
    have hx : ∀ x, (if End.map id G id x = End.tangle a.ends then
        End.leg (a.vertices.length + b.vertices.length) l else End.map id G id x) =
          End.map id G id (if x = End.tangle a.ends then
            End.leg (a.vertices.length + b.vertices.length) l else x) := fun x => by
      by_cases hx : x = End.tangle a.ends
      · rw [if_pos hx, hx, ← hleg]
        exact if_pos rfl
      · rw [if_neg hx]
        exact if_neg fun h => hx (hf h)
    change ((juxt a b).strands.map _).map _ = ((juxt a b).strands.map _).map _
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => Prod.ext (hx s.1) (Prod.ext rfl (hx s.2.2))
  have her := fun (x : Diagram σ) (s : Strand) =>
    List.map_erase (strandMap_injective hf) (a := s) x.strands
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · change SKTG.insert (End.map id g id ε) _ _ = (SKTG.insert ε a b).renumber G id
    unfold SKTG.insert
    rw [hs]
    cases a.strandAt ε with
    | none => rfl
    | some s =>
      have key : ∀ p q, ((juxt a b).renumber G id).setStrands
          ((End.map id G id s.1, [], End.tangle p) :: (End.tangle q, s.2.1, End.map id G id s.2.2) ::
            ((juxt a b).renumber G id).strands.erase
              (End.map id G id s.1, s.2.1, End.map id G id s.2.2)) =
          ((juxt a b).setStrands ((s.1, [], End.tangle p) :: (End.tangle q, s.2.1, s.2.2) ::
            (juxt a b).strands.erase s)).renumber G id := fun p q =>
        congrArg (fun L => ((juxt a b).renumber G id).setStrands
          (_ :: (End.tangle q, s.2.1, _) :: L)) (her (juxt a b) s).symm
      simp only [Option.map_some, hI, ho, hJ, he, key, hfu]
      split_ifs <;> rfl
  · change insertLoop k _ _ = (insertLoop k a b).renumber G id
    unfold insertLoop
    rw [show (a.renumber G id).loops = a.loops from rfl]
    cases a.loops[k]? with
    | none => rfl
    | some w =>
      have key : ∀ p q, (((juxt a b).renumber G id).setStrands
          ((End.tangle p, w, End.tangle q) :: ((juxt a b).renumber G id).strands)).setLoops
            (((juxt a b).renumber G id).loops.eraseIdx k) =
          (((juxt a b).setStrands ((End.tangle p, w, End.tangle q) :: (juxt a b).strands)).setLoops
            ((juxt a b).loops.eraseIdx k)).renumber G id := fun _ _ => rfl
      simp only [hI, ho, hJ, he, key, hfu]
      split_ifs <;> rfl
  · change SKTG.union _ _ = (SKTG.union a b).renumber G id
    unfold SKTG.union
    rw [he, he, hJ]
    split_ifs <;> rfl
  · change stick (End.map id g id ε) sg _ _ = (stick ε sg a b).renumber G id
    unfold stick
    rw [hs]
    cases a.strandAt ε with
    | none => rfl
    | some s =>
      have key : ∀ (l l' : Leg) (L : List Strand), (End.map id G id s.1, [],
          End.leg (a.vertices.length + b.vertices.length) l) ::
            (End.leg (a.vertices.length + b.vertices.length) l', s.2.1, End.map id G id s.2.2) ::
              L.map (fun s => (End.map id G id s.1, s.2.1, End.map id G id s.2.2)) =
          ((s.1, [], End.leg (a.vertices.length + b.vertices.length) l) ::
            (End.leg (a.vertices.length + b.vertices.length) l', s.2.1, s.2.2) :: L).map
              fun s => (End.map id G id s.1, s.2.1, End.map id G id s.2.2) := fun l l' L => by
        rw [List.map_cons, List.map_cons, ← hleg, ← hleg]
      simp only [Option.map_some, he, hJ, hnv, hv, hst, ← her, key]
      split_ifs <;> rfl
  · change stickLoop k sg _ _ = (stickLoop k sg a b).renumber G id
    unfold stickLoop
    rw [show (a.renumber G id).loops = a.loops from rfl]
    cases a.loops[k]? with
    | none => rfl
    | some w =>
      have key : ∀ (l l' : Leg) (L : List Strand),
          (End.leg (a.vertices.length + b.vertices.length) l, w,
            End.leg (a.vertices.length + b.vertices.length) l') ::
              L.map (fun s => (End.map id G id s.1, s.2.1, End.map id G id s.2.2)) =
          ((End.leg (a.vertices.length + b.vertices.length) l, w,
            End.leg (a.vertices.length + b.vertices.length) l') :: L).map
              fun s => (End.map id G id s.1, s.2.1, End.map id G id s.2.2) := fun l l' L => by
        rw [List.map_cons, ← hleg, ← hleg]
      simp only [he, hJ, hnv, hv, hst, key]
      split_ifs <;> rfl

/-- The inputs fit an operation whatever the numbers of their vertices. -/
theorem fits_renumber (hg : ∀ k, g (g k) = k) (hg₂ : ∀ k, g₂ (g₂ k) = k) (j : Op₂) :
    Fits (Sum.map (Sum.map (End.map id g id) id)
        (Sum.map id (Prod.map (Sum.map (End.map id g id) id) id)) j)
        (a.renumber g id) (b.renumber g₂ id) ↔ Fits j a b := by
  have hI := insertable_renumber (map_injective_of_involutive hg₂) b
  have hs : ∀ ε, ((a.renumber g id).strandAt (End.map id g id ε)).isSome = (a.strandAt ε).isSome :=
    fun ε => (congrArg Option.isSome (strandAt_renumber (map_injective_of_involutive hg) ε a)).trans
      (Option.isSome_map ..)
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  exacts [and_congr (iff_of_eq (congrArg (· = true) (hs ε))) hI, and_congr Iff.rfl hI, Iff.rfl,
    and_congr (iff_of_eq (congrArg (· = true) (hs ε))) Iff.rfl, Iff.rfl]

/-- An operation with two inputs returns its first input, or its result has the vertices of both. -/
theorem glue_eq_or_le (j : Op₂) (a b : Diagram σ) : glue j a b = a ∨
    a.vertices.length + b.vertices.length ≤ (glue j a b).vertices.length := by
  have h : a.vertices.length + b.vertices.length ≤ (juxt a b).vertices.length :=
    List.length_append.ge
  have hf : ∀ (p q n : ℕ) (x : Diagram σ), x.vertices = (juxt a b).vertices →
      a.vertices.length + b.vertices.length ≤
        ((fuse (End.tangle p) (fuse (End.tangle q) x)).setEnds n).vertices.length :=
    fun p q n x hx => by
      change _ ≤ (fuse (End.tangle p) (fuse (End.tangle q) x)).vertices.length
      rwa [vertices_fuse, vertices_fuse, hx]
  have hs : ∀ sg : Bool, a.vertices.length + b.vertices.length ≤
      ((juxt a b).vertices ++ [sg]).length := fun sg =>
    h.trans (List.length_append.ge.trans' (Nat.le_add_right _ _))
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · change SKTG.insert ε a b = a ∨ _ ≤ (SKTG.insert ε a b).vertices.length
    unfold SKTG.insert
    cases a.strandAt ε with
    | none => exact Or.inl rfl
    | some s =>
      dsimp only
      split_ifs
      exacts [Or.inr (hf _ _ _ _ rfl), Or.inr (hf _ _ _ _ rfl), Or.inl rfl]
  · change insertLoop k a b = a ∨ _ ≤ (insertLoop k a b).vertices.length
    unfold insertLoop
    cases a.loops[k]? with
    | none => exact Or.inl rfl
    | some w =>
      dsimp only
      split_ifs
      exacts [Or.inr (hf _ _ _ _ rfl), Or.inr (hf _ _ _ _ rfl), Or.inl rfl]
  · change SKTG.union a b = a ∨ _ ≤ (SKTG.union a b).vertices.length
    unfold SKTG.union
    split_ifs
    exacts [Or.inr h, Or.inl rfl]
  · change stick ε sg a b = a ∨ _ ≤ (stick ε sg a b).vertices.length
    unfold stick
    cases a.strandAt ε with
    | none => exact Or.inl rfl
    | some s =>
      dsimp only
      split_ifs
      exacts [Or.inr (hs _), Or.inr (hs _), Or.inl rfl]
  · change stickLoop k sg a b = a ∨ _ ≤ (stickLoop k sg a b).vertices.length
    unfold stickLoop
    cases a.loops[k]? with
    | none => exact Or.inl rfl
    | some w =>
      dsimp only
      split_ifs
      exacts [Or.inr (hs _), Or.inr (hs _), Or.inl rfl]

/-- **Renumbering the vertices of the first input** of an operation. -/
theorem glue_renumber_left (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hg : IsAdjacentSwap a.vertices.length g) (j : Op₂) :
    IsAdjacentSwap (glue j a b).vertices.length g ∧
      glue (Sum.map (Sum.map (End.map id g id) id)
        (Sum.map id (Prod.map (Sum.map (End.map id g id) id) id)) j) (a.renumber g id) b =
          (glue j a b).renumber g id := by
  constructor
  · rcases hg with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨k, ?_, rfl⟩
      rcases glue_eq_or_le j a b with h | h
      · rwa [h]
      · omega
  · have := glue_renumber (g₂ := id) ha hb hg.involutive (fun k hk => hg.lt hk) (fun _ => rfl)
      (fun _ h => h) j
    rw [renumber_id] at this
    have hj : juxtMap g id a.vertices.length b.vertices.length = g := by
      funext x
      have hx : a.vertices.length ≤ x → g x = x := fun hx => by
        rcases hg with rfl | ⟨k, hk, rfl⟩
        exacts [rfl, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      unfold juxtMap
      split_ifs
      exacts [rfl, by rw [id, hx] <;> omega, (hx (by omega)).symm]
    rwa [hj] at this

/-- **Renumbering the vertices of the second input** of an operation. -/
theorem glue_renumber_right (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hg : IsAdjacentSwap b.vertices.length g) (j : Op₂) :
    ∃ g', IsAdjacentSwap (glue j a b).vertices.length g' ∧
      glue j a (b.renumber g id) = (glue j a b).renumber g' id := by
  have key := glue_renumber (g := id) ha hb (fun _ => rfl) (fun _ h => h) hg.involutive
    (fun k hk => hg.lt hk) j
  have hj : Sum.map (Sum.map (End.map id id id) id)
      (Sum.map id (Prod.map (Sum.map (End.map id id id) id) id)) j = j := by
    have : End.map id id id = id := funext fun ε => by rcases ε with i | ⟨v, l⟩ | c <;> rfl
    simp [this]
  rw [renumber_id, hj] at key
  rcases hg with rfl | ⟨k, hk, rfl⟩
  · exact ⟨id, Or.inl rfl, by rw [renumber_id, renumber_id]⟩
  rcases glue_eq_or_le j a b with h | h
  · exact ⟨id, Or.inl rfl, by
      rw [key, h, renumber_juxtMap_left ha, renumber_id]⟩
  · refine ⟨_, Or.inr ⟨a.vertices.length + k, by omega, ?_⟩, key⟩
    funext x
    unfold juxtMap
    simp only [Equiv.swap_apply_def, id]
    split_ifs <;> omega

end WFoamB.ChordRel
