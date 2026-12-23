import Canon.Lemmas.WFoam.Valid

/-!
# The wen parities of the edges under the operations on diagrams

The edges of a diagram on a foam skeleton with their reduced wen parities
(`WFoamB.Diagram.edgeParities`) are kept by the relations of w-tangled foams, up to the order of
the edges. This file shows that every operation on diagrams carries this list to a list that
is computed from it alone, again up to the order of the edges, so that two valid diagrams with
the same tangle ends, vertices, caps and edges with parities (`WFoamB.Diagram.ParityEq`) have
images with the same.

* Joining two edges at an end that is not a cap adds their parities, or gives parity `false`
  when the new edge ends at a cap (`WFoamB.fuseEntries`, `WFoamB.edgeParitiesOf_fuse`); the edge
  that stops at an end and the edge that starts there are found in any order of the edges
  (`WFoamB.fuseEntries_perm`).
* The gluing of two tangle ends, the disjoint union and the action of a wiring diagram
  (`WFoamB.Diagram.ParityEq.contract`, `WFoamB.Diagram.ParityEq.juxt`,
  `WFoamB.Diagram.ParityEq.rewire`); the reversal and the deletion of an edge
  (`WFoamB.Diagram.ParityEq.switch`, `WFoamB.Diagram.ParityEq.delete`).
* The unzip of an edge between two vertices and of a capped edge, for words on the two copies
  that have the wen parity of the edge (`WFoamB.Diagram.edgeUnzipWith_spec`,
  `WFoamB.Diagram.discUnzipWith_spec`); an edge between two stems can be unzipped exactly when
  its reduced wen parity is odd (`WFoamB.Diagram.edgeUnzippable_iff`).
-/

namespace WFoamB

open Diagram

variable {σ : Type}

/-! ### Edges with their reduced wen parities -/

/-- An edge with its reduced wen parity: the end where it starts, the parity and the end where
it stops. -/
def entry (tw : End → Bool) (s : Strand) : End × Bool × End :=
  (s.1, edgeParity tw s.1 (wenCount s.2.1) s.2.2, s.2.2)

theorem edgeParitiesOf_eq_map (tw : End → Bool) (l : List Strand) :
    edgeParitiesOf tw l = l.map (entry tw) := rfl

/-- The reduced wen parity of an edge does not depend on its direction. -/
theorem edgeParity_comm (tw : End → Bool) (a : End) (n : ℕ) (b : End) :
    edgeParity tw b n a = edgeParity tw a n b := by
  unfold edgeParity
  cases a.isCap <;> cases b.isCap <;> cases tw a <;> cases tw b <;> simp

/-- The reduced wen parity of two edges joined at an end that is not a cap. -/
theorem edgeParity_add (tw : End → Bool) {ε : End} (hε : ε.isCap = false) (a b : End)
    (n m : ℕ) : edgeParity tw a (n + m) b =
      (!(a.isCap || b.isCap) && (edgeParity tw a n ε != edgeParity tw ε m b)) := by
  unfold edgeParity
  rw [hε]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    cases a.isCap <;> cases b.isCap <;> cases tw a <;> cases tw b <;> cases tw ε <;>
    simp [Nat.add_mod, hn, hm]

/-- In two lists that are permutations of each other, in which at most one member passes a test,
the first member that passes it is the same. -/
theorem find?_eq_of_perm {α : Type} {p : α → Bool} {l l' : List α} (h : l.Perm l')
    (hu : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) : l.find? p = l'.find? p := by
  cases h1 : l.find? p with
  | none =>
    symm
    rw [List.find?_eq_none] at h1 ⊢
    exact fun x hx => h1 x (h.mem_iff.2 hx)
  | some a =>
    have ha := List.mem_of_find?_eq_some h1
    have hpa := List.find?_some h1
    cases h2 : l'.find? p with
    | none =>
      rw [List.find?_eq_none] at h2
      exact absurd hpa (h2 a (h.mem_iff.1 ha))
    | some b =>
      have hb := List.mem_of_find?_eq_some h2
      have hpb := List.find?_some h2
      rw [hu a ha b (h.mem_iff.2 hb) hpa hpb]

/-- Joining, in a list of edges with parities, the edge that stops at the end `ε` to the edge
that starts there: the counterpart of `WFoamB.Diagram.fuse`. -/
def fuseEntries (ε : End) (es : List (End × Bool × End)) : List (End × Bool × End) :=
  match es.find? (fun e => decide (e.2.2 = ε)), es.find? (fun e => decide (e.1 = ε)) with
  | some x, some y =>
    if x = y then es.erase x
    else (x.1, !(x.1.isCap || y.2.2.isCap) && (x.2.1 != y.2.1), y.2.2) :: (es.erase x).erase y
  | some _, none => es
  | none, _ => es

/-- The reduced wen parities of the edges after two of them are joined at an end that is not a
cap. -/
theorem edgeParitiesOf_fuse (tw : End → Bool) {ε : End} (hε : ε.isCap = false)
    {d : Diagram σ} (hd : d.starts.Nodup) :
    edgeParitiesOf tw (fuse ε d).strands = fuseEntries ε (edgeParitiesOf tw d.strands) := by
  have hinj : ∀ s ∈ d.strands, ∀ t ∈ d.strands, entry tw s = entry tw t → s = t :=
    fun s hs t ht h => List.inj_on_of_nodup_map hd hs ht 
      (congrArg Prod.fst h : (entry tw s).1 = (entry tw t).1)
  have hI : (edgeParitiesOf tw d.strands).find? (fun e => decide (e.2.2 = ε)) =
      (d.strandInto ε).map (entry tw) := by
    rw [edgeParitiesOf_eq_map, List.find?_map]
    rfl
  have hF : (edgeParitiesOf tw d.strands).find? (fun e => decide (e.1 = ε)) =
      (d.strandFrom ε).map (entry tw) := by
    rw [edgeParitiesOf_eq_map, List.find?_map]
    rfl
  unfold fuseEntries
  rw [hI, hF]
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx]
    rfl
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy]
      rfl
    | some y =>
      have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
      have hxe : x.2.2 = ε := by simpa using List.find?_some hx
      have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
      have hye : y.1 = ε := by simpa using List.find?_some hy
      simp only [Option.map_some]
      by_cases hxy : x = y
      · subst hxy
        rw [fuse_of_eq hx hy, if_pos rfl]
        change edgeParitiesOf tw (d.strands.erase x) = _
        rw [edgeParitiesOf_eq_map, edgeParitiesOf_eq_map,
          map_erase_of_forall fun b hb h => hinj b hb x hxm h]
      · rw [fuse_of_ne hx hy hxy, if_neg fun h => hxy (hinj x hxm y hym h)]
        change edgeParitiesOf tw ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (d.strands.erase x).erase y) = _
        rw [edgeParitiesOf_eq_map, edgeParitiesOf_eq_map, List.map_cons,
          map_erase_of_forall fun b hb h => hinj b (List.mem_of_mem_erase hb) y hym h,
          map_erase_of_forall fun b hb h => hinj b hb x hxm h]
        congr 1
        have hw : wenCount (x.2.1 ++ y.2.1) = wenCount x.2.1 + wenCount y.2.1 :=
          List.count_append
        change (x.1, edgeParity tw x.1 (wenCount (x.2.1 ++ y.2.1)) y.2.2, y.2.2) =
          (x.1, (!(x.1.isCap || y.2.2.isCap) && (edgeParity tw x.1 (wenCount x.2.1) x.2.2 !=
            edgeParity tw y.1 (wenCount y.2.1) y.2.2)), y.2.2)
        rw [hw, edgeParity_add tw hε, hxe, hye]

/-- Joining two edges at an end is compatible with permutations of the list of edges, when no
two edges start at the same end and no two stop at the same end. -/
theorem fuseEntries_perm {ε : End} {es es' : List (End × Bool × End)} (h : es.Perm es')
    (hs : (es.map fun e => e.1).Nodup) (ht : (es.map fun e => e.2.2).Nodup) :
    (fuseEntries ε es).Perm (fuseEntries ε es') := by
  have h1 : es.find? (fun e => decide (e.2.2 = ε)) = es'.find? (fun e => decide (e.2.2 = ε)) :=
    find?_eq_of_perm h fun a ha b hb pa pb => List.inj_on_of_nodup_map ht ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)
  have h2 : es.find? (fun e => decide (e.1 = ε)) = es'.find? (fun e => decide (e.1 = ε)) :=
    find?_eq_of_perm h fun a ha b hb pa pb => List.inj_on_of_nodup_map hs ha hb
      ((of_decide_eq_true pa).trans (of_decide_eq_true pb).symm)
  unfold fuseEntries
  rw [← h1, ← h2]
  cases es.find? (fun e => decide (e.2.2 = ε)) with
  | none => exact h
  | some x =>
    cases es.find? (fun e => decide (e.1 = ε)) with
    | none => exact h
    | some y =>
      dsimp only
      split_ifs
      · exact h.erase x
      · exact ((h.erase x).erase y).cons _

namespace Diagram

/-- The ends where the edges start, read off the list of edges with parities. -/
theorem starts_eq_map (d : Diagram σ) : d.starts = d.edgeParities.map fun e => e.1 := by
  unfold starts Diagram.edgeParities edgeParitiesOf
  rw [List.map_map]
  rfl

/-- The ends where the edges stop, read off the list of edges with parities. -/
theorem stops_eq_map (d : Diagram σ) : d.stops = d.edgeParities.map fun e => e.2.2 := by
  unfold stops Diagram.edgeParities edgeParitiesOf
  rw [List.map_map]
  rfl

theorem HasSkeleton.nodup_starts {d : Diagram σ} (hd : d.HasSkeleton) : d.starts.Nodup := by
  have h := hd.nodup_strandEnds
  rw [List.nodup_iff_count_le_one] at h ⊢
  intro e
  have := h e
  rw [count_strandEnds] at this
  omega

theorem HasSkeleton.nodup_stops {d : Diagram σ} (hd : d.HasSkeleton) : d.stops.Nodup := by
  have h := hd.nodup_strandEnds
  rw [List.nodup_iff_count_le_one] at h ⊢
  intro e
  have := h e
  rw [count_strandEnds] at this
  omega

/-- In a diagram with its skeleton no end is both the start of an edge and the stop of an
edge. -/
theorem HasSkeleton.not_mem_stops {d : Diagram σ} (hd : d.HasSkeleton) {e : End}
    (h : e ∈ d.starts) : e ∉ d.stops := by
  have h1 := hd.nodup_strandEnds
  rw [List.nodup_iff_count_le_one] at h1
  have h2 := h1 e
  rw [count_strandEnds] at h2
  intro h'
  have := List.count_pos_iff.2 h
  have := List.count_pos_iff.2 h'
  omega

/-- Joining two edges keeps the property that no two edges start at the same end and no two
stop at the same end. -/
theorem nodup_fuse {ε : End} {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) :
    (fuse ε d).starts.Nodup ∧ (fuse ε d).stops.Nodup := by
  by_cases h1 : ε ∈ d.stops
  · by_cases h2 : ε ∈ d.starts
    · have hc := count_fuse h1 h2
      rw [List.nodup_iff_count_le_one] at hs ht ⊢
      rw [List.nodup_iff_count_le_one]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := (hc e).1
        have := hs e
        omega
      · have := (hc e).2
        have := ht e
        omega
    · rw [fuse_of_strandFrom_eq_none (Option.not_isSome_iff_eq_none.1
        fun h => h2 (strandFrom_isSome_iff.1 h))]
      exact ⟨hs, ht⟩
  · rw [fuse_of_strandInto_eq_none (Option.not_isSome_iff_eq_none.1
      fun h => h1 (strandInto_isSome_iff.1 h))]
    exact ⟨hs, ht⟩

/-- The starts and the stops of the edges after the two edges at the end `ε` are joined: the
end `ε` is removed from both. -/
theorem mem_fuse {ε : End} {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    (h1 : ε ∈ d.stops) (h2 : ε ∈ d.starts) (e : End) :
    (e ∈ (fuse ε d).starts ↔ e ∈ d.starts ∧ e ≠ ε) ∧
      (e ∈ (fuse ε d).stops ↔ e ∈ d.stops ∧ e ≠ ε) := by
  have hc := count_fuse h1 h2 e
  rw [List.nodup_iff_count_le_one] at hs ht
  have a := hs e
  have b := ht e
  simp only [← List.count_pos_iff]
  by_cases he : e = ε
  · simp only [he, if_true, ne_eq, not_true_eq_false, and_false, iff_false] at hc ⊢
    have a' := hs ε
    have b' := ht ε
    omega
  · simp only [he, if_false, ne_eq, not_false_eq_true, and_true] at hc ⊢
    omega

end Diagram

/-! ### Renaming the ends -/

theorem End.isCap_map (f g h : ℕ → ℕ) (e : End) : (End.map f g h e).isCap = e.isCap := by
  rcases e with i | ⟨v, l⟩ | c <;> rfl

theorem End.twist_map_tangle (vs : List Bool) (f h : ℕ → ℕ) (e : End) :
    End.twist vs (End.map f id h e) = End.twist vs e := by
  rcases e with i | ⟨v, l⟩ | c <;> rfl

/-- The reduced wen parities of the edges when the ends are renamed, the twisted ends being
renamed accordingly. -/
theorem edgeParitiesOf_map_ends (tw tw' : End → Bool) (f : End → End) (L : List Strand)
    (hc : ∀ e, (f e).isCap = e.isCap)
    (h : ∀ s ∈ L, tw' (f s.1) = tw s.1 ∧ tw' (f s.2.2) = tw s.2.2) :
    edgeParitiesOf tw' (L.map fun s => (f s.1, s.2.1, f s.2.2)) =
      (edgeParitiesOf tw L).map fun e => (f e.1, e.2.1, f e.2.2) := by
  unfold edgeParitiesOf
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨h1, h2⟩ := h s hs
  simp only [Function.comp_apply, edgeParity, hc, h1, h2]

namespace Diagram

/-- Renaming the tangle ends and the caps renames the ends of the edges with parities. -/
theorem edgeParities_mapEnds (f h : ℕ → ℕ) (d : Diagram σ) :
    (d.mapEnds (End.map f id h)).edgeParities = d.edgeParities.map fun e =>
      (End.map f id h e.1, e.2.1, End.map f id h e.2.2) :=
  edgeParitiesOf_map_ends _ _ _ _ (End.isCap_map f id h)
    fun _ _ => ⟨End.twist_map_tangle _ f h _, End.twist_map_tangle _ f h _⟩

/-! ### Diagrams with the same edges and parities -/

/-- Two diagrams have the same numbers of tangle ends, of vertices and of caps, and the same
edges with the same reduced wen parities, up to the order of the edges. -/
def ParityEq (a b : Diagram σ) : Prop :=
  a.ends = b.ends ∧ a.vertices.length = b.vertices.length ∧ a.caps = b.caps ∧
    a.edgeParities.Perm b.edgeParities

theorem ParityEq.refl (a : Diagram σ) : ParityEq a a :=
  ⟨rfl, rfl, rfl, List.Perm.refl _⟩

theorem ParityEq.symm {a b : Diagram σ} (h : ParityEq a b) : ParityEq b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem ParityEq.trans {a b c : Diagram σ} (h : ParityEq a b) (h' : ParityEq b c) :
    ParityEq a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem ParityEq.starts_perm {a b : Diagram σ} (h : ParityEq a b) : a.starts.Perm b.starts := by
  rw [starts_eq_map, starts_eq_map]
  exact h.2.2.2.map _

theorem ParityEq.stops_perm {a b : Diagram σ} (h : ParityEq a b) : a.stops.Perm b.stops := by
  rw [stops_eq_map, stops_eq_map]
  exact h.2.2.2.map _

theorem ParityEq.isOut_eq {a b : Diagram σ} (h : ParityEq a b) (ε : End) :
    a.isOut ε = b.isOut ε :=
  Bool.eq_iff_iff.2 (isOut_iff.trans (h.stops_perm.mem_iff.trans isOut_iff.symm))

theorem ParityEq.boundary_eq {a b : Diagram σ} (h : ParityEq a b) : a.boundary = b.boundary := by
  unfold boundary
  rw [h.1]
  exact List.map_congr_left fun i _ => h.isOut_eq _

/-! ### Gluing two tangle ends -/

theorem map_ite_of_ne {i j : ℕ} {e : End} (h : e ≠ End.tangle j) :
    End.map (fun k => if k = j then i else k) id id e = e := by
  rcases e with k | ⟨v, l⟩ | c
  · have hk : k ≠ j := fun hk => h (congrArg End.tangle hk)
    change End.tangle (if k = j then i else k) = End.tangle k
    rw [if_neg hk]
  · rfl
  · rfl

/-- When two tangle ends of opposite directions are given one name, no two edges start at the
same end and no two stop at the same end. -/
theorem HasSkeleton.nodup_mapEnds_ite {d : Diagram σ} (hd : d.HasSkeleton) {i j : ℕ}
    (hi : i < d.ends) (hj : j < d.ends)
    (hout : d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)) :
    (d.mapEnds (End.map (fun k => if k = j then i else k) id id)).starts.Nodup ∧
      (d.mapEnds (End.map (fun k => if k = j then i else k) id id)).stops.Nodup := by
  obtain ⟨a, b, x, y, hab, -, -, ha, hb⟩ := hd.exists_strands_of_isOut_ne hi hj hout
  have key : ∀ (L : List End) (c : ℕ), End.tangle c ∉ L →
      (∀ z ∈ L, z = End.tangle i ∨ z = End.tangle j → z ≠ End.tangle c → ∀ z' ∈ L,
        z' = End.tangle i ∨ z' = End.tangle j → z = z') → L.Nodup →
      (L.map (End.map (fun k => if k = j then i else k) id id)).Nodup := by
    intro L c hc hL hn
    refine List.Nodup.map_on (fun e he e' he' hee' => ?_) hn
    by_cases hm : End.map (fun k => if k = j then i else k) id id e = End.tangle i
    · have h1 := map_ite_eq_tangle.1 hm
      have h2 := map_ite_eq_tangle.1 (hee' ▸ hm)
      exact hL e he h1 (fun h => hc (h ▸ he)) e' he' h2
    · have h1 : e ≠ End.tangle j := fun h => hm (map_ite_eq_tangle.2 (Or.inr h))
      have h2 : e' ≠ End.tangle j := fun h => hm (hee'.trans (map_ite_eq_tangle.2 (Or.inr h)))
      rw [map_ite_of_ne h1, map_ite_of_ne h2] at hee'
      exact hee'
  have two : ∀ (L : List End) (c c' : ℕ), ((c = i ∧ c' = j) ∨ (c = j ∧ c' = i)) →
      End.tangle c ∉ L → ∀ z ∈ L, z = End.tangle i ∨ z = End.tangle j → z = End.tangle c' := by
    intro L c c' hcc hc z hz hz'
    rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hz' with rfl | rfl
      · exact absurd hz hc
      · rfl
    · rcases hz' with rfl | rfl
      · rfl
      · exact absurd hz hc
  rw [starts_mapEnds, stops_mapEnds]
  refine ⟨key d.starts a ha (fun z hz hz' _ z' hz1 hz2 => ?_) hd.nodup_starts,
    key d.stops b hb (fun z hz hz' _ z' hz1 hz2 => ?_) hd.nodup_stops⟩
  · rw [two d.starts a b hab ha z hz hz', two d.starts a b hab ha z' hz1 hz2]
  · have hba : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    rw [two d.stops b a hba hb z hz hz', two d.stops b a hba hb z' hz1 hz2]

/-- Gluing two tangle ends, on a list of edges with parities: the counterpart of
`WFoamB.Diagram.contract`. -/
def contractEntries (i j : ℕ) (es : List (End × Bool × End)) : List (End × Bool × End) :=
  (fuseEntries (End.tangle i) (es.map fun e =>
    (End.map (fun k => if k = j then i else k) id id e.1, e.2.1,
      End.map (fun k => if k = j then i else k) id id e.2.2))).map fun e =>
    (End.map (shiftDown [i, j]) id id e.1, e.2.1, End.map (shiftDown [i, j]) id id e.2.2)

theorem contract_of {d : Diagram σ} {i j : ℕ}
    (h : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)) :
    contract i j d = ((fuse (End.tangle i)
      (d.mapEnds (End.map (fun k => if k = j then i else k) id id))).mapEnds
        (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2) := by
  unfold contract
  rw [if_pos h]

/-- The edges with parities of a diagram in which two tangle ends are glued. -/
theorem edgeParities_contract {d : Diagram σ} (hd : d.HasSkeleton) {i j : ℕ}
    (h : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)) :
    (contract i j d).edgeParities = contractEntries i j d.edgeParities := by
  rw [contract_of h]
  change ((fuse (End.tangle i)
    (d.mapEnds (End.map (fun k => if k = j then i else k) id id))).mapEnds
      (End.map (shiftDown [i, j]) id id)).edgeParities = _
  rw [edgeParities_mapEnds]
  change List.map _ (edgeParitiesOf (End.twist (fuse (End.tangle i)
    (d.mapEnds (End.map (fun k => if k = j then i else k) id id))).vertices) _) = _
  rw [vertices_fuse, edgeParitiesOf_fuse _ rfl (hd.nodup_mapEnds_ite h.1 h.2.1 h.2.2.2).1]
  change List.map _ (fuseEntries _
    (d.mapEnds (End.map (fun k => if k = j then i else k) id id)).edgeParities) = _
  rw [edgeParities_mapEnds]
  rfl

theorem ParityEq.contract {a b : Diagram σ} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : ParityEq a b) (i j : ℕ) : ParityEq (contract i j a) (contract i j b) := by
  by_cases hc : i < a.ends ∧ j < a.ends ∧ i ≠ j ∧
      a.isOut (End.tangle i) ≠ a.isOut (End.tangle j)
  · have hc' : i < b.ends ∧ j < b.ends ∧ i ≠ j ∧
        b.isOut (End.tangle i) ≠ b.isOut (End.tangle j) := by
      rw [← h.1, ← h.isOut_eq, ← h.isOut_eq]
      exact hc
    have hn := ha.nodup_mapEnds_ite hc.1 hc.2.1 hc.2.2.2
    rw [starts_eq_map, stops_eq_map, edgeParities_mapEnds] at hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [contract_of hc, contract_of hc']
      exact congrArg (· - 2) h.1
    · rw [contract_of hc, contract_of hc']
      change (fuse _ _).vertices.length = (fuse _ _).vertices.length
      rw [vertices_fuse, vertices_fuse]
      exact h.2.1
    · rw [contract_of hc, contract_of hc']
      change (fuse _ _).caps = (fuse _ _).caps
      rw [caps_fuse, caps_fuse]
      exact h.2.2.1
    · rw [edgeParities_contract ha hc, edgeParities_contract hb hc']
      exact (fuseEntries_perm (h.2.2.2.map _) hn.1 hn.2).map _
  · have hc' : ¬(i < b.ends ∧ j < b.ends ∧ i ≠ j ∧
        b.isOut (End.tangle i) ≠ b.isOut (End.tangle j)) := by
      rw [← h.1, ← h.isOut_eq, ← h.isOut_eq]
      exact hc
    rw [contract_of_not hc, contract_of_not hc']
    exact h

theorem ParityEq.contractLast (n : ℕ) : ∀ (m : ℕ) {a b : Diagram σ}, a.Valid → b.Valid →
    ParityEq a b → ParityEq (contractLast n m a) (contractLast n m b)
  | 0, _, _, _, _, h => h
  | m + 1, _, _, ha, hb, h =>
    ParityEq.contractLast n m (ha.contract _ _) (hb.contract _ _) (h.contract ha.1 hb.1 _ _)

/-! ### Disjoint unions and wiring diagrams -/

theorem twist_append_left {d : Diagram σ} {e : End} (he : e ∈ d.skeletonEnds) (vs : List Bool) :
    End.twist (d.vertices ++ vs) e = End.twist d.vertices e := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds he
    change (!(d.vertices ++ vs).getD v true) = !d.vertices.getD v true
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
  · rfl

theorem twist_append_right (vs vs' : List Bool) (f h : ℕ → ℕ) (e : End) :
    End.twist (vs ++ vs') (End.map f (· + vs.length) h e) = End.twist vs' e := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · change (!(vs ++ vs').getD (v + vs.length) true) = !vs'.getD v true
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
  · rfl

/-- The edges with parities of a disjoint union. -/
theorem edgeParities_juxt {a : Diagram σ} (ha : a.HasSkeleton) (b : Diagram σ) :
    (juxt a b).edgeParities = a.edgeParities ++ b.edgeParities.map fun e =>
      (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e.1, e.2.1,
        End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e.2.2) := by
  change edgeParitiesOf (End.twist (a.vertices ++ b.vertices)) (a.strands ++ b.strands.map
    fun s => (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
      s.2.1.map (Mark.map (· + a.chords.length)),
      End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2)) = _
  unfold Diagram.edgeParities edgeParitiesOf
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun s hs => ?_
    have h1 : s.1 ∈ a.skeletonEnds :=
      ha.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩)
    have h2 : s.2.2 ∈ a.skeletonEnds :=
      ha.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simp only [edgeParity, twist_append_left h1, twist_append_left h2]
  · refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp_apply, edgeParity, End.isCap_map, twist_append_right,
      wenCount_map _ (mark_map_eq_wen _)]

theorem ParityEq.juxt {a a' b b' : Diagram σ} (ha : a.HasSkeleton) (ha' : a'.HasSkeleton)
    (h : ParityEq a a') (h' : ParityEq b b') : ParityEq (juxt a b) (juxt a' b') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change a.ends + b.ends = a'.ends + b'.ends
    rw [h.1, h'.1]
  · change (a.vertices ++ b.vertices).length = (a'.vertices ++ b'.vertices).length
    rw [List.length_append, List.length_append, h.2.1, h'.2.1]
  · change a.caps + b.caps = a'.caps + b'.caps
    rw [h.2.2.1, h'.2.2.1]
  · rw [edgeParities_juxt ha, edgeParities_juxt ha', ← h.1, ← h.2.1, ← h.2.2.1]
    exact h.2.2.2.append (h'.2.2.2.map _)

theorem ParityEq.rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {a b : Diagram σ} (ha : a.Valid) (hb : b.Valid) (h : ParityEq a b) :
    ParityEq (rewire D a) (rewire D b) := by
  unfold Diagram.rewire
  rw [← h.boundary_eq]
  split_ifs
  · exact ParityEq.contractLast _ _ ((valid_ofWiring D).juxt ha) ((valid_ofWiring D).juxt hb)
      (ParityEq.juxt (valid_ofWiring D).1 (valid_ofWiring D).1 (ParityEq.refl _) h)
  · exact h

/-! ### Reversing and deleting an edge -/

theorem find?_edgeParities_start (d : Diagram σ) (ε : End) :
    d.edgeParities.find? (fun e => decide (e.1 = ε)) =
      (d.strandFrom ε).map (entry (End.twist d.vertices)) := by
  unfold Diagram.edgeParities
  rw [edgeParitiesOf_eq_map, List.find?_map]
  rfl

theorem find?_edgeParities_stop (d : Diagram σ) (ε : End) :
    d.edgeParities.find? (fun e => decide (e.2.2 = ε)) =
      (d.strandInto ε).map (entry (End.twist d.vertices)) := by
  unfold Diagram.edgeParities
  rw [edgeParitiesOf_eq_map, List.find?_map]
  rfl

theorem find?_edgeParities_at (d : Diagram σ) (ε : End) :
    d.edgeParities.find? (fun e => decide (e.1 = ε ∨ e.2.2 = ε)) =
      (d.strandAt ε).map (entry (End.twist d.vertices)) := by
  unfold Diagram.edgeParities
  rw [edgeParitiesOf_eq_map, List.find?_map]
  rfl

/-- In a diagram with its skeleton, at most one edge with parity starts or stops at an end. -/
theorem HasSkeleton.entry_unique {d : Diagram σ} (hd : d.HasSkeleton) {ε : End}
    {x y : End × Bool × End} (hx : x ∈ d.edgeParities) (hy : y ∈ d.edgeParities)
    (hxε : x.1 = ε ∨ x.2.2 = ε) (hyε : y.1 = ε ∨ y.2.2 = ε) : x = y := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  rw [eq_of_common_end hd.nodup_strandEnds hs ht hxε hyε]

theorem ParityEq.find?_at {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b) (ε : End) :
    a.edgeParities.find? (fun e => decide (e.1 = ε ∨ e.2.2 = ε)) =
      b.edgeParities.find? (fun e => decide (e.1 = ε ∨ e.2.2 = ε)) :=
  find?_eq_of_perm h.2.2.2 fun _ hx _ hy px py =>
    ha.entry_unique hx hy (of_decide_eq_true px) (of_decide_eq_true py)

theorem ParityEq.find?_start {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b)
    (ε : End) : a.edgeParities.find? (fun e => decide (e.1 = ε)) =
      b.edgeParities.find? (fun e => decide (e.1 = ε)) :=
  find?_eq_of_perm h.2.2.2 fun _ hx _ hy px py =>
    ha.entry_unique hx hy (Or.inl (of_decide_eq_true px)) (Or.inl (of_decide_eq_true py))

theorem ParityEq.find?_stop {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b)
    (ε : End) : a.edgeParities.find? (fun e => decide (e.2.2 = ε)) =
      b.edgeParities.find? (fun e => decide (e.2.2 = ε)) :=
  find?_eq_of_perm h.2.2.2 fun _ hx _ hy px py =>
    ha.entry_unique hx hy (Or.inr (of_decide_eq_true px)) (Or.inr (of_decide_eq_true py))

theorem entry_injOn {d : Diagram σ} (hd : d.starts.Nodup) (tw : End → Bool) {s t : Strand}
    (hs : s ∈ d.strands) (ht : t ∈ d.strands) (h : entry tw s = entry tw t) : s = t :=
  List.inj_on_of_nodup_map hd hs ht (congrArg Prod.fst h : (entry tw s).1 = (entry tw t).1)

/-- Reversing the edge at the end `ε`, on a list of edges with parities: the counterpart of
`WFoamB.Diagram.switch`. -/
def switchEntries (ε : End) (es : List (End × Bool × End)) : List (End × Bool × End) :=
  match es.find? (fun e => decide (e.1 = ε ∨ e.2.2 = ε)) with
  | none => es
  | some e => es.map fun t => if t = e then (e.2.2, e.2.1, e.1) else t

theorem counts_switch (flip : σ → σ) (ε : End) (d : Diagram σ) :
    (d.switch flip ε).ends = d.ends ∧ (d.switch flip ε).vertices = d.vertices ∧
      (d.switch flip ε).caps = d.caps := by
  unfold Diagram.switch
  cases d.strandAt ε <;> exact ⟨rfl, rfl, rfl⟩

/-- The edges with parities of a diagram in which an edge is reversed. -/
theorem edgeParities_switch (flip : σ → σ) (ε : End) {d : Diagram σ} (hd : d.starts.Nodup) :
    (d.switch flip ε).edgeParities = switchEntries ε d.edgeParities := by
  unfold switchEntries
  rw [find?_edgeParities_at]
  unfold Diagram.switch
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
    change edgeParitiesOf (End.twist d.vertices)
      (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t) =
      (edgeParitiesOf (End.twist d.vertices) d.strands).map _
    rw [edgeParitiesOf_eq_map, edgeParitiesOf_eq_map, List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    by_cases hts : t = s
    · subst hts
      simp only [Function.comp_apply, if_true]
      change (t.2.2, edgeParity _ t.2.2 (wenCount t.2.1.reverse) t.1, t.1) =
        (t.2.2, edgeParity _ t.1 (wenCount t.2.1) t.2.2, t.1)
      rw [edgeParity_comm, wenCount, List.count_reverse]
      rfl
    · have hne : entry (End.twist d.vertices) t ≠ entry (End.twist d.vertices) s :=
        fun h => hts (entry_injOn hd _ ht hsm h)
      simp only [Function.comp_apply, if_neg hts, if_neg hne]

theorem ParityEq.switch (flip : σ → σ) {a b : Diagram σ} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (h : ParityEq a b) (ε : End) :
    ParityEq (a.switch flip ε) (b.switch flip ε) := by
  obtain ⟨a1, a2, a3⟩ := counts_switch flip ε a
  obtain ⟨b1, b2, b3⟩ := counts_switch flip ε b
  refine ⟨by rw [a1, b1, h.1], by rw [a2, b2, h.2.1], by rw [a3, b3, h.2.2.1], ?_⟩
  rw [edgeParities_switch flip ε ha.nodup_starts, edgeParities_switch flip ε hb.nodup_starts]
  unfold switchEntries
  rw [← h.find?_at ha ε]
  cases a.edgeParities.find? (fun e => decide (e.1 = ε ∨ e.2.2 = ε)) with
  | none => exact h.2.2.2
  | some e => exact h.2.2.2.map _



theorem delete_of_none {ε : End} {d : Diagram σ} (h : d.strandAt ε = none) :
    Diagram.delete ε d = d := by
  unfold Diagram.delete
  rw [h]

theorem delete_of_tangle {ε : End} {d : Diagram σ} {i j : ℕ} {w : List Mark}
    (h : d.strandAt ε = some (End.tangle i, w, End.tangle j)) :
    Diagram.delete ε d = if i < d.ends ∧ j < d.ends ∧ i ≠ j then
      ((removeChords (w.filterMap Mark.chord)
        (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j)))).mapEnds
          (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2)
      else d := by
  unfold Diagram.delete
  rw [h]

theorem delete_of_not_tangle {ε : End} {d : Diagram σ} {s : Strand}
    (h : d.strandAt ε = some s) (hs : ∀ i j, ¬(s.1 = End.tangle i ∧ s.2.2 = End.tangle j)) :
    Diagram.delete ε d = d := by
  unfold Diagram.delete
  rw [h]
  obtain ⟨(i | x), w, (j | y)⟩ := s
  · exact absurd ⟨rfl, rfl⟩ (hs i j)
  · rfl
  · rfl
  · rfl

theorem edgeParities_setEnds (d : Diagram σ) (n : ℕ) :
    (d.setEnds n).edgeParities = d.edgeParities := rfl

theorem edgeParities_setStrands (d : Diagram σ) (L : List Strand) :
    (d.setStrands L).edgeParities = edgeParitiesOf (End.twist d.vertices) L := rfl

theorem edgeParities_eq_map (d : Diagram σ) :
    d.edgeParities = d.strands.map (entry (End.twist d.vertices)) := rfl

/-- The edges with parities after a long strand is deleted. -/
theorem edgeParities_deleted {d : Diagram σ} (hd : d.starts.Nodup) {s : Strand}
    (hsm : s ∈ d.strands) (cs : List ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (((removeChords cs (d.setStrands (d.strands.erase s))).mapEnds
      (End.map f id id)).setEnds n).edgeParities =
      (d.edgeParities.erase (entry (End.twist d.vertices) s)).map
        fun e => (End.map f id id e.1, e.2.1, End.map f id id e.2.2) := by
  rw [edgeParities_setEnds, edgeParities_mapEnds, (wenSame_removeChords _ _).edgeParities_eq,
    edgeParities_setStrands, edgeParities_eq_map, edgeParitiesOf_eq_map,
    map_erase_of_forall fun b hb h => entry_injOn hd _ hb hsm h]

theorem counts_deleted (d : Diagram σ) (L : List Strand) (cs : List ℕ) (f : End → End) (n : ℕ) :
    (((removeChords cs (d.setStrands L)).mapEnds f).setEnds n).ends = n ∧
      (((removeChords cs (d.setStrands L)).mapEnds f).setEnds n).vertices = d.vertices ∧
      (((removeChords cs (d.setStrands L)).mapEnds f).setEnds n).caps = d.caps :=
  ⟨rfl, rfl, rfl⟩

theorem ParityEq.delete {a b : Diagram σ} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (h : ParityEq a b) (ε : End) : ParityEq (Diagram.delete ε a) (Diagram.delete ε b) := by
  have hf := h.find?_at ha ε
  rw [find?_edgeParities_at, find?_edgeParities_at] at hf
  rcases hsa : a.strandAt ε with _ | s
  · rw [hsa] at hf
    rcases hsb : b.strandAt ε with _ | t
    · rw [delete_of_none hsa, delete_of_none hsb]
      exact h
    · rw [hsb] at hf
      cases hf
  · rw [hsa] at hf
    rcases hsb : b.strandAt ε with _ | t
    · rw [hsb] at hf
      cases hf
    · rw [hsb] at hf
      have hst : entry (End.twist a.vertices) s = entry (End.twist b.vertices) t :=
        Option.some.inj hf
      have h1 : s.1 = t.1 := (congrArg Prod.fst hst : (entry _ s).1 = (entry _ t).1)
      have h2 : s.2.2 = t.2.2 :=
        (congrArg (fun e : End × Bool × End => e.2.2) hst : (entry _ s).2.2 = (entry _ t).2.2)
      by_cases hc : ∃ i j, s.1 = End.tangle i ∧ s.2.2 = End.tangle j
      · obtain ⟨i, j, hi, hj⟩ := hc
        obtain ⟨s1, w, s2⟩ := s
        obtain ⟨t1, w', t2⟩ := t
        simp only at hi hj h1 h2
        subst hi hj
        subst h1 h2
        have hsm : (End.tangle i, w, End.tangle j) ∈ a.strands := List.mem_of_find?_eq_some hsa
        have htm : (End.tangle i, w', End.tangle j) ∈ b.strands := List.mem_of_find?_eq_some hsb
        rw [delete_of_tangle hsa, delete_of_tangle hsb, ← h.1]
        split_ifs
        · obtain ⟨a1, a2, a3⟩ := counts_deleted a (a.strands.erase (End.tangle i, w, End.tangle j))
            (w.filterMap Mark.chord) (End.map (shiftDown [i, j]) id id) (a.ends - 2)
          obtain ⟨b1, b2, b3⟩ := counts_deleted b (b.strands.erase (End.tangle i, w', End.tangle j))
            (w'.filterMap Mark.chord) (End.map (shiftDown [i, j]) id id) (a.ends - 2)
          refine ⟨a1.trans b1.symm, ?_, ?_, ?_⟩
          · rw [a2, b2]
            exact h.2.1
          · rw [a3, b3]
            exact h.2.2.1
          rw [edgeParities_deleted ha.nodup_starts hsm, edgeParities_deleted hb.nodup_starts htm,
            hst]
          exact (h.2.2.2.erase _).map _
        · exact h
      · have hc' : ∀ i j, ¬(t.1 = End.tangle i ∧ t.2.2 = End.tangle j) :=
          fun i j hij => hc ⟨i, j, h1.trans hij.1, h2.trans hij.2⟩
        rw [delete_of_not_tangle hsa fun i j hij => hc ⟨i, j, hij⟩, delete_of_not_tangle hsb hc']
        exact h


/-! ### Joining edges at several ends -/

theorem map_fst_edgeParitiesOf (tw : End → Bool) (L : List Strand) :
    ((edgeParitiesOf tw L).map fun e => e.1) = L.map fun s => s.1 := by
  unfold edgeParitiesOf
  rw [List.map_map]
  rfl

theorem map_snd_edgeParitiesOf (tw : End → Bool) (L : List Strand) :
    ((edgeParitiesOf tw L).map fun e => e.2.2) = L.map fun s => s.2.2 := by
  unfold edgeParitiesOf
  rw [List.map_map]
  rfl

theorem nodup_foldr_fuse (εs : List End) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) :
    (εs.foldr fuse d).starts.Nodup ∧ (εs.foldr fuse d).stops.Nodup := by
  induction εs with
  | nil => exact ⟨hs, ht⟩
  | cons ε εs ih => exact nodup_fuse ih.1 ih.2

theorem counts_foldr_fuse (εs : List End) (d : Diagram σ) :
    (εs.foldr fuse d).ends = d.ends ∧ (εs.foldr fuse d).vertices = d.vertices ∧
      (εs.foldr fuse d).caps = d.caps := by
  induction εs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons ε εs ih =>
    rw [List.foldr_cons, ends_fuse, vertices_fuse, caps_fuse]
    exact ih

/-- The reduced wen parities of the edges after edges are joined at several ends, none of
which is a cap. -/
theorem edgeParitiesOf_foldr_fuse (tw : End → Bool) (εs : List End)
    (hε : ∀ ε ∈ εs, ε.isCap = false) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) :
    edgeParitiesOf tw (εs.foldr fuse d).strands =
      εs.foldr fuseEntries (edgeParitiesOf tw d.strands) := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    rw [List.foldr_cons, List.foldr_cons,
      edgeParitiesOf_fuse tw (hε ε List.mem_cons_self) (nodup_foldr_fuse εs hs ht).1,
      ih fun e he => hε e (List.mem_cons_of_mem _ he)]

/-- Joining edges at several ends is compatible with permutations of the list of edges. -/
theorem foldr_fuseEntries_perm (tw : End → Bool) (εs : List End)
    (hε : ∀ ε ∈ εs, ε.isCap = false) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) {es' : List (End × Bool × End)}
    (h : (edgeParitiesOf tw d.strands).Perm es') :
    (εs.foldr fuseEntries (edgeParitiesOf tw d.strands)).Perm (εs.foldr fuseEntries es') := by
  induction εs with
  | nil => exact h
  | cons ε εs ih =>
    rw [List.foldr_cons, List.foldr_cons]
    have hn := nodup_foldr_fuse εs hs ht
    have he := edgeParitiesOf_foldr_fuse tw εs (fun e he => hε e (List.mem_cons_of_mem _ he))
      hs ht
    refine fuseEntries_perm (ih fun e he => hε e (List.mem_cons_of_mem _ he)) ?_ ?_
    · rw [← he, map_fst_edgeParitiesOf]
      exact hn.1
    · rw [← he, map_snd_edgeParitiesOf]
      exact hn.2

/-- The starts and the stops of the edges after the edges are joined at several ends, at each
of which an edge starts and an edge stops. -/
theorem mem_foldr_fuse {εs : List End} (hn : εs.Nodup) {d : Diagram σ} (hs : d.starts.Nodup)
    (ht : d.stops.Nodup) (hm : ∀ ε ∈ εs, ε ∈ d.starts ∧ ε ∈ d.stops) (e : End) :
    (e ∈ (εs.foldr fuse d).starts ↔ e ∈ d.starts ∧ e ∉ εs) ∧
      (e ∈ (εs.foldr fuse d).stops ↔ e ∈ d.stops ∧ e ∉ εs) := by
  induction εs generalizing e with
  | nil => simp
  | cons ε εs ih =>
    have hn' := List.nodup_cons.1 hn
    have ih' := ih hn'.2 fun x hx => hm x (List.mem_cons_of_mem _ hx)
    have hnd := nodup_foldr_fuse εs hs ht
    have h1 : ε ∈ (εs.foldr fuse d).stops :=
      (ih' ε).2.2 ⟨(hm ε List.mem_cons_self).2, hn'.1⟩
    have h2 : ε ∈ (εs.foldr fuse d).starts :=
      (ih' ε).1.2 ⟨(hm ε List.mem_cons_self).1, hn'.1⟩
    have hf := mem_fuse hnd.1 hnd.2 h1 h2 e
    rw [List.foldr_cons, hf.1, hf.2, (ih' e).1, (ih' e).2, List.mem_cons, not_or]
    exact ⟨⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩,
      ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩⟩

theorem edgeParities_setVertices_mapEnds (d : Diagram σ) (f : End → End) (vs : List Bool) :
    ((d.mapEnds f).setVertices vs).edgeParities =
      edgeParitiesOf (End.twist vs) (d.strands.map fun s => (f s.1, s.2.1, f s.2.2)) := rfl

theorem counts_setVertices_mapEnds (d : Diagram σ) (f : End → End) (vs : List Bool) :
    ((d.mapEnds f).setVertices vs).ends = d.ends ∧
      ((d.mapEnds f).setVertices vs).vertices = vs ∧
      ((d.mapEnds f).setVertices vs).caps = d.caps :=
  ⟨rfl, rfl, rfl⟩

/-- The edges with parities of a diagram in which edges are joined at several ends and the ends
are then renamed, the twisted ends being renamed accordingly. -/
theorem edgeParities_fused {X : Diagram σ} (hs : X.starts.Nodup) (ht : X.stops.Nodup)
    {εs : List End} (hn : εs.Nodup) (hε : ∀ ε ∈ εs, ε.isCap = false)
    (hm : ∀ ε ∈ εs, ε ∈ X.starts ∧ ε ∈ X.stops) (f : End → End)
    (hc : ∀ e, (f e).isCap = e.isCap) (tw : End → Bool) (vs : List Bool)
    (htw : ∀ e, (e ∈ X.starts ∨ e ∈ X.stops) → e ∉ εs → End.twist vs (f e) = tw e) :
    (((εs.foldr fuse X).mapEnds f).setVertices vs).edgeParities =
      (εs.foldr fuseEntries (edgeParitiesOf tw X.strands)).map
        fun e => (f e.1, e.2.1, f e.2.2) := by
  rw [edgeParities_setVertices_mapEnds, edgeParitiesOf_map_ends tw (End.twist vs) f _ hc,
    edgeParitiesOf_foldr_fuse tw εs hε hs ht]
  intro s hsm
  have h1 : s.1 ∈ (εs.foldr fuse X).starts := List.mem_map.2 ⟨s, hsm, rfl⟩
  have h2 : s.2.2 ∈ (εs.foldr fuse X).stops := List.mem_map.2 ⟨s, hsm, rfl⟩
  rw [(mem_foldr_fuse hn hs ht hm _).1] at h1
  rw [(mem_foldr_fuse hn hs ht hm _).2] at h2
  exact ⟨htw _ (Or.inl h1.1) h1.2, htw _ (Or.inr h2.1) h2.2⟩

/-- The starts and the stops of the edges when one edge is removed. -/
theorem mem_erase_ends {d : Diagram σ} (hd : d.HasSkeleton) {s : Strand} (hs : s ∈ d.strands)
    (e : End) :
    (e ∈ (d.strands.erase s).map (fun t => t.1) ↔ e ∈ d.starts ∧ e ≠ s.1) ∧
      (e ∈ (d.strands.erase s).map (fun t => t.2.2) ↔ e ∈ d.stops ∧ e ≠ s.2.2) := by
  have hc := count_erase_strand hs e
  have n1 := hd.nodup_starts
  have n2 := hd.nodup_stops
  rw [List.nodup_iff_count_le_one] at n1 n2
  have a := n1 e
  have b := n2 e
  unfold starts at a
  unfold stops at b
  unfold starts stops
  simp only [← List.count_pos_iff]
  constructor
  · by_cases he : e = s.1
    · simp only [he, if_true, ne_eq, not_true_eq_false, and_false, iff_false] at hc ⊢
      have a' := n1 s.1
      unfold starts at a'
      omega
    · simp only [he, if_false, ne_eq, not_false_eq_true, and_true] at hc ⊢
      omega
  · by_cases he : e = s.2.2
    · simp only [he, if_true, ne_eq, not_true_eq_false, and_false, iff_false] at hc ⊢
      have b' := n2 s.2.2
      unfold stops at b'
      omega
    · simp only [he, if_false, ne_eq, not_false_eq_true, and_true] at hc ⊢
      omega

/-- The starts and the stops of the edges when one edge is replaced by two. -/
theorem mem_replace {d : Diagram σ} (hd : d.HasSkeleton) {s : Strand} (hs : s ∈ d.strands)
    (c1 c2 : Strand) (e : End) :
    (e ∈ (c1 :: c2 :: d.strands.erase s).map (fun t => t.1) ↔
        e = c1.1 ∨ e = c2.1 ∨ (e ∈ d.starts ∧ e ≠ s.1)) ∧
      (e ∈ (c1 :: c2 :: d.strands.erase s).map (fun t => t.2.2) ↔
        e = c1.2.2 ∨ e = c2.2.2 ∨ (e ∈ d.stops ∧ e ≠ s.2.2)) := by
  have hc := count_erase_strand hs e
  have n1 := hd.nodup_starts
  have n2 := hd.nodup_stops
  rw [List.nodup_iff_count_le_one] at n1 n2
  have a := n1 e
  have b := n2 e
  unfold starts at a
  unfold stops at b
  simp only [List.map_cons, List.mem_cons]
  unfold starts stops
  simp only [← List.count_pos_iff]
  constructor
  · refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    by_cases he : e = s.1
    · simp only [he, if_true, ne_eq, not_true_eq_false, and_false, iff_false] at hc ⊢
      have a' := n1 s.1
      unfold starts at a'
      omega
    · simp only [he, if_false, ne_eq, not_false_eq_true, and_true] at hc ⊢
      omega
  · refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    by_cases he : e = s.2.2
    · simp only [he, if_true, ne_eq, not_true_eq_false, and_false, iff_false] at hc ⊢
      have b' := n2 s.2.2
      unfold stops at b'
      omega
    · simp only [he, if_false, ne_eq, not_false_eq_true, and_true] at hc ⊢
      omega


/-! ### Unzipping an edge between two vertices -/

theorem edgeParity_leg (vs : List Bool) (v v' : ℕ) (l l' k k' : Leg) {n m : ℕ}
    (h : n % 2 = m % 2) :
    edgeParity (End.twist vs) (End.leg v l) n (End.leg v' l') =
      edgeParity (End.twist vs) (End.leg v k) m (End.leg v' k') :=
  calc edgeParity (End.twist vs) (End.leg v l) n (End.leg v' l')
      = edgeParity (End.twist vs) (End.leg v l) (n % 2) (End.leg v' l') :=
        (edgeParity_mod _ _ _ _).symm
    _ = edgeParity (End.twist vs) (End.leg v l) (m % 2) (End.leg v' l') := by rw [h]
    _ = edgeParity (End.twist vs) (End.leg v l) m (End.leg v' l') := edgeParity_mod _ _ _ _
    _ = edgeParity (End.twist vs) (End.leg v k) m (End.leg v' k') := rfl

theorem edgeParity_leg_eq_true (vs : List Bool) (v v' : ℕ) (l l' : Leg) (n : ℕ) :
    edgeParity (End.twist vs) (End.leg v l) n (End.leg v' l') = true ↔
      ((vs.getD v true = vs.getD v' true) ↔ n % 2 = 1) := by
  change ((!(false || false)) &&
    (decide (n % 2 = 1) != ((!vs.getD v true) != (!vs.getD v' true)))) = true ↔ _
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases vs.getD v true <;>
    cases vs.getD v' true <;> simp [h]

/-- The twisted ends after two vertices are removed and the others renumbered. -/
theorem twist_shift_pair (vs : List Bool) {v v' : ℕ} (hvv : v ≠ v') {e : End}
    (he : ∀ l, e ≠ End.leg v l) (he' : ∀ l, e ≠ End.leg v' l) :
    End.twist ((vs.eraseIdx (max v v')).eraseIdx (min v v'))
      (End.map id (shiftDown [v, v']) id e) = End.twist vs e := by
  rcases e with i | ⟨u, l⟩ | c
  · rfl
  · have hu : u ≠ v := fun h => he l (by rw [h]; rfl)
    have hu' : u ≠ v' := fun h => he' l (by rw [h]; rfl)
    change (!((vs.eraseIdx (max v v')).eraseIdx (min v v')).getD (shiftDown [v, v'] u) true) =
      !vs.getD u true
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, shiftDown_pair]
    congr 1
    simp only [List.getElem?_eraseIdx]
    rcases Nat.lt_or_gt_of_ne hvv with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      split_ifs <;> first | omega | rfl | (congr 1; omega)
    · rw [min_eq_right h.le, max_eq_left h.le]
      split_ifs <;> first | omega | rfl | (congr 1; omega)
  · rfl

/-- Unzipping the edge from the stem of the vertex `v` to the stem of the vertex `v'`, on a
list of edges with parities: the counterpart of `WFoamB.Diagram.edgeUnzipWith`. -/
def unzipEntries (v v' : ℕ) (es : List (End × Bool × End)) : List (End × Bool × End) :=
  match es.find? (fun e => decide (e.1 = End.leg v 0)) with
  | none => es
  | some s =>
    (List.foldr fuseEntries ((End.leg v 1, s.2.1, End.leg v' 1) ::
        (End.leg v 2, s.2.1, End.leg v' 2) :: es.erase s)
      [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]).map fun e =>
      (End.map id (shiftDown [v, v']) id e.1, e.2.1, End.map id (shiftDown [v, v']) id e.2.2)

theorem edgeUnzipWith_of {d : Diagram σ} {v v' : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (wi wo : List Mark) :
    edgeUnzipWith v v' wi wo d =
      ((List.foldr fuse (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
          (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s))
        [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]).mapEnds
          (End.map id (shiftDown [v, v']) id)).setVertices
        ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')) := by
  unfold edgeUnzipWith
  rw [hs]
  rfl

/-- The edges with parities of a diagram in which an edge between two vertices is unzipped,
and their independence of the order of the edges. -/
theorem edgeUnzipWith_spec {d : Diagram σ} (hd : d.HasSkeleton) {v v' : ℕ} {w : List Mark}
    (hvv : v ≠ v') (ho1 : d.isOut (End.leg v 1) = true) (ho2 : d.isOut (End.leg v 2) = true)
    (hf1 : (d.strandFrom (End.leg v' 1)).isSome) (hf2 : (d.strandFrom (End.leg v' 2)).isSome)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    {wi wo : List Mark} (hwi : wenCount wi % 2 = wenCount w % 2)
    (hwo : wenCount wo % 2 = wenCount w % 2) :
    (edgeUnzipWith v v' wi wo d).edgeParities = unzipEntries v v' d.edgeParities ∧
      ∀ es', d.edgeParities.Perm es' →
        (unzipEntries v v' d.edgeParities).Perm (unzipEntries v v' es') := by
  have hvv' : v' ≠ v := Ne.symm hvv
  have hsm : (End.leg v 0, w, End.leg v' 0) ∈ d.strands := List.mem_of_find?_eq_some hs
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m3 : End.leg v' 1 ∈ d.starts := strandFrom_isSome_iff.1 hf1
  have m4 : End.leg v' 2 ∈ d.starts := strandFrom_isSome_iff.1 hf2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have m6 : End.leg v' 0 ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have k1 : End.leg v 1 ∉ d.starts := fun h => hd.not_mem_stops h m1
  have k2 : End.leg v 2 ∉ d.starts := fun h => hd.not_mem_stops h m2
  have k3 : End.leg v' 1 ∉ d.stops := hd.not_mem_stops m3
  have k4 : End.leg v' 2 ∉ d.stops := hd.not_mem_stops m4
  have k5 : End.leg v 0 ∉ d.stops := hd.not_mem_stops m5
  have k6 : End.leg v' 0 ∉ d.starts := fun h => hd.not_mem_stops h m6
  have hS : ∀ e, e ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts ↔
      e = End.leg v 1 ∨ e = End.leg v 2 ∨ (e ∈ d.starts ∧ e ≠ End.leg v 0) :=
    fun e => (mem_replace hd hsm _ _ e).1
  have hT : ∀ e, e ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops ↔
      e = End.leg v' 1 ∨ e = End.leg v' 2 ∨ (e ∈ d.stops ∧ e ≠ End.leg v' 0) :=
    fun e => (mem_replace hd hsm _ _ e).2
  have nS : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts.Nodup := by
    change (End.leg v 1 :: End.leg v 2 ::
      (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map (fun t => t.1)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k2 ((List.erase_sublist.map _).subset h),
      hd.nodup_starts.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact absurd (leg_inj.1 h).2 (by decide)
    · exact k1 ((List.erase_sublist.map _).subset h)
  have nT : (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops.Nodup := by
    change (End.leg v' 1 :: End.leg v' 2 ::
      (d.strands.erase (End.leg v 0, w, End.leg v' 0)).map (fun t => t.2.2)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k4 ((List.erase_sublist.map _).subset h),
      hd.nodup_stops.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact absurd (leg_inj.1 h).2 (by decide)
    · exact k3 ((List.erase_sublist.map _).subset h)
  have hn : [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1].Nodup := by
    simp [leg_inj, hvv, hvv']
  have hε : ∀ ε ∈ [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1],
      ε.isCap = false := by
    intro ε h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  have hm : ∀ ε ∈ [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1],
      ε ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts ∧
      ε ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops := by
    intro ε h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [hS, hT]
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr ⟨m4, fun h => hvv' (leg_inj.1 h).1⟩), Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨m2, fun h => hvv (leg_inj.1 h).1⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨m3, fun h => hvv' (leg_inj.1 h).1⟩), Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨m1, fun h => hvv (leg_inj.1 h).1⟩)⟩
  have htw : ∀ e, (e ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).starts ∨
      e ∈ (d.setStrands ((End.leg v 1, wi, End.leg v' 1) ::
        (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase (End.leg v 0, w, End.leg v' 0))).stops) →
      e ∉ [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1] →
      End.twist ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))
        (End.map id (shiftDown [v, v']) id e) = End.twist d.vertices e := by
    intro e he hne
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hne
    rw [hS, hT] at he
    refine twist_shift_pair _ hvv (fun l h => ?_) (fun l h => ?_)
    · subst h
      fin_cases l
      · simp [leg_inj, hvv, k5] at he
      · exact hne.2.2.2 rfl
      · exact hne.2.1 rfl
    · subst h
      fin_cases l
      · simp [leg_inj, hvv', k6] at he
      · exact hne.2.2.1 rfl
      · exact hne.1 rfl
  have hE := edgeParities_fused nS nT hn hε hm (End.map id (shiftDown [v, v']) id)
    (End.isCap_map _ _ _) (End.twist d.vertices)
    ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')) htw
  have hX1 : edgeParitiesOf (End.twist d.vertices)
      (d.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
        d.strands.erase (End.leg v 0, w, End.leg v' 0))).strands =
      (End.leg v 1, (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)).2.1,
          End.leg v' 1) ::
        (End.leg v 2, (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)).2.1,
          End.leg v' 2) ::
        d.edgeParities.erase (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)) := by
    change edgeParitiesOf (End.twist d.vertices) ((End.leg v 1, wi, End.leg v' 1) ::
      (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase (End.leg v 0, w, End.leg v' 0)) = _
    rw [edgeParitiesOf_eq_map, List.map_cons, List.map_cons, edgeParities_eq_map,
      map_erase_of_forall fun b hb h => entry_injOn hd.nodup_starts _ hb hsm h]
    have e1 : entry (End.twist d.vertices) (End.leg v 1, wi, End.leg v' 1) =
        (End.leg v 1, (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)).2.1,
          End.leg v' 1) := by
      change (End.leg v 1, edgeParity _ (End.leg v 1) (wenCount wi) (End.leg v' 1),
        End.leg v' 1) = (End.leg v 1, edgeParity _ (End.leg v 0) (wenCount w) (End.leg v' 0),
        End.leg v' 1)
      rw [edgeParity_leg d.vertices v v' 1 1 0 0 hwi]
    have e2 : entry (End.twist d.vertices) (End.leg v 2, wo, End.leg v' 2) =
        (End.leg v 2, (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)).2.1,
          End.leg v' 2) := by
      change (End.leg v 2, edgeParity _ (End.leg v 2) (wenCount wo) (End.leg v' 2),
        End.leg v' 2) = (End.leg v 2, edgeParity _ (End.leg v 0) (wenCount w) (End.leg v' 0),
        End.leg v' 2)
      rw [edgeParity_leg d.vertices v v' 2 2 0 0 hwo]
    rw [e1, e2]
  have hfind : d.edgeParities.find? (fun e => decide (e.1 = End.leg v 0)) =
      some (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)) := by
    rw [find?_edgeParities_start, hs]
    rfl
  constructor
  · rw [edgeUnzipWith_of hs, hE, hX1]
    unfold unzipEntries
    rw [hfind]
  · intro es' hp
    have hfind' : es'.find? (fun e => decide (e.1 = End.leg v 0)) =
        some (entry (End.twist d.vertices) (End.leg v 0, w, End.leg v' 0)) := by
      rw [← find?_eq_of_perm hp fun _ hx _ hy px py => hd.entry_unique hx hy
        (Or.inl (of_decide_eq_true px)) (Or.inl (of_decide_eq_true py)), hfind]
    unfold unzipEntries
    rw [hfind, hfind']
    refine List.Perm.map _ ?_
    rw [← hX1]
    exact foldr_fuseEntries_perm _ _ hε nS nT (by
      rw [hX1]
      exact ((hp.erase _).cons _).cons _)


/-! ### Unzipping a capped edge -/

theorem edgeParity_cap (tw : End → Bool) (a : End) (n c : ℕ) :
    edgeParity tw a n (End.cap c) = false := by
  unfold edgeParity
  have h : (End.cap c).isCap = true := rfl
  rw [h]
  simp

theorem cap_caps_not_mem_skeletonEnds (d : Diagram σ) : End.cap d.caps ∉ d.skeletonEnds := by
  unfold skeletonEnds
  intro h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact Sum.inl_ne_inr hi
    · obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with hu | hu | hu <;> exact leg_ne_cap _ _ _ hu.symm
  · obtain ⟨k, hk, hk'⟩ := List.mem_map.1 h
    have : k = d.caps := Sum.inr.inj (Sum.inr.inj hk')
    rw [this] at hk
    exact absurd (List.mem_range.1 hk) (lt_irrefl _)

/-- The twisted ends after a vertex is removed and the others renumbered. -/
theorem twist_shift_single (vs : List Bool) {v : ℕ} {e : End} (he : ∀ l, e ≠ End.leg v l) :
    End.twist (vs.eraseIdx v) (End.map id (shiftDown [v]) id e) = End.twist vs e := by
  rcases e with i | ⟨u, l⟩ | c
  · rfl
  · have hu : u ≠ v := fun h => he l (by rw [h]; rfl)
    change (!(vs.eraseIdx v).getD (shiftDown [v] u) true) = !vs.getD u true
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, shiftDown_single]
    congr 1
    simp only [List.getElem?_eraseIdx]
    split_ifs <;> first | omega | rfl | (congr 1; omega)
  · rfl

/-- Unzipping the capped edge from the stem of the vertex `v` to the cap `c`, the new cap being
numbered `k`, on a list of edges with parities: the counterpart of
`WFoamB.Diagram.discUnzipWith`. -/
def discUnzipEntries (v c k : ℕ) (es : List (End × Bool × End)) : List (End × Bool × End) :=
  match es.find? (fun e => decide (e.1 = End.leg v 0)) with
  | none => es
  | some s =>
    (List.foldr fuseEntries ((End.leg v 1, false, End.cap c) ::
        (End.leg v 2, false, End.cap k) :: es.erase s) [End.leg v 2, End.leg v 1]).map fun e =>
      (End.map id (shiftDown [v]) id e.1, e.2.1, End.map id (shiftDown [v]) id e.2.2)

theorem discUnzipWith_of {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (c : ℕ) (wi wo : List Mark) :
    discUnzipWith v c wi wo d =
      ((List.foldr fuse (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
          (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase s) d.loops d.chords)
        [End.leg v 2, End.leg v 1]).mapEnds (End.map id (shiftDown [v]) id)).setVertices
        (d.vertices.eraseIdx v) := by
  unfold discUnzipWith
  rw [hs]
  rfl

/-- The edges with parities of a diagram in which a capped edge is unzipped, and their
independence of the order of the edges. -/
theorem discUnzipWith_spec {d : Diagram σ} (hd : d.HasSkeleton) {v c : ℕ} {w : List Mark}
    (ho1 : d.isOut (End.leg v 1) = true) (ho2 : d.isOut (End.leg v 2) = true)
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (wi wo : List Mark) :
    (discUnzipWith v c wi wo d).edgeParities = discUnzipEntries v c d.caps d.edgeParities ∧
      ∀ es', d.edgeParities.Perm es' →
        (discUnzipEntries v c d.caps d.edgeParities).Perm (discUnzipEntries v c d.caps es') := by
  have hsm : (End.leg v 0, w, End.cap c) ∈ d.strands := List.mem_of_find?_eq_some hs
  have m1 : End.leg v 1 ∈ d.stops := isOut_iff.1 ho1
  have m2 : End.leg v 2 ∈ d.stops := isOut_iff.1 ho2
  have m5 : End.leg v 0 ∈ d.starts := List.mem_map.2 ⟨_, hsm, rfl⟩
  have m6 : End.cap c ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
  have k1 : End.leg v 1 ∉ d.starts := fun h => hd.not_mem_stops h m1
  have k2 : End.leg v 2 ∉ d.starts := fun h => hd.not_mem_stops h m2
  have k5 : End.leg v 0 ∉ d.stops := hd.not_mem_stops m5
  have k7 : End.cap d.caps ∉ d.stops := fun h =>
    cap_caps_not_mem_skeletonEnds d (hd.mem_iff.1 (mem_strandEnds_of_mem_stops h))
  have hS : ∀ e, e ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).starts ↔
      e = End.leg v 1 ∨ e = End.leg v 2 ∨ (e ∈ d.starts ∧ e ≠ End.leg v 0) :=
    fun e => (mem_replace hd hsm _ _ e).1
  have hT : ∀ e, e ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).stops ↔
      e = End.cap c ∨ e = End.cap d.caps ∨ (e ∈ d.stops ∧ e ≠ End.cap c) :=
    fun e => (mem_replace hd hsm _ _ e).2
  have nS : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).starts.Nodup := by
    change (End.leg v 1 :: End.leg v 2 ::
      (d.strands.erase (End.leg v 0, w, End.cap c)).map (fun t => t.1)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k2 ((List.erase_sublist.map _).subset h),
      hd.nodup_starts.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact absurd (leg_inj.1 h).2 (by decide)
    · exact k1 ((List.erase_sublist.map _).subset h)
  have nT : (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).stops.Nodup := by
    change (End.cap c :: End.cap d.caps ::
      (d.strands.erase (End.leg v 0, w, End.cap c)).map (fun t => t.2.2)).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => k7 ((List.erase_sublist.map _).subset h),
      hd.nodup_stops.sublist (List.erase_sublist.map _)⟩
    rcases List.mem_cons.1 h with h | h
    · exact k7 (h ▸ m6)
    · exact ((mem_erase_ends hd hsm _).2.1 h).2 rfl
  have hn : [End.leg v 2, End.leg v 1].Nodup := by
    simp [leg_inj]
  have hε : ∀ ε ∈ [End.leg v 2, End.leg v 1], ε.isCap = false := by
    intro ε h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have hm : ∀ ε ∈ [End.leg v 2, End.leg v 1],
      ε ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).starts ∧
      ε ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).stops := by
    intro ε h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [hS, hT]
    rcases h with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨m2, leg_ne_cap _ _ _⟩)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨m1, leg_ne_cap _ _ _⟩)⟩
  have htw : ∀ e, (e ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).starts ∨
      e ∈ (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).stops) →
      e ∉ [End.leg v 2, End.leg v 1] →
      End.twist (d.vertices.eraseIdx v) (End.map id (shiftDown [v]) id e) =
        End.twist d.vertices e := by
    intro e he hne
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hne
    rw [hS, hT] at he
    refine twist_shift_single _ (fun l h => ?_)
    subst h
    fin_cases l
    · simp [leg_inj, leg_ne_cap, k5] at he
    · exact hne.2 rfl
    · exact hne.1 rfl
  have hE := edgeParities_fused nS nT hn hε hm (End.map id (shiftDown [v]) id)
    (End.isCap_map _ _ _) (End.twist d.vertices) (d.vertices.eraseIdx v) htw
  have hX1 : edgeParitiesOf (End.twist d.vertices)
      (mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
          d.loops d.chords).strands =
      (End.leg v 1, false, End.cap c) :: (End.leg v 2, false, End.cap d.caps) ::
        d.edgeParities.erase (entry (End.twist d.vertices) (End.leg v 0, w, End.cap c)) := by
    change edgeParitiesOf (End.twist d.vertices) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c)) = _
    rw [edgeParitiesOf_eq_map, List.map_cons, List.map_cons, edgeParities_eq_map,
      map_erase_of_forall fun b hb h => entry_injOn hd.nodup_starts _ hb hsm h]
    have e1 : entry (End.twist d.vertices) (End.leg v 1, wi, End.cap c) =
        (End.leg v 1, false, End.cap c) := by
      change (End.leg v 1, edgeParity _ (End.leg v 1) (wenCount wi) (End.cap c), End.cap c) = _
      rw [edgeParity_cap]
    have e2 : entry (End.twist d.vertices) (End.leg v 2, wo, End.cap d.caps) =
        (End.leg v 2, false, End.cap d.caps) := by
      change (End.leg v 2, edgeParity _ (End.leg v 2) (wenCount wo) (End.cap d.caps),
        End.cap d.caps) = _
      rw [edgeParity_cap]
    rw [e1, e2]
  have hfind : d.edgeParities.find? (fun e => decide (e.1 = End.leg v 0)) =
      some (entry (End.twist d.vertices) (End.leg v 0, w, End.cap c)) := by
    rw [find?_edgeParities_start, hs]
    rfl
  constructor
  · rw [discUnzipWith_of hs, hE, hX1]
    unfold discUnzipEntries
    rw [hfind]
  · intro es' hp
    have hfind' : es'.find? (fun e => decide (e.1 = End.leg v 0)) =
        some (entry (End.twist d.vertices) (End.leg v 0, w, End.cap c)) := by
      rw [← find?_eq_of_perm hp fun _ hx _ hy px py => hd.entry_unique hx hy
        (Or.inl (of_decide_eq_true px)) (Or.inl (of_decide_eq_true py)), hfind]
    unfold discUnzipEntries
    rw [hfind, hfind']
    refine List.Perm.map _ ?_
    rw [← hX1]
    exact foldr_fuseEntries_perm _ _ hε nS nT (by
      rw [hX1]
      exact ((hp.erase _).cons _).cons _)


theorem strandFrom_eq_some_of_mem {d : Diagram σ} (hn : d.starts.Nodup) {s : Strand}
    (hs : s ∈ d.strands) : d.strandFrom s.1 = some s := by
  unfold strandFrom
  cases h : d.strands.find? (fun t => decide (t.1 = s.1)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h s hs)
  | some t =>
    have ht := List.mem_of_find?_eq_some h
    have ht' : t.1 = s.1 := by simpa using List.find?_some h
    rw [List.inj_on_of_nodup_map hn ht hs ht']

theorem ParityEq.strandFrom_map {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b)
    (ε : End) : (a.strandFrom ε).map (entry (End.twist a.vertices)) =
      (b.strandFrom ε).map (entry (End.twist b.vertices)) := by
  rw [← find?_edgeParities_start, ← find?_edgeParities_start]
  exact h.find?_start ha ε

theorem ParityEq.strandInto_map {a b : Diagram σ} (ha : a.HasSkeleton) (h : ParityEq a b)
    (ε : End) : (a.strandInto ε).map (entry (End.twist a.vertices)) =
      (b.strandInto ε).map (entry (End.twist b.vertices)) := by
  rw [← find?_edgeParities_stop, ← find?_edgeParities_stop]
  exact h.find?_stop ha ε

/-- Whether an edge can be unzipped as an edge between two vertices, read off the edges with
parities: the reduced wen parity of the edge is odd. -/
theorem edgeUnzippable_iff {d : Diagram σ} (hd : d.starts.Nodup) (v v' : ℕ) :
    EdgeUnzippable v v' d ↔ v ≠ v' ∧ End.leg v 1 ∈ d.stops ∧ End.leg v 2 ∈ d.stops ∧
      End.leg v' 1 ∈ d.starts ∧ End.leg v' 2 ∈ d.starts ∧
      (End.leg v 0, true, End.leg v' 0) ∈ d.edgeParities := by
  unfold EdgeUnzippable
  rw [isOut_iff, isOut_iff, strandFrom_isSome_iff, strandFrom_isSome_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ⟨?_, ?_⟩))))
  · rintro ⟨w, hw, h⟩
    have hsm := List.mem_of_find?_eq_some hw
    rw [edgeParities_eq_map]
    refine List.mem_map.2 ⟨_, hsm, ?_⟩
    change (End.leg v 0, edgeParity _ (End.leg v 0) (wenCount w) (End.leg v' 0),
      End.leg v' 0) = _
    rw [(edgeParity_leg_eq_true d.vertices v v' 0 0 (wenCount w)).2 h]
  · intro h
    rw [edgeParities_eq_map] at h
    obtain ⟨⟨a, w, b⟩, hsm, he⟩ := List.mem_map.1 h
    have h1 : a = End.leg v 0 :=
      (congrArg Prod.fst he : (entry _ (a, w, b)).1 = _)
    have h2 : b = End.leg v' 0 :=
      (congrArg (fun e : End × Bool × End => e.2.2) he : (entry _ (a, w, b)).2.2 = _)
    subst h1 h2
    have hp : edgeParity (End.twist d.vertices) (End.leg v 0) (wenCount w) (End.leg v' 0) =
        true := (congrArg (fun e : End × Bool × End => e.2.1) he :
          (entry _ (End.leg v 0, w, End.leg v' 0)).2.1 = _)
    exact ⟨w, strandFrom_eq_some_of_mem hd hsm,
      (edgeParity_leg_eq_true d.vertices v v' 0 0 (wenCount w)).1 hp⟩

theorem ParityEq.edgeUnzippable_iff {a b : Diagram σ} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (h : ParityEq a b) (v v' : ℕ) :
    EdgeUnzippable v v' a ↔ EdgeUnzippable v v' b := by
  rw [Diagram.edgeUnzippable_iff ha.nodup_starts, Diagram.edgeUnzippable_iff hb.nodup_starts,
    h.stops_perm.mem_iff, h.stops_perm.mem_iff, h.starts_perm.mem_iff, h.starts_perm.mem_iff,
    h.2.2.2.mem_iff]

/-- Whether an edge can be unzipped as a capped edge, read off the edges with parities. -/
theorem discUnzippable_iff {d : Diagram σ} (hd : d.starts.Nodup) (v c : ℕ) :
    DiscUnzippable v c d ↔ End.leg v 1 ∈ d.stops ∧ End.leg v 2 ∈ d.stops ∧
      (End.leg v 0, false, End.cap c) ∈ d.edgeParities := by
  unfold DiscUnzippable
  rw [isOut_iff, isOut_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨w, hw⟩
    have hsm := List.mem_of_find?_eq_some hw
    rw [edgeParities_eq_map]
    refine List.mem_map.2 ⟨_, hsm, ?_⟩
    change (End.leg v 0, edgeParity _ (End.leg v 0) (wenCount w) (End.cap c), End.cap c) = _
    rw [edgeParity_cap]
  · intro h
    rw [edgeParities_eq_map] at h
    obtain ⟨⟨a, w, b⟩, hsm, he⟩ := List.mem_map.1 h
    have h1 : a = End.leg v 0 :=
      (congrArg Prod.fst he : (entry _ (a, w, b)).1 = _)
    have h2 : b = End.cap c :=
      (congrArg (fun e : End × Bool × End => e.2.2) he : (entry _ (a, w, b)).2.2 = _)
    subst h1 h2
    exact ⟨w, strandFrom_eq_some_of_mem hd hsm⟩

theorem ParityEq.discUnzippable_iff {a b : Diagram σ} (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (h : ParityEq a b) (v c : ℕ) :
    DiscUnzippable v c a ↔ DiscUnzippable v c b := by
  rw [Diagram.discUnzippable_iff ha.nodup_starts, Diagram.discUnzippable_iff hb.nodup_starts,
    h.stops_perm.mem_iff, h.stops_perm.mem_iff, h.2.2.2.mem_iff]

theorem counts_edgeUnzipWith {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) (wi wo : List Mark) :
    (edgeUnzipWith v v' wi wo d).ends = d.ends ∧
      (edgeUnzipWith v v' wi wo d).vertices =
        (d.vertices.eraseIdx (max v v')).eraseIdx (min v v') ∧
      (edgeUnzipWith v v' wi wo d).caps = d.caps := by
  rw [edgeUnzipWith_of hs]
  obtain ⟨h1, h2, h3⟩ := counts_setVertices_mapEnds (List.foldr fuse (d.setStrands
    ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) :: d.strands.erase s))
    [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1])
    (End.map id (shiftDown [v, v']) id) ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v'))
  obtain ⟨g1, -, g3⟩ := counts_foldr_fuse [End.leg v' 2, End.leg v 2, End.leg v' 1, End.leg v 1]
    (d.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
      d.strands.erase s))
  exact ⟨h1.trans g1, h2, h3.trans g3⟩

theorem counts_discUnzipWith {d : Diagram σ} {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (c : ℕ) (wi wo : List Mark) :
    (discUnzipWith v c wi wo d).ends = d.ends ∧
      (discUnzipWith v c wi wo d).vertices = d.vertices.eraseIdx v ∧
      (discUnzipWith v c wi wo d).caps = d.caps + 1 := by
  rw [discUnzipWith_of hs]
  obtain ⟨h1, h2, h3⟩ := counts_setVertices_mapEnds (List.foldr fuse (mk d.ends d.vertices
    (d.caps + 1) ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
      d.strands.erase s) d.loops d.chords) [End.leg v 2, End.leg v 1])
    (End.map id (shiftDown [v]) id) (d.vertices.eraseIdx v)
  obtain ⟨g1, -, g3⟩ := counts_foldr_fuse [End.leg v 2, End.leg v 1] (mk d.ends d.vertices
    (d.caps + 1) ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
      d.strands.erase s) d.loops d.chords)
  exact ⟨h1.trans g1, h2, h3.trans g3⟩

theorem counts_compact (d : Diagram σ) :
    (compact d).ends = d.ends ∧ (compact d).vertices = d.vertices ∧
      (compact d).caps = d.caps :=
  ⟨rfl, rfl, rfl⟩

end Diagram

end WFoamB
