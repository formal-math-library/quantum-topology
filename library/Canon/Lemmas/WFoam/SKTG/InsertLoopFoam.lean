import Canon.Lemmas.WFoam.SKTG.InsertClosing
import Canon.Lemmas.WFoam.SKTG.StickFoam
import Canon.Lemmas.WFoam.SKTG.UnionShape
import Canon.Lemmas.WFoam.SKTG.Graph
import Canon.Lemmas.WFoam.SKTG.OpenedFuse

/-!
# An insertion into a closed component with the closed components cut open

With the closed components cut open, an insertion into a closed component is an insertion at
the start of its pair, followed by a step at that pair: when the inserted piece has an edge
through it, the pair is moved behind the others, and otherwise its two edges are joined there.

## Main definitions

* `WFoamB.Diagram.pairPerm`, `WFoamB.Diagram.pairJoin`, `WFoamB.ChordRel.pairClosing`: the step
  at a pair.

## Main results

* `WFoamB.SKTG.toFoam_insertLoop`: the foam of an insertion into a closed component.
* `WFoamB.SKTG.exists_openLoops_insertLoop`: that insertion cut open.
-/

namespace WFoamB

open Diagram ChordRel SKTG
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- The new number of the end `j` when, of `L` pairs after `n₀` ends, the pair number `p` is
moved behind the others and `M` further pairs are moved in front of them. -/
def pairPerm (n₀ L p M j : ℕ) : ℕ :=
  if j < n₀ then j else if j < n₀ + 2 * p then j + 2 * M
  else if j < n₀ + 2 * p + 2 then j + 2 * M + 2 * (L - 1 - p)
  else if j < n₀ + 2 * L then j + 2 * M - 2 else j - 2 * L

/-- The end `q + 1` gets the name of the end `q`, unless an edge passes. -/
def pairJoin (q : ℕ) (direct : Bool) : End → End :=
  End.map (fun j => if direct = false ∧ j = q + 1 then q else j) id id

/-- An edge that runs through a piece with two ends, or two different edges at them. -/
theorem exists_through {b : Diagram σ} (hb : b.HasSkeleton) (hbe : b.ends = 2) {i : ℕ}
    (hi : i < 2) (h1 : b.isOut (End.tangle i) = false)
    (h2 : b.isOut (End.tangle (1 - i)) = true) :
    (∃ u R, b.strands.Perm ((End.tangle i, u, End.tangle (1 - i)) :: R) ∧
      ∀ t ∈ R, ∀ k, t.1 ≠ End.tangle k ∧ t.2.2 ≠ End.tangle k) ∨
    ∃ u u' e f R, b.strands.Perm ((End.tangle i, u, e) :: (f, u', End.tangle (1 - i)) :: R) ∧
      (∀ k, e ≠ End.tangle k ∧ f ≠ End.tangle k) ∧
      ∀ t ∈ R, ∀ k, t.1 ≠ End.tangle k ∧ t.2.2 ≠ End.tangle k := by
  have hn := HasSkeleton.nodup_strandEnds hb
  obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1
    (hb.symm.subset (mem_skeletonEnds_tangle (show i < b.ends by omega)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
  replace hse : s.1 = End.tangle i := hse.elim Eq.symm fun e => by
    rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, e.symm⟩)] at h1
    cases h1
  obtain ⟨t, ht, hte⟩ := List.mem_map.1 (isOut_iff.1 h2)
  have only : ∀ r ∈ b.strands, ∀ k, r.1 = End.tangle k ∨ r.2.2 = End.tangle k →
      (r = s ∧ k = i) ∨ (r = t ∧ k = 1 - i) := fun r hr k he => by
    have hk : k < 2 := hbe ▸ hb.lt_ends_of_mem hr he
    rcases (show k = i ∨ k = 1 - i by omega) with rfl | rfl
    · exact Or.inl ⟨eq_of_common_end hn hr hs he (Or.inl hse), rfl⟩
    · exact Or.inr ⟨eq_of_common_end hn hr ht he (Or.inr hte), rfl⟩
  have hL : b.strands.Nodup := List.Nodup.of_map _ (HasSkeleton.nodup_starts hb)
  have rest : ∀ {R}, b.strands.Perm R → s ∈ R → t ∈ R →
      ∀ r ∈ (R.erase s).erase t, ∀ k, r.1 ≠ End.tangle k ∧ r.2.2 ≠ End.tangle k :=
    fun {R} hp _ _ r hr k => by
      have hR : R.Nodup := hp.nodup_iff.1 hL
      have hr1 := ((hR.erase s).mem_erase_iff).1 hr
      have hr2 := hR.mem_erase_iff.1 hr1.2
      have key : ¬(r.1 = End.tangle k ∨ r.2.2 = End.tangle k) := fun he => by
        rcases only r (hp.symm.subset hr2.2) k he with ⟨e, -⟩ | ⟨e, -⟩
        · exact hr2.1 e
        · exact hr1.1 e
      exact not_or.1 key
  by_cases hst : s = t
  · subst t
    refine Or.inl ⟨s.2.1, b.strands.erase s, ?_, fun r hr k => ?_⟩
    · rw [← hse, ← hte]
      exact List.perm_cons_erase hs
    · exact rest (List.Perm.refl _) hs hs r
        ((List.mem_erase_of_ne (hL.mem_erase_iff.1 hr).1).2 hr) k
  · refine Or.inr ⟨s.2.1, t.2.1, s.2.2, t.1, (b.strands.erase s).erase t, ?_, fun k => ?_,
      rest (List.Perm.refl _) hs ht⟩
    · rw [← hse, ← hte]
      exact (List.perm_cons_erase hs).trans
        ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hst)).2 ht)).cons _)
    · refine ⟨fun he => ?_, fun he => ?_⟩
      · rcases only s hs k (Or.inr he) with ⟨-, rfl⟩ | ⟨e, -⟩
        · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, he⟩)] at h1
          cases h1
        · exact hst e
      · rcases only t ht k (Or.inl he) with ⟨e, -⟩ | ⟨-, rfl⟩
        · exact hst e.symm
        · exact HasSkeleton.not_mem_stops hb (List.mem_map.2 ⟨t, ht, he⟩) (isOut_iff.1 h2)

/-- A renaming that moves one end, and to a name that is not used, keeps names different. -/
theorem nodup_map_of_moves {l : List End} (hl : l.Nodup) {f : End → End} {a : End}
    (h : ∀ e ∈ l, f e ≠ e → e = a ∧ f e ∉ l) : (l.map f).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy e => ?_) hl
  by_cases hx' : f x = x <;> by_cases hy' : f y = y
  · rw [← hx', ← hy', e]
  · exact absurd (by rw [← e, hx']; exact hx) (h y hy hy').2
  · exact absurd (by rw [e, hy']; exact hy) (h x hx hx').2
  · rw [(h x hx hx').1, (h y hy hy').1]

/-- The shift of an end that is no tangle end does not see the number of ends. -/
theorem map_add_ends_eq {e : End} (he : ∀ k, e ≠ End.tangle k) (N N' v c : ℕ) :
    End.map (· + N) (· + v) (· + c) e = End.map (· + N') (· + v) (· + c) e := by
  rcases e with k | ⟨u, l⟩ | k
  · exact absurd rfl (he k)
  · rfl
  · rfl

/-- A renaming of the tangle ends fixes the edges between the ends that it fixes. -/
theorem map_strands_fix {f : End → End} {n₀ : ℕ} {l : List Strand}
    (hf : ∀ e, (∀ k, e ≠ End.tangle k) → f e = e) (hk : ∀ k < n₀, f (End.tangle k) = End.tangle k)
    (hl : ∀ s ∈ l, ∀ k, s.1 = End.tangle k ∨ s.2.2 = End.tangle k → k < n₀) :
    l.map (fun s => (f s.1, s.2.1, f s.2.2)) = l := by
  refine (List.map_congr_left fun s hs => ?_).trans (List.map_id' l)
  have key : ∀ e, e = s.1 ∨ e = s.2.2 → f e = e := fun e he => by
    by_cases h : ∃ k, e = End.tangle k
    · obtain ⟨k, rfl⟩ := h
      exact hk k (hl s hs k (he.imp Eq.symm Eq.symm))
    · exact hf e fun k e' => h ⟨k, e'⟩
  rw [key _ (Or.inl rfl), key _ (Or.inr rfl)]

/-- A renaming of the tangle ends keeps the other ends. -/
theorem map_tangles_eq_self (g : ℕ → ℕ) {e : End} (he : ∀ k, e ≠ End.tangle k) :
    End.map g id id e = e := by
  rcases e with k | ⟨u, l⟩ | k
  · exact absurd rfl (he k)
  · rfl
  · rfl

end Diagram

namespace ChordRel

/-- The closing step at the pair number `p` of `L` after `n₀` ends, with `M` pairs behind. -/
def pairClosing (n₀ L p M : ℕ) (vs : List Bool) (direct : Bool) : Closing :=
  ⟨if direct then [] else [End.tangle (n₀ + 2 * p)], End.map (pairPerm n₀ L p M) id id,
    n₀ + 2 * (L + M) - (if direct then 0 else 2), vs⟩

end ChordRel

namespace SKTG

variable {σ : Type}

/-- **The foam of an insertion into a closed component** is that insertion into the foam. -/
theorem toFoam_insertLoop {a b : Diagram σ} (ha : a.HasSkeleton) (hb : b.HasSkeleton) {k : ℕ}
    (hk : k < a.loops.length) (hins : Insertable b) :
    toFoam (insertLoop k a b) = insertLoop k (toFoam a) (toFoam b) := by
  have hout : ∀ j, (toFoam b).isOut (End.tangle j) = b.isOut (End.tangle j) := fun j => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, toFoam_eq_relabel]
    show End.tangle j ∈ ((b.mapEnds _).setVertices _).stops ↔ _
    rw [show ((b.mapEnds (flipEnd (foamType b))).setVertices
      ((List.range b.vertices.length).map (foamType b))).stops =
        b.stops.map (flipEnd (foamType b)) by
      simp [Diagram.stops, Diagram.mapEnds, setStrands, setVertices, Function.comp_def]]
    exact List.mem_map_of_injective (flipEnd_injective _) (a := End.tangle j)
  have hins' : Insertable (toFoam b) := ⟨hins.1, by rw [hout, hout]; exact hins.2⟩
  have hJ : (juxt a b).HasSkeleton := (hasSkeleton_juxt_iff_right ha b).2 hb
  obtain ⟨n1, n2⟩ := insertable_mem hb hJ hins
  unfold SKTG.insertLoop
  rw [show (toFoam a).loops = a.loops from rfl, List.getElem?_eq_getElem hk]
  simp only
  rw [if_pos hins, if_pos hins', hout, show (toFoam a).ends = a.ends from rfl]
  generalize (if b.isOut (End.tangle 0) = true then 1 else 0) = i at n1 n2 ⊢
  set X := End.tangle (a.ends + i)
  set Y := End.tangle (a.ends + (1 - i))
  set D := ((juxt a b).setStrands ((Y, a.loops[k], X) :: (juxt a b).strands)).setLoops
    ((juxt a b).loops.eraseIdx k) with hD
  have hDs : D.starts.Nodup := List.nodup_cons.2 ⟨n2, HasSkeleton.nodup_starts hJ⟩
  have hDt : D.stops.Nodup := List.nodup_cons.2 ⟨n1, HasSkeleton.nodup_stops hJ⟩
  have hT : foamType ((fuse Y (fuse X D)).setEnds a.ends) = foamType (juxt a b) := by
    funext v
    have hleg : ∀ l, (((fuse Y (fuse X D)).setEnds a.ends).strandFrom (End.leg v l)).isSome =
        ((juxt a b).strandFrom (End.leg v l)).isSome := fun l => by
      rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff]
      show End.leg v l ∈ (fuse Y (fuse X D)).starts ↔ _
      have hD0 : End.leg v l ∈ D.starts ↔ End.leg v l ∈ (juxt a b).starts :=
        List.mem_cons.trans (or_iff_right (Diagram.leg_ne_tangle v l _))
      have step : ∀ {d : Diagram σ}, d.starts.Nodup → d.stops.Nodup → ∀ k,
          (End.leg v l ∈ (fuse (End.tangle k) d).starts ↔ End.leg v l ∈ d.starts) :=
        fun {d} hs ht k => by
        by_cases h1 : End.tangle k ∈ d.stops
        · by_cases h2 : End.tangle k ∈ d.starts
          · exact (mem_fuse hs ht h1 h2 _).1.trans (and_iff_left (Diagram.leg_ne_tangle v l k))
          · rw [fuse_of_not_mem (Or.inr h2)]
        · rw [fuse_of_not_mem (Or.inl h1)]
      obtain ⟨hs, ht⟩ := nodup_fuse (ε := X) hDs hDt
      exact (step hs ht _).trans ((step hDs hDt _).trans hD0)
    unfold IsFoamOf.foamType
    rw [hleg, hleg]
    simp [hD, vertices_fuse, Diagram.setStrands, setLoops, setEnds]
  rw [toFoam_eq_relabel, hT, ← toFoam_juxt ha]
  have hT' : ∀ j, flipEnd (foamType (juxt a b)) (End.tangle j) = End.tangle j := fun _ => rfl
  have hvs : (fuse Y (fuse X D)).vertices = (juxt a b).vertices := by
    rw [vertices_fuse, vertices_fuse]
    rfl
  have hflip := foldr_fuse_flipEnd (foamType (juxt a b)) [Y, X] D
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, X, Y, hT'] at hflip
  show (((fuse Y (fuse X D)).setEnds a.ends).mapEnds _).setVertices
    ((List.range ((fuse Y (fuse X D)).vertices).length).map _) = _
  rw [hvs, show ∀ A : Diagram σ, (A.setEnds a.ends).mapEnds (flipEnd (foamType (juxt a b))) =
    (A.mapEnds (flipEnd (foamType (juxt a b)))).setEnds a.ends from fun _ => rfl, hflip]
  have hvs' := foldr_fuse_setVertices [Y, X]
    ((List.range (juxt a b).vertices.length).map (foamType (juxt a b)))
    (D.mapEnds (flipEnd (foamType (juxt a b))))
  simp only [List.foldr_cons, List.foldr_nil] at hvs'
  rw [show ∀ (A : Diagram σ) (n : ℕ) (vs : List Bool),
    (A.setEnds n).setVertices vs = (A.setVertices vs).setEnds n from fun _ _ _ => rfl, ← hvs']
  rfl

/-- The edges of a second diagram moved past `N` ends and past the vertices, caps and chords
of a first one. -/
def movedEdge (a : Diagram σ) (N : ℕ) (s : Strand) : Strand :=
  (End.map (· + N) (· + a.vertices.length) (· + a.caps) s.1,
    s.2.1.map (Mark.map (· + a.chords.length)),
    End.map (· + N) (· + a.vertices.length) (· + a.caps) s.2.2)

/-- A moved edge between ends that are no tangle ends does not see how far it moves. -/
theorem map_movedEdge {a : Diagram σ} {R : List Strand}
    (h : ∀ t ∈ R, ∀ k, t.1 ≠ End.tangle k ∧ t.2.2 ≠ End.tangle k) (N N' : ℕ) :
    R.map (movedEdge a N) = R.map (movedEdge a N') ∧
      ∀ s ∈ R.map (movedEdge a N), ∀ k, s.1 ≠ End.tangle k ∧ s.2.2 ≠ End.tangle k := by
  refine ⟨List.map_congr_left fun s hs => ?_, fun s hs k => ?_⟩
  · rw [movedEdge, movedEdge, map_add_ends_eq (fun k => (h s hs k).1) N N',
      map_add_ends_eq (fun k => (h s hs k).2) N N']
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    have key : ∀ e : End, (∀ k, e ≠ End.tangle k) →
        End.map (· + N) (· + a.vertices.length) (· + a.caps) e ≠ End.tangle k := by
      rintro (j | ⟨v, l⟩ | c) he e'
      · exact he j rfl
      · cases e'
      · cases e'
    exact ⟨key _ fun k => (h t ht k).1, key _ fun k => (h t ht k).2⟩

/-- A moved end that is no tangle end is none. -/
theorem moved_ne_tangle (a : Diagram σ) (N : ℕ) {e : End} (he : ∀ k, e ≠ End.tangle k) :
    ∀ k, End.map (· + N) (· + a.vertices.length) (· + a.caps) e ≠ End.tangle k := by
  rcases e with j | ⟨v, l⟩ | c
  · exact absurd rfl (he j)
  · exact fun k e' => by cases e'
  · exact fun k e' => by cases e'

/-- The first and the last end of a moved piece. -/
theorem moved_tangle (a : Diagram σ) (N j : ℕ) :
    End.map (· + N) (· + a.vertices.length) (· + a.caps) (End.tangle j) = End.tangle (N + j) :=
  congrArg End.tangle (Nat.add_comm _ _)

variable {a b : Diagram σ} {l₁ l₂ : List (List Mark)} {w : List Mark} {i : ℕ}

/-- The pairs of the first diagram around that of the component. -/
theorem strands_openLoops_split (hl : a.loops = l₁ ++ w :: l₂) :
    (openLoops a).strands.Perm ((End.tangle (a.ends + 2 * l₂.length + 1), w,
      End.tangle (a.ends + 2 * l₂.length)) :: (a.strands ++ (pairEdges a.ends l₂.reverse ++
        pairEdges (a.ends + 2 * l₂.length + 2) l₁.reverse))) := by
  rw [strands_openLoops, hl, List.reverse_append, List.reverse_cons, List.append_assoc,
    pairEdges_append, List.singleton_append,
    show w :: l₁.reverse = [w] ++ l₁.reverse from rfl, pairEdges_append, List.length_reverse,
    show pairEdges (a.ends + 2 * l₂.length) [w] = [((End.tangle (a.ends + 2 * l₂.length + 1), w,
      End.tangle (a.ends + 2 * l₂.length)) : Strand)] from rfl, List.length_singleton]
  rw [List.perm_iff_count]
  intro z
  simp only [List.count_append, List.count_cons, List.count_nil,
    show 2 * 1 = 2 from rfl]
  omega

/-- The cut of the component at the start of its pair. -/
theorem strandAt_openLoops_pair (ha : a.Valid) (hl : a.loops = l₁ ++ w :: l₂) :
    (openLoops a).strandAt (End.tangle (a.ends + 2 * l₂.length + 1)) =
      some (End.tangle (a.ends + 2 * l₂.length + 1), w,
        End.tangle (a.ends + 2 * l₂.length)) := by
  have hm := (strands_openLoops_split hl).symm.subset List.mem_cons_self
  cases hc : (openLoops a).strandAt (End.tangle (a.ends + 2 * l₂.length + 1)) with
  | none => exact absurd (Or.inl rfl) (not_end_of_strandAt_eq_none hc hm)
  | some t =>
    rw [eq_of_common_end (HasSkeleton.nodup_strandEnds (valid_openLoops ha).1)
      (ArrowFlow.strandAt_some hc).1 hm (ArrowFlow.strandAt_some hc).2 (Or.inl rfl)]

/-- **The two diagrams side by side before the insertion at the pair**, cut open. -/
theorem perm_cutJuxt (ha : a.Valid) (hbe : b.ends = 2) (hl : a.loops = l₁ ++ w :: l₂) (i : ℕ) :
    ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
        (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i)).strands.Perm
      ((End.tangle (a.ends + 2 * l₂.length + 1), [],
          End.tangle ((openLoops a).ends + 2 + i)) ::
        (End.tangle ((openLoops a).ends + 2 + (1 - i)), w,
          End.tangle (a.ends + 2 * l₂.length)) ::
        (a.strands ++ (pairEdges a.ends l₂.reverse ++
            pairEdges (a.ends + 2 * l₂.length + 2) l₁.reverse) ++
          b.strands.map (movedEdge a ((openLoops a).ends + 2)) ++
          pairEdges ((openLoops a).ends + 4)
            (b.loops.map fun v => v.map (Mark.map (· + a.chords.length))).reverse)) ∧
    ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
        (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i)).loops = [] := by
  set q := a.ends + 2 * l₂.length with hq
  set n := (openLoops a).ends with hn
  have hne : n = a.ends + 2 * a.loops.length := rfl
  have hqn : q + 2 ≤ n := by
    rw [hne, hl, List.length_append, List.length_cons, hq]
    omega
  have e1 : openEdge (End.tangle (q + 1)) (openLoops a) = Diagram.mk (n + 2)
      (openLoops a).vertices (openLoops a).caps
      ((End.tangle (q + 1), [], End.tangle n) :: (End.tangle (n + 1), w, End.tangle q) ::
        (openLoops a).strands.erase (End.tangle (q + 1), w, End.tangle q))
      (openLoops a).loops (openLoops a).chords := by
    unfold openEdge
    rw [strandAt_openLoops_pair ha hl]
  rw [e1]
  refine ⟨?_, rfl⟩
  simp only [juxt, Diagram.mapEnds, setStrands, strands_mk, ends_mk, vertices_mk, caps_mk,
    chords_mk, List.map_cons, List.map_append, List.cons_append, strands_openLoops b]
  rw [spliceEnd_stop, spliceEnd_start, spliceEnd_old (Or.inl (show q + 1 < n by omega)),
    spliceEnd_old (Or.inl (show q < n by omega))]
  refine List.Perm.cons _ (List.Perm.cons _ ?_)
  rw [List.append_assoc _ _ (pairEdges (n + 4) _)]
  refine List.Perm.append ?_ (List.Perm.append (List.Perm.of_eq ?_) (List.Perm.of_eq ?_))
  · have hrest := (strands_openLoops_split hl).erase (End.tangle (q + 1), w, End.tangle q)
    rw [List.erase_cons_head] at hrest
    refine (hrest.map _).trans (List.Perm.of_eq ?_)
    refine map_strands_fix (n₀ := n) (fun e he => ?_) (fun k hk => spliceEnd_old (Or.inl hk))
      fun s hs k he => ?_
    · rcases e with k | ⟨v, l⟩ | c
      · exact absurd rfl (he k)
      · exact spliceEnd_leg _ _ _ _
      · exact spliceEnd_cap _ _ _
    · exact HasSkeleton.lt_ends_of_mem (valid_openLoops ha).1
        ((strands_openLoops_split hl).symm.subset
        (List.mem_cons_of_mem _ hs)) he
  · rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    have key : ∀ e, spliceEnd n i (End.map (· + (n + 2)) (· + (openLoops a).vertices.length)
        (· + (openLoops a).caps) e) = End.map (· + (n + 2)) (· + a.vertices.length)
          (· + a.caps) e := fun e => by
      rcases e with k | ⟨v, l⟩ | c
      · exact spliceEnd_old (Or.inr (Nat.le_add_left _ _))
      · exact spliceEnd_leg _ _ _ _
      · exact spliceEnd_cap _ _ _
    simp only [Function.comp_apply, movedEdge]
    rw [key, key]
    rfl
  · rw [List.map_map, ← List.map_reverse, hbe]
    refine map_pairEdges (n := 2) (n' := n + 4) (r := fun e => spliceEnd n i (End.map
      (· + (n + 2)) (· + (openLoops a).vertices.length) (· + (openLoops a).caps) e))
      (fun v => v.map (Mark.map (· + a.chords.length))) fun j _ => ?_
    show spliceEnd n i (End.tangle (2 + j + (n + 2))) = _
    rw [spliceEnd_old (Or.inr (by omega))]
    exact congrArg End.tangle (by omega)

/-- The edges before the insertion at the pair start and stop at different ends. -/
theorem nodup_cutJuxt (ha : a.Valid) (hb : b.Valid) (hbe : b.ends = 2)
    (hl : a.loops = l₁ ++ w :: l₂) (hi : i < 2) (h1 : b.isOut (End.tangle i) = false)
    (h2 : b.isOut (End.tangle (1 - i)) = true) :
    ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
        (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i)).starts.Nodup ∧
    ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
        (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i)).stops.Nodup := by
  have hat := strandAt_openLoops_pair ha hl
  set q := a.ends + 2 * l₂.length with hq
  set n := (openLoops a).ends with hn
  obtain ⟨hAov, -⟩ := (valid_openLoops ha).openEdge (ε := End.tangle (q + 1)) (by rw [hat]; rfl)
  have hJ := (hAov.juxt (valid_openLoops hb)).1
  set A' := openEdge (End.tangle (q + 1)) (openLoops a) with hA'
  have hA'e : A'.ends = n + 2 := by
    rw [hA']
    unfold openEdge
    rw [hat]
    rfl
  have hst : End.tangle n ∈ (juxt A' (openLoops b)).stops ∧
      End.tangle (n + 1) ∈ (juxt A' (openLoops b)).starts := by
    simp only [Diagram.starts, Diagram.stops, juxt, strands_mk, List.map_append, List.mem_append]
    constructor <;>
    · left
      rw [hA']
      unfold openEdge
      rw [hat]
      simp [hn]
  obtain ⟨n1, n2⟩ : End.tangle (n + 2 + i) ∈ (juxt A' (openLoops b)).starts ∧
      End.tangle (n + 2 + (1 - i)) ∈ (juxt A' (openLoops b)).stops := by
    simp only [Diagram.starts, Diagram.stops, juxt, strands_mk, List.map_append,
      List.mem_append, List.map_map, List.mem_map, Function.comp_apply, strands_openLoops b]
    constructor
    · obtain ⟨s, hs, hse⟩ := List.mem_flatMap.1
        (hb.1.symm.subset (mem_skeletonEnds_tangle (show i < b.ends by omega)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hse
      rcases hse with hse | hse
      · refine Or.inr (Or.inl ⟨s, hs, ?_⟩)
        rw [← hse, hA'e]
        exact congrArg End.tangle (Nat.add_comm _ _)
      · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, hse.symm⟩)] at h1
        cases h1
    · obtain ⟨s, hs, hse⟩ := List.mem_map.1 (isOut_iff.1 h2)
      refine Or.inr (Or.inl ⟨s, hs, ?_⟩)
      rw [hse, hA'e]
      exact congrArg End.tangle (Nat.add_comm _ _)
  rw [starts_mapEnds, stops_mapEnds]
  have hmove : ∀ e, spliceEnd n i e ≠ e →
      (e = End.tangle n ∧ spliceEnd n i e = End.tangle (n + 2 + i)) ∨
        (e = End.tangle (n + 1) ∧ spliceEnd n i e = End.tangle (n + 2 + (1 - i))) := fun e he => by
    unfold spliceEnd at he ⊢
    split_ifs at he ⊢ with h1 h2
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h2, rfl⟩
    · exact absurd rfl he
  refine ⟨nodup_map_of_moves (HasSkeleton.nodup_starts hJ) (a := End.tangle (n + 1))
    fun e hm he => ?_, nodup_map_of_moves (HasSkeleton.nodup_stops hJ) (a := End.tangle n)
    fun e hm he => ?_⟩
  · rcases hmove e he with ⟨rfl, -⟩ | ⟨rfl, e'⟩
    · exact absurd hst.1 (HasSkeleton.not_mem_stops hJ hm)
    · exact ⟨rfl, e' ▸ fun h => HasSkeleton.not_mem_stops hJ h n2⟩
  · rcases hmove e he with ⟨rfl, e'⟩ | ⟨rfl, -⟩
    · exact ⟨rfl, e' ▸ HasSkeleton.not_mem_stops hJ n1⟩
    · exact absurd hm (HasSkeleton.not_mem_stops hJ hst.2)

/-- The insertion at the pair, given what the first two joinings make. -/
theorem perm_splice_pair (ha : a.Valid) (hl : a.loops = l₁ ++ w :: l₂) {C D : Diagram σ}
    {P : Closing} {K₀ K₁ R : List Strand}
    (hP : P = spliceClosing (openLoops a).ends b.loops.length
      ((openLoops a).vertices ++ (openLoops b).vertices) i)
    (h : Same (P.fused.foldr fuse C) (D.setStrands (K₀ ++ (a.strands ++
      (pairEdges a.ends l₂.reverse ++ pairEdges (a.ends + 2 * l₂.length + 2) l₁.reverse) ++ R ++
      pairEdges ((openLoops a).ends + 4)
        (b.loops.map fun v => v.map (Mark.map (· + a.chords.length))).reverse))))
    (hD : D.loops = []) (hK : K₀.map (fun s => (P.ren s.1, s.2.1, P.ren s.2.2)) = K₁)
    (hR : ∀ s ∈ R, ∀ k, s.1 ≠ End.tangle k ∧ s.2.2 ≠ End.tangle k) :
    (P.finish C).loops = [] ∧ (P.finish C).strands.Perm (K₁ ++ (a.strands ++
      (pairEdges a.ends l₂.reverse ++ pairEdges (a.ends + 2 * l₂.length + 2) l₁.reverse) ++ R ++
      pairEdges (openLoops a).ends
        (b.loops.map fun v => v.map (Mark.map (· + a.chords.length))).reverse)) := by
  set n := (openLoops a).ends with hn
  have hne : n = a.ends + 2 * a.loops.length := rfl
  have hqn : a.ends + 2 * l₂.length + 2 + 2 * l₁.length ≤ n := by
    rw [hne, hl, List.length_append, List.length_cons]
    omega
  refine ⟨List.length_eq_zero_iff.1 ?_, ?_⟩
  · refine h.sameEdges.2.2.2.2.symm.trans ?_
    show D.loops.length = 0
    rw [hD]
    rfl
  · refine (h.2.2.2.2.1.symm.map _).trans (List.Perm.of_eq ?_)
    have hren : ∀ {N N' : ℕ} {l : List (List Mark)},
        (∀ j < 2 * l.length, (if N + j < n then N + j else N + j - 4) = N' + j) →
        (pairEdges N l).map (fun s => (P.ren s.1, s.2.1, P.ren s.2.2)) = pairEdges N' l :=
      fun {N N' l} h' => by
      refine (map_pairEdges id fun j hj => ?_).trans (by rw [List.map_id])
      rw [hP]
      exact congrArg End.tangle (h' j hj)
    simp only [setStrands, strands_mk, List.map_append, hK]
    rw [hren (N' := a.ends) fun j hj => if_pos (by rw [List.length_reverse] at hj; omega),
      hren (N' := a.ends + 2 * l₂.length + 2) fun j hj =>
        if_pos (by rw [List.length_reverse] at hj; omega),
      hren (N' := n) fun j _ => by split_ifs <;> omega,
      map_strands_fix (f := P.ren) (n₀ := a.ends)
        (fun e he => by rw [hP]; exact map_tangles_eq_self _ he)
        (fun k hk => by rw [hP]; exact congrArg End.tangle (if_pos (show k < n by omega)))
        (fun s hs k he => HasSkeleton.lt_ends_of_mem ha.1 hs he),
      map_strands_fix (f := P.ren) (n₀ := 0)
        (fun e he => by rw [hP]; exact map_tangles_eq_self _ he)
        (fun k hk => absurd hk (Nat.not_lt_zero k))
        (fun s hs k he => absurd he (not_or.2 (hR s hs k)))]

/-- The edges beside the component after the step at its pair. -/
theorem map_pairStep_rest (ha : a.Valid) (hl : a.loops = l₁ ++ w :: l₂) {S R : List _}
    {M : ℕ} (hS : S.length = M)
    (hR : ∀ s ∈ R, ∀ k, s.1 ≠ End.tangle k ∧ s.2.2 ≠ End.tangle k) (direct : Bool) :
    ((a.strands ++ (pairEdges a.ends l₂.reverse ++
        pairEdges (a.ends + 2 * l₂.length + 2) l₁.reverse) ++ R ++
        pairEdges (a.ends + 2 * a.loops.length) S).map fun s : Strand =>
      ((End.map (pairPerm a.ends a.loops.length l₂.length M) id id
          (pairJoin (a.ends + 2 * l₂.length) direct s.1), s.2.1,
        End.map (pairPerm a.ends a.loops.length l₂.length M) id id
          (pairJoin (a.ends + 2 * l₂.length) direct s.2.2)) : Strand)) =
      a.strands ++ (pairEdges (a.ends + 2 * M) l₂.reverse ++
        pairEdges (a.ends + 2 * M + 2 * l₂.length) l₁.reverse) ++ R ++ pairEdges a.ends S := by
  have hL : a.loops.length = l₁.length + 1 + l₂.length := by simp [hl]; omega
  set f : End → End := fun e => End.map (pairPerm a.ends a.loops.length l₂.length M) id id
    (pairJoin (a.ends + 2 * l₂.length) direct e) with hf
  have hfix : ∀ e, (∀ k, e ≠ End.tangle k) → f e = e := fun e he => by
    rw [hf]
    simp only [pairJoin]
    rw [map_tangles_eq_self _ he, map_tangles_eq_self _ he]
  have htan : ∀ j, j ≠ a.ends + 2 * l₂.length + 1 →
      f (End.tangle j) = End.tangle (pairPerm a.ends a.loops.length l₂.length M j) := fun j hj => by
    show End.tangle (pairPerm _ _ _ _ (if _ then _ else j)) = _
    rw [if_neg fun h => hj h.2]
  have hp : ∀ {N N' : ℕ} {l : List (List Mark)}, (∀ j < 2 * l.length,
      N + j ≠ a.ends + 2 * l₂.length + 1 ∧
        pairPerm a.ends a.loops.length l₂.length M (N + j) = N' + j) →
      (pairEdges N l).map (fun s => (f s.1, s.2.1, f s.2.2)) = pairEdges N' l :=
    fun {N N' l} h => by
    refine (map_pairEdges id fun j hj => ?_).trans (by rw [List.map_id])
    rw [htan _ (h j hj).1, (h j hj).2]
  change (List.map (fun s : Strand => ((f s.1, s.2.1, f s.2.2) : Strand)) _) = _
  simp only [List.map_append]
  rw [hp (N' := a.ends + 2 * M) fun j hj => ?_,
    hp (N' := a.ends + 2 * M + 2 * l₂.length) fun j hj => ?_,
    hp (N' := a.ends) fun j hj => ?_,
    map_strands_fix (f := f) (n₀ := a.ends) hfix
      (fun k hk => (htan k (by omega)).trans (congrArg End.tangle (by simp [pairPerm, hk])))
      (fun s hs k he => HasSkeleton.lt_ends_of_mem ha.1 hs he),
    map_strands_fix (f := f) (n₀ := 0) hfix (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun s hs k he => absurd he (not_or.2 (hR s hs k)))]
  all_goals
    simp only [List.length_reverse, hS] at hj
    unfold pairPerm
    refine ⟨by omega, ?_⟩
    split_ifs <;> omega

/-- The components of an insertion after those that stay. -/
theorem pairEdges_insert (hl : a.loops = l₁ ++ w :: l₂) (S : List (List Mark))
    (c : List (List Mark)) :
    pairEdges a.ends (c ++ (l₁ ++ l₂ ++ S)).reverse = pairEdges a.ends S.reverse ++
      (pairEdges (a.ends + 2 * S.length) l₂.reverse ++
        pairEdges (a.ends + 2 * S.length + 2 * l₂.length) l₁.reverse) ++
      pairEdges (a.ends + 2 * S.length + 2 * (a.loops.length - 1)) c.reverse := by
  rw [List.reverse_append, List.reverse_append, List.reverse_append, pairEdges_append,
    pairEdges_append, pairEdges_append, List.length_append, List.length_append,
    List.length_reverse, List.length_reverse, List.length_reverse]
  simp only [List.append_assoc]
  congr 4
  all_goals first
    | rfl
    | (simp only [hl, List.length_append, List.length_cons]
       omega)

/-- An insertion into a closed component as two joinings. -/
theorem insertLoop_eq_fuses (ha : a.Valid) (hb : b.Valid) (hins : Insertable b)
    (hl : a.loops = l₁ ++ w :: l₂) (hi : i = if b.isOut (End.tangle 0) then 1 else 0)
    {D : Diagram σ}
    (hD : D = ((juxt a b).setStrands ((End.tangle (a.ends + (1 - i)), w,
      End.tangle (a.ends + i)) :: (juxt a b).strands)).setLoops
        (l₁ ++ l₂ ++ b.loops.map fun v => v.map (Mark.map (· + a.chords.length)))) :
    insertLoop l₁.length a b = (fuse (End.tangle (a.ends + (1 - i)))
      (fuse (End.tangle (a.ends + i)) D)).setEnds a.ends ∧ D.starts.Nodup ∧ D.stops.Nodup := by
  have hk : l₁.length < a.loops.length := by simp [hl]
  set S' := b.loops.map fun v => v.map (Mark.map (· + a.chords.length)) with hS'
  have hJ := (ha.juxt hb).1
  obtain ⟨n1, n2⟩ := insertable_mem hb.1 hJ hins
  rw [← hi] at n1 n2
  refine ⟨?_, hD ▸ List.nodup_cons.2 ⟨n2, HasSkeleton.nodup_starts hJ⟩,
    hD ▸ List.nodup_cons.2 ⟨n1, HasSkeleton.nodup_stops hJ⟩⟩
  unfold SKTG.insertLoop
  rw [List.getElem?_eq_getElem hk]
  simp only
  rw [if_pos hins, ← hi, show a.loops[l₁.length] = w by simp [hl],
    show (juxt a b).loops.eraseIdx l₁.length = l₁ ++ l₂ ++ S' by
      show (a.loops ++ S').eraseIdx _ = _
      rw [List.eraseIdx_append_of_lt_length hk, hl,
        List.eraseIdx_append_of_length_le le_rfl]
      simp, hD]

/-- **An insertion into a closed component through which an edge passes**, cut open. -/
theorem openLoops_insertLoop_through (ha : a.Valid) (hb : b.Valid) (hins : Insertable b)
    (hl : a.loops = l₁ ++ w :: l₂) (hi : i = if b.isOut (End.tangle 0) then 1 else 0)
    (hi2 : i < 2) (h1 : b.isOut (End.tangle i) = false)
    (h2 : b.isOut (End.tangle (1 - i)) = true) {u : List Mark} {Rb : List Strand}
    (hpb : b.strands.Perm ((End.tangle i, u, End.tangle (1 - i)) :: Rb))
    (hRb : ∀ t ∈ Rb, ∀ k, t.1 ≠ End.tangle k ∧ t.2.2 ≠ End.tangle k) {C₁ : Diagram σ}
    (hC₁ : C₁ = (spliceClosing (openLoops a).ends b.loops.length
      ((openLoops a).vertices ++ (openLoops b).vertices) i).finish
        ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
          (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i))) :
    C₁.loops = [] ∧ ∃ Y, Relisted (insertLoop l₁.length a b) Y ∧
      Same (openLoops Y) ((pairClosing a.ends a.loops.length l₂.length b.loops.length
        (a.vertices ++ b.vertices) true).finish
          (C₁.mapEnds (pairJoin (a.ends + 2 * l₂.length) true))) := by
  have hbe : b.ends = 2 := hins.1
  obtain ⟨hCp, hCl⟩ := perm_cutJuxt (b := b) ha hbe hl i
  obtain ⟨hCs, hCt⟩ := nodup_cutJuxt ha hb hbe hl hi2 h1 h2
  have hat := strandAt_openLoops_pair ha hl
  set q := a.ends + 2 * l₂.length with hq
  set n := (openLoops a).ends with hn
  have hne : n = a.ends + 2 * a.loops.length := rfl
  have hL : a.loops.length = l₁.length + 1 + l₂.length := by simp [hl]; omega
  set S' := b.loops.map fun v => v.map (Mark.map (· + a.chords.length)) with hS'
  obtain ⟨hmv, hRn⟩ := map_movedEdge hRb a.ends (n + 2) (a := a)
  set R₀ := Rb.map (movedEdge a a.ends) with hR₀
  set u₁ := u.map (Mark.map (· + a.chords.length)) with hu₁
  set x := End.tangle (n + 2 + i) with hx
  set y := End.tangle (n + 2 + (1 - i)) with hy
  have hme : ∀ N, movedEdge a N (End.tangle i, u, End.tangle (1 - i)) =
      (End.tangle (N + i), u₁, End.tangle (N + (1 - i))) := fun N => by
    rw [movedEdge, moved_tangle, moved_tangle]
  set C := (juxt (openEdge (End.tangle (q + 1)) (openLoops a))
    (openLoops b)).mapEnds (spliceEnd n i) with hC
  set rest := a.strands ++ (pairEdges a.ends l₂.reverse ++ pairEdges (q + 2) l₁.reverse) ++
    R₀ ++ pairEdges (n + 4) S'.reverse with hrest
  have hp1 : C.strands.Perm ((End.tangle (q + 1), [], x) :: (x, u₁, y) ::
      (y, w, End.tangle q) :: rest) := by
    refine hCp.trans ?_
    have e := hpb.map (movedEdge a (n + 2))
    rw [List.map_cons, hme, ← hmv] at e
    refine ((((e.append_left _).append_right _).cons _).cons _).trans ?_
    rw [List.perm_iff_count]
    intro z
    simp only [hrest, hx, hy, List.count_append, List.count_cons]
    omega
  have h12 : Same (fuse y (fuse x C))
      (C.setStrands ([((End.tangle (q + 1), ([] ++ u₁) ++ w, End.tangle q) : Strand)] ++ rest)) :=
    same_fuse_fuse hCs hCt (same_fuse_of_perm hCs hCt hp1 rfl rfl) fun s t =>
      same_fuse_of_perm s t (List.Perm.refl _) rfl rfl
  obtain ⟨hl1, hS1⟩ := perm_splice_pair ha hl (b := b) (i := i) (C := C) (D := C)
    (K₀ := [(End.tangle (q + 1), ([] ++ u₁) ++ w, End.tangle q)])
    (K₁ := [(End.tangle (q + 1), u₁ ++ w, End.tangle q)]) rfl h12 hCl (by
      simp only [List.map_cons, List.map_nil, List.nil_append]
      exact congrArg (fun s : Strand => [s]) (congrArg₂ (fun a b : End => ((a, _, b) : Strand))
        (congrArg End.tangle (if_pos (show q + 1 < n by omega)))
        (congrArg End.tangle (if_pos (show q < n by omega))))) hRn
  rw [← hC₁] at hl1 hS1
  refine ⟨hl1, ?_⟩
  -- the insertion
  set X := End.tangle (a.ends + i) with hX
  set Y₀ := End.tangle (a.ends + (1 - i)) with hY₀
  set D := ((juxt a b).setStrands ((Y₀, w, X) :: (juxt a b).strands)).setLoops
    (l₁ ++ l₂ ++ S') with hD
  obtain ⟨hR, hDs, hDt⟩ := insertLoop_eq_fuses ha hb hins hl hi hD
  have hp0 : D.strands.Perm ((Y₀, w, X) :: (X, u₁, Y₀) :: (a.strands ++ R₀)) := by
    refine List.Perm.cons _ ?_
    have e := hpb.map (movedEdge a a.ends)
    rw [List.map_cons, hme] at e
    exact (e.append_left a.strands).trans List.perm_middle
  have h01 := same_fuse_of_perm hDs hDt hp0 rfl rfl (ε := X)
  obtain ⟨hs', ht'⟩ := nodup_fuse (ε := X) hDs hDt
  have hm2 : ((Y₀, w ++ u₁, Y₀) : Strand) ∈ (fuse X D).strands :=
    h01.2.2.2.2.1.subset List.mem_cons_self
  have h0 : Same (fuse Y₀ (fuse X D)) (((fuse X D).setStrands (a.strands ++ R₀)).setLoops
      ((w ++ u₁) :: (fuse X D).loops)) :=
    same_fuse_self hs' ht' (h01.2.2.2.2.1.symm) rfl rfl
  have hfl : (fuse X D).loops = l₁ ++ l₂ ++ S' := by
    rw [Diagram.fuse_of_ne (strandInto_of_mem_of_nodup hDt (hp0.symm.subset List.mem_cons_self))
      (strandFrom_eq_some_of_mem hDs
        (hp0.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
      fun h => by
        have := ChordRel.tangle_inj.1 (Prod.mk.inj h).1
        omega]
    rfl
  have hloops : (fuse Y₀ (fuse X D)).loops = (w ++ u₁) :: (l₁ ++ l₂ ++ S') := by
    rw [Diagram.fuse_of_eq (strandInto_of_mem_of_nodup ht' hm2)
      (strandFrom_eq_some_of_mem hs' hm2), ← hfl]
    rfl
  refine ⟨Diagram.mk a.ends (a.vertices ++ b.vertices) (a.caps + b.caps)
    (fuse Y₀ (fuse X D)).strands ((u₁ ++ w) :: (l₁ ++ l₂ ++ S')) (juxt a b).chords, ?_, ?_⟩
  · rw [hR]
    refine (relisted_iff _ _).2 ⟨rfl, ?_, ?_, ?_, List.Perm.refl _, ?_⟩
    · simp only [setEnds, vertices_mk, vertices_fuse, hD, setLoops, setStrands, juxt]
    · simp only [setEnds, caps_mk]
      exact (show (fuse Y₀ (fuse X D)).caps = D.caps from
        (counts_foldr_fuse [Y₀, X] D).2.2).symm
    · simp only [setEnds, chords_mk]
      exact (show (fuse Y₀ (fuse X D)).chords = D.chords from
        chords_foldr_fuse [Y₀, X] D).symm
    · show _ = (fuse Y₀ (fuse X D)).loops.map fun v : List Mark => (v : Cycle Mark)
      rw [hloops]
      simp only [loops_mk, List.map_cons]
      exact congrArg (· :: _) (Cycle.coe_eq_coe.2 List.isRotated_append)
  · refine ⟨?_, rfl, ?_, ?_, ?_, List.Perm.of_eq ?_⟩
    · simp [pairClosing, Closing.finish, setEnds, openLoops, hS', hl]
      omega
    · simp only [Closing.caps_finish, hC₁, Diagram.mapEnds, setStrands, caps_mk]
      simp [hC, juxt, caps_openEdge, chords_openEdge, openLoops, Diagram.mapEnds, setStrands]
    · simp only [Closing.chords_finish, hC₁, Diagram.mapEnds, setStrands, chords_mk]
      simp [hC, juxt, caps_openEdge, chords_openEdge, openLoops, Diagram.mapEnds, setStrands]
    · simp only [pairClosing, Closing.finish, if_true, List.foldr_nil, setEnds, setVertices,
        Diagram.mapEnds, setStrands, strands_mk, List.map_map, strands_openLoops, ends_mk,
        loops_mk]
      refine (hS1.map _).trans ?_
      simp only [List.singleton_append, List.map_cons, Function.comp_apply]
      have hrestmap := map_pairStep_rest ha hl (S := S'.reverse) (M := b.loops.length)
        (by simp [hS']) hRn true
      refine (List.Perm.cons _ (List.Perm.of_eq hrestmap)).trans ?_
      refine List.Perm.trans ?_ ((h0.2.2.2.2.1.append_right _))
      simp only [setLoops, setStrands, strands_mk]
      rw [show (u₁ ++ w) :: (l₁ ++ l₂ ++ S') = [u₁ ++ w] ++ (l₁ ++ l₂ ++ S') from rfl,
        pairEdges_insert hl, List.reverse_singleton, show S'.length = b.loops.length by simp [hS']]
      have hlast : ((End.map (pairPerm a.ends a.loops.length l₂.length b.loops.length) id id
            (pairJoin q true (End.tangle (q + 1))), u₁ ++ w,
          End.map (pairPerm a.ends a.loops.length l₂.length b.loops.length) id id
            (pairJoin q true (End.tangle q))) : Strand) =
          (End.tangle (a.ends + 2 * b.loops.length + 2 * (a.loops.length - 1) + 1), u₁ ++ w,
            End.tangle (a.ends + 2 * b.loops.length + 2 * (a.loops.length - 1))) := by
        refine congrArg₂ (fun a b : End => ((a, _, b) : Strand)) ?_ ?_ <;>
        · refine congrArg End.tangle ?_
          simp only [Bool.true_eq_false, false_and, if_false]
          unfold pairPerm
          split_ifs <;> omega
      rw [hlast, show pairEdges (a.ends + 2 * b.loops.length + 2 * (a.loops.length - 1))
          [u₁ ++ w] = [((End.tangle (a.ends + 2 * b.loops.length + 2 * (a.loops.length - 1) + 1),
            u₁ ++ w, End.tangle (a.ends + 2 * b.loops.length + 2 * (a.loops.length - 1))) :
              Strand)] from rfl]
      rw [List.perm_iff_count]
      intro z
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    · simp [openLoops, pairClosing, Closing.finish, setEnds, setVertices, Diagram.mapEnds,
        setStrands, hl1]

/-- **An insertion into a closed component through which no edge passes**, cut open. -/
theorem openLoops_insertLoop_joined (ha : a.Valid) (hb : b.Valid) (hins : Insertable b)
    (hl : a.loops = l₁ ++ w :: l₂) (hi : i = if b.isOut (End.tangle 0) then 1 else 0)
    (hi2 : i < 2) (h1 : b.isOut (End.tangle i) = false)
    (h2 : b.isOut (End.tangle (1 - i)) = true) {u u' : List Mark} {e f : End} {Rb : List Strand}
    (hpb : b.strands.Perm ((End.tangle i, u, e) :: (f, u', End.tangle (1 - i)) :: Rb))
    (hef : ∀ k, e ≠ End.tangle k ∧ f ≠ End.tangle k)
    (hRb : ∀ t ∈ Rb, ∀ k, t.1 ≠ End.tangle k ∧ t.2.2 ≠ End.tangle k) {C₁ : Diagram σ}
    (hC₁ : C₁ = (spliceClosing (openLoops a).ends b.loops.length
      ((openLoops a).vertices ++ (openLoops b).vertices) i).finish
        ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
          (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i)))
    (hC₁k : C₁.HasSkeleton) :
    C₁.loops = [] ∧
      (End.tangle (a.ends + 2 * l₂.length + 1), End.tangle (a.ends + 2 * l₂.length)) ∉ C₁.arcs ∧
      Same (openLoops (insertLoop l₁.length a b))
        ((pairClosing a.ends a.loops.length l₂.length b.loops.length
          (a.vertices ++ b.vertices) false).finish
            (C₁.mapEnds (pairJoin (a.ends + 2 * l₂.length) false))) := by
  have hbe : b.ends = 2 := hins.1
  obtain ⟨hCp, hCl⟩ := perm_cutJuxt (b := b) ha hbe hl i
  obtain ⟨hCs, hCt⟩ := nodup_cutJuxt ha hb hbe hl hi2 h1 h2
  set q := a.ends + 2 * l₂.length with hq
  set n := (openLoops a).ends with hn
  have hne : n = a.ends + 2 * a.loops.length := rfl
  have hL : a.loops.length = l₁.length + 1 + l₂.length := by simp [hl]; omega
  set S' := b.loops.map fun v => v.map (Mark.map (· + a.chords.length)) with hS'
  obtain ⟨hmv, hRn⟩ := map_movedEdge hRb a.ends (n + 2) (a := a)
  set R₀ := Rb.map (movedEdge a a.ends) with hR₀
  set u₁ := u.map (Mark.map (· + a.chords.length)) with hu₁
  set u₂ := u'.map (Mark.map (· + a.chords.length)) with hu₂
  set e₁ := End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e with he₁
  set f₁ := End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) f with hf₁
  have he₁' := moved_ne_tangle a a.ends fun k => (hef k).1
  have hf₁' := moved_ne_tangle a a.ends fun k => (hef k).2
  rw [← he₁] at he₁'
  rw [← hf₁] at hf₁'
  set x := End.tangle (n + 2 + i) with hx
  set y := End.tangle (n + 2 + (1 - i)) with hy
  have hme : ∀ N, movedEdge a N (End.tangle i, u, e) = (End.tangle (N + i), u₁, e₁) ∧
      movedEdge a N (f, u', End.tangle (1 - i)) = (f₁, u₂, End.tangle (N + (1 - i))) := fun N => by
    rw [movedEdge, movedEdge, moved_tangle, moved_tangle,
      map_add_ends_eq (fun k => (hef k).1) N a.ends, map_add_ends_eq (fun k => (hef k).2) N a.ends]
    exact ⟨rfl, rfl⟩
  set C := (juxt (openEdge (End.tangle (q + 1)) (openLoops a))
    (openLoops b)).mapEnds (spliceEnd n i) with hC
  set rest := a.strands ++ (pairEdges a.ends l₂.reverse ++ pairEdges (q + 2) l₁.reverse) ++
    R₀ ++ pairEdges (n + 4) S'.reverse with hrest
  have hp1 : C.strands.Perm ((End.tangle (q + 1), [], x) :: (x, u₁, e₁) :: (f₁, u₂, y) ::
      (y, w, End.tangle q) :: rest) := by
    refine hCp.trans ?_
    have e' := hpb.map (movedEdge a (n + 2))
    rw [List.map_cons, List.map_cons, (hme _).1, (hme _).2, ← hmv] at e'
    refine ((((e'.append_left _).append_right _).cons _).cons _).trans ?_
    rw [List.perm_iff_count]
    intro z
    simp only [hrest, hx, hy, List.count_append, List.count_cons]
    omega
  have h12 : Same (fuse y (fuse x C))
      (C.setStrands ([((f₁, u₂ ++ w, End.tangle q) : Strand),
        (End.tangle (q + 1), [] ++ u₁, e₁)] ++ rest)) :=
    same_fuse_fuse hCs hCt (same_fuse_of_perm hCs hCt hp1 rfl rfl) fun s t =>
      same_fuse_of_perm s t ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) rfl rfl
  have hren : ∀ v, (∀ k, v ≠ End.tangle k) →
      (spliceClosing n b.loops.length ((openLoops a).vertices ++ (openLoops b).vertices) i).ren v =
        v := fun v hv => map_tangles_eq_self _ hv
  obtain ⟨hl1, hS1⟩ := perm_splice_pair ha hl (b := b) (i := i) (C := C) (D := C)
    (K₀ := [(f₁, u₂ ++ w, End.tangle q), (End.tangle (q + 1), [] ++ u₁, e₁)])
    (K₁ := [(f₁, u₂ ++ w, End.tangle q), (End.tangle (q + 1), u₁, e₁)]) rfl h12 hCl (by
      simp only [List.map_cons, List.map_nil, List.nil_append]
      exact congrArg₂ (fun s t : Strand => [s, t])
        (congrArg₂ (fun a b : End => ((a, _, b) : Strand)) (hren _ hf₁')
          (congrArg End.tangle (if_pos (show q < n by omega))))
        (congrArg₂ (fun a b : End => ((a, _, b) : Strand))
          (congrArg End.tangle (if_pos (show q + 1 < n by omega))) (hren _ he₁'))) hRn
  rw [← hC₁] at hl1 hS1
  have hm1 : ((End.tangle (q + 1), u₁, e₁) : Strand) ∈ C₁.strands :=
    hS1.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm0 : ((f₁, u₂ ++ w, End.tangle q) : Strand) ∈ C₁.strands :=
    hS1.symm.subset (List.mem_append_left _ List.mem_cons_self)
  have hs₁ := HasSkeleton.nodup_starts hC₁k
  have ht₁ := HasSkeleton.nodup_stops hC₁k
  refine ⟨hl1, fun h => ?_, ?_⟩
  · obtain ⟨s, hs, hse⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at hse
    rw [show s = _ from List.inj_on_of_nodup_map hs₁ hs hm1 hse.1] at hse
    exact he₁' q hse.2
  -- the insertion
  set X := End.tangle (a.ends + i) with hX
  set Y₀ := End.tangle (a.ends + (1 - i)) with hY₀
  set D := ((juxt a b).setStrands ((Y₀, w, X) :: (juxt a b).strands)).setLoops
    (l₁ ++ l₂ ++ S') with hD
  obtain ⟨hR, hDs, hDt⟩ := insertLoop_eq_fuses ha hb hins hl hi hD
  have hp0 : D.strands.Perm ((Y₀, w, X) :: (X, u₁, e₁) :: (f₁, u₂, Y₀) ::
      (a.strands ++ R₀)) := by
    refine List.Perm.cons _ ?_
    have e' := hpb.map (movedEdge a a.ends)
    rw [List.map_cons, List.map_cons, (hme _).1, (hme _).2] at e'
    exact ((e'.append_left a.strands).trans List.perm_middle).trans
      (List.Perm.cons _ List.perm_middle)
  have h01 := same_fuse_of_perm hDs hDt hp0 rfl rfl (ε := X)
  obtain ⟨hs', ht'⟩ := nodup_fuse (ε := X) hDs hDt
  have hm2 : ((f₁, u₂, Y₀) : Strand) ∈ (fuse X D).strands :=
    h01.2.2.2.2.1.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm3 : ((Y₀, w ++ u₁, e₁) : Strand) ∈ (fuse X D).strands :=
    h01.2.2.2.2.1.subset List.mem_cons_self
  have h0 : Same (fuse Y₀ (fuse X D)) ((fuse X D).setStrands
      ((f₁, u₂ ++ (w ++ u₁), e₁) :: (a.strands ++ R₀))) :=
    same_fuse_of_perm hs' ht' (h01.2.2.2.2.1.symm.trans (List.Perm.swap _ _ _)) rfl rfl
  have hfl : (fuse X D).loops = l₁ ++ l₂ ++ S' := by
    rw [Diagram.fuse_of_ne (strandInto_of_mem_of_nodup hDt (hp0.symm.subset List.mem_cons_self))
      (strandFrom_eq_some_of_mem hDs
        (hp0.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
      fun h => he₁' _ (Prod.mk.inj (Prod.mk.inj h).2).2.symm]
    rfl
  have hloops : (fuse Y₀ (fuse X D)).loops = l₁ ++ l₂ ++ S' := by
    rw [Diagram.fuse_of_ne (strandInto_of_mem_of_nodup ht' hm2)
      (strandFrom_eq_some_of_mem hs' hm3) fun h => hf₁' _ (Prod.mk.inj h).1, ← hfl]
    rfl
  -- the joining at the pair
  set J := pairJoin q false with hJ
  have hJfix : ∀ v, (∀ k, v ≠ End.tangle k) → J v = v := fun v hv => map_tangles_eq_self _ hv
  have hJq : J (End.tangle (q + 1)) = End.tangle q := congrArg End.tangle (if_pos ⟨rfl, rfl⟩)
  have hJk : ∀ k, k ≠ q + 1 → J (End.tangle k) = End.tangle k := fun k hk =>
    congrArg End.tangle (if_neg fun h => hk h.2)
  have hmove : ∀ v, J v ≠ v → v = End.tangle (q + 1) := fun v hv => by
    by_cases hk : ∃ k, v = End.tangle k
    · obtain ⟨k, rfl⟩ := hk
      by_cases hkq : k = q + 1
      · rw [hkq]
      · exact absurd (hJk k hkq) hv
    · exact absurd (hJfix v fun k h => hk ⟨k, h⟩) hv
  have hnd : (C₁.mapEnds J).starts.Nodup ∧ (C₁.mapEnds J).stops.Nodup := by
    rw [starts_mapEnds, stops_mapEnds]
    refine ⟨nodup_map_of_moves hs₁ (a := End.tangle (q + 1)) fun v _ hne => ?_,
      nodup_map_of_moves ht₁ (a := End.tangle (q + 1)) fun v hv hne => ?_⟩
    · obtain rfl := hmove v hne
      refine ⟨rfl, ?_⟩
      rw [hJq]
      exact fun h => HasSkeleton.not_mem_stops hC₁k h (List.mem_map.2 ⟨_, hm0, rfl⟩)
    · obtain rfl := hmove v hne
      exact absurd hv (HasSkeleton.not_mem_stops hC₁k (List.mem_map.2 ⟨_, hm1, rfl⟩))
  set restQ := a.strands ++ (pairEdges a.ends l₂.reverse ++ pairEdges (q + 2) l₁.reverse) ++
    R₀ ++ pairEdges n S'.reverse with hrestQ
  have hp2 : (C₁.mapEnds J).strands.Perm ((f₁, u₂ ++ w, End.tangle q) ::
      (End.tangle q, u₁, e₁) ::
        restQ.map fun s : Strand => ((J s.1, s.2.1, J s.2.2) : Strand)) := by
    refine (hS1.map _).trans (List.Perm.of_eq ?_)
    simp only [List.cons_append, List.nil_append, List.map_cons, hJfix _ hf₁', hJfix _ he₁', hJq,
      hJk q (by omega)]
  have h2' : Same (fuse (End.tangle q) (C₁.mapEnds J)) ((C₁.mapEnds J).setStrands
      ((f₁, (u₂ ++ w) ++ u₁, e₁) ::
        restQ.map fun s : Strand => ((J s.1, s.2.1, J s.2.2) : Strand))) :=
    same_fuse_of_perm hnd.1 hnd.2 hp2 rfl rfl
  rw [hR]
  set P := pairClosing a.ends a.loops.length l₂.length b.loops.length (a.vertices ++ b.vertices)
    false with hP
  set g : End → End := End.map (pairPerm a.ends a.loops.length l₂.length b.loops.length) id id
    with hg
  have hPs : (P.finish (C₁.mapEnds J)).strands.Perm ((f₁, (u₂ ++ w) ++ u₁, e₁) ::
      (a.strands ++ (pairEdges (a.ends + 2 * b.loops.length) l₂.reverse ++
        pairEdges (a.ends + 2 * b.loops.length + 2 * l₂.length) l₁.reverse) ++ R₀ ++
          pairEdges a.ends S'.reverse)) := by
    refine ((h2'.2.2.2.2.1.symm).map fun s : Strand => ((g s.1, s.2.1, g s.2.2) : Strand)).trans
      (List.Perm.of_eq ?_)
    simp only [setStrands, strands_mk, List.map_cons]
    rw [List.map_map]
    refine congrArg₂ List.cons (congrArg₂ (fun a b : End => ((a, _, b) : Strand))
      (map_tangles_eq_self _ hf₁') (map_tangles_eq_self _ he₁')) ?_
    exact map_pairStep_rest ha hl (S := S'.reverse) (M := b.loops.length) (by simp [hS']) hRn false
  have hcaps : C₁.caps = a.caps + b.caps := by
    rw [hC₁, Closing.caps_finish]
    simp [hC, juxt, caps_openEdge, openLoops, Diagram.mapEnds, setStrands]
  have hchords : C₁.chords = a.chords ++ b.chords := by
    rw [hC₁, Closing.chords_finish]
    simp [hC, juxt, chords_openEdge, openLoops, Diagram.mapEnds, setStrands]
  refine ⟨?_, ?_, ?_, ?_, ?_, List.Perm.of_eq ?_⟩
  · show a.ends + 2 * (a.loops.length + b.loops.length) - 2 =
      a.ends + 2 * (fuse Y₀ (fuse X D)).loops.length
    rw [hloops, hS']
    simp only [List.length_append, List.length_map]
    omega
  · show a.vertices ++ b.vertices = (fuse Y₀ (fuse X D)).vertices
    simp only [vertices_fuse, hD, setLoops, setStrands, juxt, vertices_mk]
  · rw [Closing.caps_finish]
    show C₁.caps = (fuse Y₀ (fuse X D)).caps
    rw [hcaps, show (fuse Y₀ (fuse X D)).caps = D.caps from
        (counts_foldr_fuse [Y₀, X] D).2.2]
    rfl
  · rw [Closing.chords_finish]
    show C₁.chords = (fuse Y₀ (fuse X D)).chords
    rw [hchords, show (fuse Y₀ (fuse X D)).chords = D.chords from
        chords_foldr_fuse [Y₀, X] D]
    rfl
  · refine hPs.trans ?_
    rw [strands_openLoops]
    show List.Perm _ ((fuse Y₀ (fuse X D)).strands ++
      pairEdges a.ends (fuse Y₀ (fuse X D)).loops.reverse)
    rw [hloops, show l₁ ++ l₂ ++ S' = [] ++ (l₁ ++ l₂ ++ S') from rfl, pairEdges_insert hl]
    refine List.Perm.trans ?_ (h0.2.2.2.2.1.append_right _)
    simp only [setStrands, strands_mk, List.reverse_nil, show S'.length = b.loops.length by
      simp [hS'], show ∀ N, pairEdges N ([] : List (List Mark)) = [] from fun _ => rfl,
      List.append_assoc u₂]
    rw [List.perm_iff_count]
    intro z
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  · have hl2 : (P.finish (C₁.mapEnds J)).loops = (fuse (End.tangle q) (C₁.mapEnds J)).loops := rfl
    have e0 := h2'.sameEdges.2.2.2.2
    have : (fuse (End.tangle q) (C₁.mapEnds J)).loops = [] := List.length_eq_zero_iff.1 (by
      rw [← e0]
      show C₁.loops.length = 0
      rw [hl1]
      rfl)
    rw [hl2, this]
    rfl

/-- **An insertion into a closed component cut open** is an insertion at the start of its pair
followed by the step at that pair, up to the starting point of the component. -/
theorem exists_openLoops_insertLoop (ha : a.Valid) (hb : b.Valid) (hins : Insertable b)
    (hl : a.loops = l₁ ++ w :: l₂) (hi : i = if b.isOut (End.tangle 0) then 1 else 0)
    {C₁ : Diagram σ}
    (hC₁ : C₁ = (spliceClosing (openLoops a).ends b.loops.length
      ((openLoops a).vertices ++ (openLoops b).vertices) i).finish
        ((juxt (openEdge (End.tangle (a.ends + 2 * l₂.length + 1)) (openLoops a))
          (openLoops b)).mapEnds (spliceEnd (openLoops a).ends i)))
    (hC₁k : C₁.HasSkeleton) {direct : Bool}
    (hdir : direct = true ↔ (End.tangle i, End.tangle (1 - i)) ∈ b.arcs) :
    C₁.loops = [] ∧
      (direct = false →
        (End.tangle (a.ends + 2 * l₂.length + 1), End.tangle (a.ends + 2 * l₂.length)) ∉
          C₁.arcs) ∧
      ∃ Y, Relisted (insertLoop l₁.length a b) Y ∧
        Same (openLoops Y) ((pairClosing a.ends a.loops.length l₂.length b.loops.length
          (a.vertices ++ b.vertices) direct).finish
            (C₁.mapEnds (pairJoin (a.ends + 2 * l₂.length) direct))) := by
  obtain ⟨hi2, h1, h2⟩ : i < 2 ∧ b.isOut (End.tangle i) = false ∧
      b.isOut (End.tangle (1 - i)) = true := by
    have := hins.2
    rw [hi]
    cases h0 : b.isOut (End.tangle 0) <;> cases h1 : b.isOut (End.tangle 1) <;> simp_all
  rcases exists_through hb.1 hins.1 hi2 h1 h2 with
    ⟨u, Rb, hpb, hRb⟩ | ⟨u, u', e, f, Rb, hpb, hef, hRb⟩
  · obtain rfl : direct = true :=
      hdir.2 (List.mem_map.2 ⟨_, hpb.symm.subset List.mem_cons_self, rfl⟩)
    obtain ⟨h, h'⟩ := openLoops_insertLoop_through ha hb hins hl hi hi2 h1 h2 hpb hRb hC₁
    exact ⟨h, fun e => Bool.noConfusion e, h'⟩
  · obtain rfl : direct = false := Bool.eq_false_iff.2 fun hd => by
      obtain ⟨s, hs, hse⟩ := List.mem_map.1 (hdir.1 hd)
      simp only [Prod.mk.injEq] at hse
      rcases List.mem_cons.1 (hpb.subset hs) with rfl | hs
      · exact (hef _).1 hse.2
      rcases List.mem_cons.1 hs with rfl | hs
      · exact (hef _).2 hse.1
      · exact (hRb s hs _).1 hse.1
    obtain ⟨h, h', h''⟩ :=
      openLoops_insertLoop_joined ha hb hins hl hi hi2 h1 h2 hpb hef hRb hC₁ hC₁k
    exact ⟨h, fun _ => h', _, relisted_refl _, h''⟩

end SKTG

end WFoamB
