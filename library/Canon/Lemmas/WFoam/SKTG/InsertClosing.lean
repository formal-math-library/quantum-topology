import Canon.Lemmas.WFoam.SKTG.ClosingDesc
import Canon.Lemmas.WFoam.SKTG.OpenedBinary
import Canon.Lemmas.WFoam.SKTG.OpenedBoundary
import Canon.Lemmas.WFoam.SKTG.StickBinary

/-!
# Inserting a piece with two ends at a cut edge

An edge of a diagram with the closed components cut open is cut at its start and the first two
ends of a second such diagram are joined to the two pieces. The pairs of the second diagram
follow the ends of the first. An arrow end slides across the piece when it is the image of a
chord diagram under `α`, so this is a bilinear map in the sense of
`WFoamB.ArrowSpace.exists_openedBinary`.

## Main definitions

* `WFoamB.Diagram.spliceEnd`, `WFoamB.ChordRel.spliceClosing`: the two ends joined, and the
  closing step.

## Main results

* `WFoamB.ArrowSpace.exists_openedSplice`: the bilinear map.
-/

namespace WFoamB

open Diagram ArrowFlow SKTG ChordRel
open IsFoamOf (toFoam)

namespace Diagram

/-- The ends `n` and `n + 1` get the names of the ends `n + 2 + i` and `n + 3 - i`. -/
def spliceEnd (n i : ℕ) (e : End) : End :=
  if e = End.tangle n then End.tangle (n + 2 + i)
  else if e = End.tangle (n + 1) then End.tangle (n + 2 + (1 - i)) else e

variable {σ τ : Type}

theorem spliceEnd_old {n i k : ℕ} (h : k < n ∨ n + 2 ≤ k) :
    spliceEnd n i (End.tangle k) = End.tangle k := by
  unfold spliceEnd
  rw [if_neg (fun e => by have := ChordRel.tangle_inj.1 e; omega),
    if_neg fun e => by have := ChordRel.tangle_inj.1 e; omega]

theorem spliceEnd_stop (n i : ℕ) : spliceEnd n i (End.tangle n) = End.tangle (n + 2 + i) :=
  if_pos rfl

theorem spliceEnd_start (n i : ℕ) :
    spliceEnd n i (End.tangle (n + 1)) = End.tangle (n + 2 + (1 - i)) := by
  unfold spliceEnd
  rw [if_neg (fun e => by have := ChordRel.tangle_inj.1 e; omega), if_pos rfl]

theorem spliceEnd_leg (n i v : ℕ) (l : Leg) : spliceEnd n i (End.leg v l) = End.leg v l := by
  unfold spliceEnd
  rw [if_neg (Diagram.leg_ne_tangle v l n), if_neg (Diagram.leg_ne_tangle v l (n + 1))]

theorem spliceEnd_cap (n i c : ℕ) :
    spliceEnd n i (Sum.inr (Sum.inr c)) = Sum.inr (Sum.inr c) := by
  unfold spliceEnd
  exact (if_neg fun e => by cases e).trans (if_neg fun e => by cases e)

/-- Only an end that is not renamed gets the name of an end before the two. -/
theorem spliceEnd_eq_old {n i k : ℕ} (hk : k < n) {e : End}
    (h : spliceEnd n i e = spliceEnd n i (End.tangle k)) : e = End.tangle k := by
  rw [spliceEnd_old (Or.inl hk)] at h
  unfold spliceEnd at h
  split_ifs at h
  · have := ChordRel.tangle_inj.1 h
    omega
  · have := ChordRel.tangle_inj.1 h
    omega
  · exact h

/-- The renaming is injective on the ends of a diagram with `n + 2` ends. -/
theorem spliceEnd_inj {d : Diagram Unit} {n i : ℕ} (hi : i < 2) (hd : d.HasSkeleton)
    (hn : d.ends = n + 2) {e f : End} (he : e ∈ d.strandEnds) (hf : f ∈ d.strandEnds)
    (h : spliceEnd n i e = spliceEnd n i f) : e = f := by
  have hlt : ∀ {x : End}, x ∈ d.strandEnds → ∀ k, x = End.tangle k → k < n + 2 :=
    fun {x} hx k hk => hn ▸ tangle_lt_of_mem (hd.subset (hk ▸ hx))
  have hs : ∀ {x : End}, x ∈ d.strandEnds →
      (∃ k < n, x = End.tangle k ∧ spliceEnd n i x = End.tangle k) ∨
      (x = End.tangle n ∧ spliceEnd n i x = End.tangle (n + 2 + i)) ∨
      (x = End.tangle (n + 1) ∧ spliceEnd n i x = End.tangle (n + 2 + (1 - i))) ∨
      ((∀ k, x ≠ End.tangle k) ∧ spliceEnd n i x = x) := by
    intro x hx
    rcases x with k | ⟨v, l⟩ | c
    · have := hlt hx k rfl
      rcases (show k < n ∨ k = n ∨ k = n + 1 by omega) with hk | rfl | rfl
      · exact Or.inl ⟨k, hk, rfl, spliceEnd_old (Or.inl hk)⟩
      · exact Or.inr (Or.inl ⟨rfl, spliceEnd_stop k i⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, spliceEnd_start n i⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fun k => Diagram.leg_ne_tangle v l k,
        spliceEnd_leg n i v l⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨fun k => Sum.inr_ne_inl, spliceEnd_cap n i c⟩))
  rcases hs he with ⟨a, ha, rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨a1, e1⟩ <;>
    rcases hs hf with ⟨b, hb, rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨b1, e2⟩ <;>
    replace h := e1.symm.trans (h.trans e2) <;>
    first
      | exact h
      | rfl
      | (have := ChordRel.tangle_inj.1 h; omega)
      | exact absurd h.symm (b1 _)
      | exact absurd h (a1 _)

/-- A renumbered end of a second diagram is not one of the first. -/
theorem not_mem_map_shift_tangle {A : Diagram σ} {k : ℕ} (hk : k < A.ends) (l : List End) :
    End.tangle k ∉ l.map (End.map (· + A.ends) (· + A.vertices.length) (· + A.caps)) := by
  intro h
  obtain ⟨z, -, hz⟩ := List.mem_map.1 h
  rcases z with j | ⟨v, j⟩ | c
  · have : j + A.ends = k := Sum.inl.inj hz
    omega
  · cases hz
  · cases hz

theorem isOut_mapEnds_spliceEnd {d : Diagram Unit} {n i k : ℕ} (hk : k < n) :
    (d.mapEnds (spliceEnd n i)).isOut (End.tangle k) = d.isOut (End.tangle k) := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, Diagram.stops_mapEnds]
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, spliceEnd_old (Or.inl hk)⟩⟩
  obtain ⟨z, hz, e⟩ := List.mem_map.1 h
  exact spliceEnd_eq_old hk (e.trans (spliceEnd_old (Or.inl hk)).symm) ▸ hz

theorem isOut_juxt_left {A b : Diagram Unit} {k : ℕ} (hk : k < A.ends) :
    (juxt A b).isOut (End.tangle k) = A.isOut (End.tangle k) := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, ChordRel.stops_juxt, List.mem_append]
  exact ⟨fun h => h.resolve_right (not_mem_map_shift_tangle hk _), Or.inl⟩

/-- Renaming some ends of the first of two diagrams placed side by side. -/
theorem juxt_mapEnds_spliceEnd (A b : Diagram σ) {n i : ℕ} (hA : A.ends = n + 2) :
    juxt (A.mapEnds (spliceEnd n i)) b = (juxt A b).mapEnds (spliceEnd n i) := by
  have hfix : ∀ e, spliceEnd n i (End.map (· + A.ends) (· + A.vertices.length)
      (· + A.caps) e) =
      End.map (· + A.ends) (· + A.vertices.length) (· + A.caps) e := fun e => by
    rcases e with k | ⟨v, l⟩ | c
    · exact spliceEnd_old (Or.inr (show n + 2 ≤ k + A.ends by omega))
    · exact spliceEnd_leg _ _ _ _
    · exact spliceEnd_cap _ _ _
  simp only [juxt, Diagram.mapEnds, setStrands, strands_mk, ends_mk, vertices_mk, caps_mk,
    loops_mk, chords_mk, List.map_append, List.map_map]
  congr 2
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, hfix]

end Diagram

namespace ChordRel

/-- The closing step that joins the two renamed pieces at the first two ends of a second diagram
with `L` pairs, after `n` ends. -/
def spliceClosing (n L : ℕ) (vs : List Bool) (i : ℕ) : Closing :=
  ⟨[End.tangle (n + 2 + (1 - i)), End.tangle (n + 2 + i)],
    End.map (fun k => if k < n then k else k - 4) id id, n + 2 * L, vs⟩

/-- The ends that the closing step of an insertion at a cut does not join. -/
def spliceRest (n L v : ℕ) : List End :=
  (List.range n).map End.tangle ++
    ((List.range (2 * L)).map fun j => End.tangle (n + 4 + j)) ++ legsOf (List.range v)

/-- The ends of a cut diagram next to a second one, with the two pieces renamed. -/
theorem strandEnds_splice {n L i : ℕ} (hi : i < 2) {A b : Diagram Unit} (hA : A.HasSkeleton)
    (hAc : A.caps = 0) (hAe : A.ends = n + 2) (hb : b.HasSkeleton) (hbc : b.caps = 0)
    (hbe : b.ends = 2 + 2 * L) :
    (juxt (A.mapEnds (spliceEnd n i)) b).strandEnds.Perm
      ([End.tangle (n + 2 + (1 - i)), End.tangle (n + 2 + i)] ++
        [End.tangle (n + 2 + (1 - i)), End.tangle (n + 2 + i)] ++
          spliceRest n L (A.vertices.length + b.vertices.length)) := by
  rw [strandEnds_juxt]
  have hA' : (A.mapEnds (spliceEnd n i)).strandEnds.Perm
      (((List.range n).map End.tangle ++ [End.tangle (n + 2 + i), End.tangle (n + 2 + (1 - i))]) ++
        legsOf (List.range A.vertices.length)) := by
    rw [strandEnds_mapEnds]
    refine (List.Perm.map _ hA).trans (List.Perm.of_eq ?_)
    rw [skeletonEnds_eq, hAc, skelEnds_eq_legsOf, hAe, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, spliceEnd_stop, spliceEnd_start]
    refine congrArg₂ (· ++ ·) ?_ (congrArg (_ :: _ :: ·) ?_)
    · rw [List.map_map]
      exact List.map_congr_left fun k hk => spliceEnd_old (Or.inl (List.mem_range.1 hk))
    · refine (List.map_congr_left fun e he => ?_).trans (List.map_id' _)
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact spliceEnd_leg _ _ _ _
  have hb' : (b.strandEnds.map (End.map (· + (A.mapEnds (spliceEnd n i)).ends)
      (· + (A.mapEnds (spliceEnd n i)).vertices.length)
      (· + (A.mapEnds (spliceEnd n i)).caps))).Perm
      (([End.tangle (n + 2 + (1 - i)), End.tangle (n + 2 + i)] ++
        (List.range (2 * L)).map fun j => End.tangle (n + 4 + j)) ++
        legsOf ((List.range b.vertices.length).map (· + A.vertices.length))) := by
    refine (List.Perm.map _ hb).trans ?_
    rw [skeletonEnds_eq, hbc, skelEnds_eq_legsOf, List.map_append, map_legsOf, hbe,
      List.range_add, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
    refine List.Perm.append_right _ (List.Perm.append ?_ (List.Perm.of_eq ?_))
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · refine List.Perm.trans (List.Perm.of_eq ?_) (List.Perm.swap _ _ _)
        simp [List.range_succ, Diagram.mapEnds, setStrands, hAe, End.map, End.tangle, Nat.add_comm]
      · refine List.Perm.of_eq ?_
        simp [List.range_succ, Diagram.mapEnds, setStrands, hAe, End.map, End.tangle, Nat.add_comm]
    · refine List.map_congr_left fun j _ => ?_
      show End.tangle (2 + j + A.ends) = _
      exact congrArg End.tangle (by omega)
  refine (hA'.append hb').trans ?_
  rw [spliceRest, legsOf_range_add, List.perm_iff_count]
  intro e
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- **The closing step of an insertion at a cut closes.** -/
theorem joinsAt_splice {n L i : ℕ} (hi : i < 2) {A b : Diagram Unit} (hA : A.HasSkeleton)
    (hAc : A.caps = 0) (hAe : A.ends = n + 2) (hAs : A.isOut (End.tangle n) = true)
    (hAt : A.isOut (End.tangle (n + 1)) = false) (hb : b.HasSkeleton) (hbc : b.caps = 0)
    (hbe : b.ends = 2 + 2 * L) (hbi : b.isOut (End.tangle i) = false)
    (hbj : b.isOut (End.tangle (1 - i)) = true) :
    JoinsAt (spliceClosing n L (A.vertices ++ b.vertices) i) (A.mapEnds (spliceEnd n i)) b := by
  have hstart : ∀ {d : Diagram Unit}, d.HasSkeleton → ∀ {k}, k < d.ends →
      d.isOut (End.tangle k) = false → End.tangle k ∈ d.starts := fun {d} hd {k} hk ho => by
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1
      ((hd : d.strandEnds.Perm _).symm.subset (mem_skeletonEnds_tangle hk))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · exact List.mem_map.2 ⟨s, hs, he.symm⟩
    · rw [isOut_iff.2 (List.mem_map.2 ⟨s, hs, he.symm⟩)] at ho
      cases ho
  refine joinsAt_of (R := spliceRest n L (A.vertices.length + b.vertices.length)) ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · simp [spliceClosing, tangle_inj]
    omega
  · intro e he
    simp only [spliceClosing, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [starts_juxt, stops_juxt, starts_mapEnds, stops_mapEnds]
    rcases he with rfl | rfl
    · exact ⟨List.mem_append_left _ (List.mem_map.2 ⟨_, hstart hA (by omega) hAt,
          spliceEnd_start n i⟩),
        List.mem_append_right _ (List.mem_map.2 ⟨_, isOut_iff.1 hbj, congrArg End.tangle
          (show 1 - i + A.ends = _ by omega)⟩)⟩
    · exact ⟨List.mem_append_right _ (List.mem_map.2 ⟨_, hstart hb (by omega) hbi,
          congrArg End.tangle (show i + A.ends = _ by omega)⟩),
        List.mem_append_left _ (List.mem_map.2 ⟨_, isOut_iff.1 hAs, spliceEnd_stop n i⟩)⟩
  · intro e he
    simp only [spliceClosing, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      (simp only [spliceRest, List.mem_append, List.mem_map, List.mem_range, tangle_inj, legsOf,
          List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
       rintro ((⟨k, hk, e⟩ | ⟨k, hk, e⟩) | ⟨v, -, e | e | e⟩) <;>
          first | omega | exact (leg_ne_tangle _ _ _ e.symm).elim)
  · exact strandEnds_splice hi hA hAc hAe hb hbc hbe
  · refine List.Perm.of_eq ?_
    show (spliceRest n L _).map (spliceClosing n L _ i).ren =
      skelEnds (n + 2 * L) (A.vertices ++ b.vertices).length
        ((A.mapEnds (spliceEnd n i)).caps + b.caps)
    rw [show (A.mapEnds (spliceEnd n i)).caps = 0 from hAc, hbc, skelEnds_eq_legsOf,
      List.length_append, List.range_add, spliceRest, List.map_append, List.map_append,
      List.map_append, List.map_map, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
      (List.map_congr_left fun k hk => ?_) (List.map_congr_left fun j _ => ?_))
      ((List.map_congr_left fun e he => ?_).trans (List.map_id' _))
    · exact congrArg End.tangle (if_pos (List.mem_range.1 hk))
    · exact congrArg End.tangle ((if_neg (by omega)).trans (show n + 4 + j - 4 = n + j by omega))
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> rfl
  · simp [spliceClosing, Diagram.mapEnds, setStrands]
  · intro v l hv
    refine ⟨rfl, List.mem_append_right _ ?_⟩
    rw [leg_mem_legsOf, List.mem_range]
    exact hv

/-- The two diagrams of an insertion at a cut: the first has `n` ends and the pair of the cut,
the second the two joined ends and `L` pairs. -/
structure Spliceable (n L i : ℕ) (A b : Diagram Unit) : Prop where
  lt : i < 2
  fst : A.HasSkeleton
  capsFst : A.caps = 0
  endsFst : A.ends = n + 2
  stopFst : A.isOut (End.tangle n) = true
  startFst : A.isOut (End.tangle (n + 1)) = false
  snd : b.HasSkeleton
  capsSnd : b.caps = 0
  endsSnd : b.ends = 2 + 2 * L
  inSnd : b.isOut (End.tangle i) = false
  outSnd : b.isOut (End.tangle (1 - i)) = true

namespace Spliceable

variable {n L i : ℕ} {A b A' b' : Diagram Unit}

/-- Only the skeleta matter. -/
theorem congr (h : Spliceable n L i A b) (hA : SameEdges A A') (hb : SameEdges b b') :
    Spliceable n L i A' b' :=
  ⟨h.lt, StickShape.hasSkeleton_of_sameEdges hA h.fst, hA.2.2.1.trans h.capsFst,
    hA.1.trans h.endsFst, (hA.isOut_eq _).trans h.stopFst, (hA.isOut_eq _).trans h.startFst,
    StickShape.hasSkeleton_of_sameEdges hb h.snd, hb.2.2.1.trans h.capsSnd,
    hb.1.trans h.endsSnd, (hb.isOut_eq _).trans h.inSnd, (hb.isOut_eq _).trans h.outSnd⟩

theorem joinsAt (h : Spliceable n L i A b) :
    JoinsAt (spliceClosing n L (A.vertices ++ b.vertices) i) (A.mapEnds (spliceEnd n i)) b :=
  joinsAt_splice h.lt h.fst h.capsFst h.endsFst h.stopFst h.startFst h.snd h.capsSnd h.endsSnd
    h.inSnd h.outSnd

/-- The ends that are not joined stay. -/
theorem stays (h : Spliceable n L i A b) {vs : List Bool} {k : ℕ}
    (hk : k < n ∨ (n + 4 ≤ k ∧ k < n + 4 + 2 * L)) :
    (spliceClosing n L vs i).Stays (End.tangle k)
      (Diagram.juxt (A.mapEnds (spliceEnd n i)) b) := by
  have hi := h.lt
  refine ⟨by simp [spliceClosing, ChordRel.tangle_inj]; omega, fun e he hef he' => ?_⟩
  have hmem : e ∈ (Diagram.juxt (A.mapEnds (spliceEnd n i)) b).strandEnds :=
    (List.mem_append.1 he).elim mem_strandEnds_of_mem_starts mem_strandEnds_of_mem_stops
  have hR := (strandEnds_splice h.lt h.fst h.capsFst h.endsFst h.snd h.capsSnd
    h.endsSnd).subset hmem
  rw [List.mem_append] at hR
  rcases hR with hR | hR
  · exact absurd (by
      rcases List.mem_append.1 hR with h | h <;> simpa [spliceClosing] using h) hef
  · simp only [spliceRest, List.mem_append, List.mem_map, List.mem_range] at hR
    rcases hR with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hR
    · have h' : (if j < n then j else j - 4) = (if k < n then k else k - 4) := Sum.inl.inj he'
      rw [if_pos hj] at h'
      exact congrArg End.tangle (by split_ifs at h' <;> omega)
    · have h' : (if n + 4 + j < n then n + 4 + j else n + 4 + j - 4) =
          (if k < n then k else k - 4) := Sum.inl.inj he'
      rw [if_neg (by omega)] at h'
      exact congrArg End.tangle (by split_ifs at h' <;> omega)
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> cases he'

/-- The pairs of the second diagram follow the ends of the first. -/
theorem tangle_not_mem (h : Spliceable n L i A b) {q : ℕ} (hq : n + 4 ≤ q) :
    End.tangle q ∉ (A.mapEnds (spliceEnd n i)).strandEnds := fun hm => by
  have hi := h.lt
  rw [strandEnds_mapEnds] at hm
  obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
  rcases x with j | ⟨u, l⟩ | c
  · have hj : j < n + 2 := h.endsFst ▸ tangle_lt_of_mem (h.fst.subset hx)
    rcases (show j < n ∨ j = n ∨ j = n + 1 by omega) with hj | rfl | rfl
    · replace hxe := (spliceEnd_old (Or.inl hj)).symm.trans hxe
      have := ChordRel.tangle_inj.1 hxe
      omega
    · replace hxe := (spliceEnd_stop _ i).symm.trans hxe
      have := ChordRel.tangle_inj.1 hxe
      omega
    · replace hxe := (spliceEnd_start n i).symm.trans hxe
      have := ChordRel.tangle_inj.1 hxe
      omega
  · exact Diagram.leg_ne_tangle _ _ _ ((spliceEnd_leg n i u l).symm.trans hxe)
  · rw [spliceEnd_cap] at hxe
    cases hxe

theorem shift_tangle (h : Spliceable n L i A b) (q : ℕ) :
    End.map (· + (A.mapEnds (spliceEnd n i)).ends)
      (· + (A.mapEnds (spliceEnd n i)).vertices.length)
      (· + (A.mapEnds (spliceEnd n i)).caps) (End.tangle q) = End.tangle (q + (n + 2)) := by
  show End.tangle (q + A.ends) = _
  rw [h.endsFst]

theorem wenFree_finish (hA : A.WenFree) (hb : b.WenFree) (P : Closing) (f : End → End) :
    (P.finish (Diagram.juxt (A.mapEnds f) b)).WenFree := fun h => by
  rcases List.mem_append.1 ((marks_juxt_perm _ _).subset ((P.marks_finish_perm _).subset h))
    with h | h
  · exact hA (marks_mapEnds' f A ▸ h)
  · obtain ⟨z, hz, hze⟩ := List.mem_map.1 h
    exact hb ((Mark.map_eq_wen _ z).1 hze ▸ hz)

end Spliceable

end ChordRel

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- The disjoint union with the sum over the directions of the chords of a second diagram is the
sum over the directions of these chords in the juxtaposition. -/
theorem juxt_mk_orientSum {A b : Diagram Unit} (hA : A.Valid) (hb : b.Valid) :
    juxt K true (of K true A) (mk K true (Orientation.orientSum K b)) =
      ∑ T ∈ (shiftedChords A b).powerset,
        of K true ((Diagram.juxt A b).mapMarks (flipMark T)) := by
  rw [Orientation.mk_orientSum, map_sum]
  unfold shiftedChords
  rw [Finset.powerset_image, Finset.sum_image fun s _ t _ h =>
    Finset.image_injective (add_left_injective A.chords.length) h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [juxt_of K true hA (Orientation.valid_flip hb T)]
  rw [StickShape.juxt_mapMarks_flipMark hA]

/-- A slide across two ends that a closing step keeps is a slide of the result. -/
theorem toOpened_slide_finish {P : Closing} {C : Diagram Unit} (hC : P.Ready C) {k k' : ℕ}
    {m : Mark} (hs : P.Stays (End.tangle k) C) (hs' : P.Stays (End.tangle (k + 1)) C)
    (hr : P.ren (End.tangle k) = End.tangle k')
    (hr' : P.ren (End.tangle (k + 1)) = End.tangle (k' + 1))
    (h1 : C.isOut (End.tangle k) = true) (h2 : C.isOut (End.tangle (k + 1)) = false)
    (h0 : 0 < k') (hk : k' + 2 ≤ P.ends) (he : Even (P.ends - k'))
    (hv : (P.finish (appendAt (End.tangle k) m C)).Valid)
    (hw : (P.finish (appendAt (End.tangle k) m C)).WenFree) :
    toOpened K (of K true (P.finish (appendAt (End.tangle k) m C))) =
      toOpened K (of K true (P.finish (prependAt (End.tangle (k + 1)) m C))) := by
  rw [Closing.finish_appendAt hC hs, hr] at hv hw ⊢
  rw [Closing.finish_prependAt hC hs', hr']
  refine toOpened_slide_of_appendAt K hv hw h0 hk he ?_ ?_
  · rw [← hr, Closing.isOut_finish hC hs, h1]
  · rw [← hr', Closing.isOut_finish hC hs', h2]

variable {n L i : ℕ} {A E b : Diagram Unit} {m : Mark}

/-- A slide of the first input of an insertion at a cut survives. -/
theorem toOpened_splice_slide_fst (h : Spliceable n L i E b) {k : ℕ} (h0 : 0 < k)
    (hk : k + 2 ≤ n) (hev : Even (n - k)) (h1 : E.isOut (End.tangle k) = true)
    (h2 : E.isOut (End.tangle (k + 1)) = false)
    (hv : ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
      (Diagram.juxt ((appendAt (End.tangle k) m E).mapEnds (spliceEnd n i)) b)).Valid)
    (hw : ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
      (Diagram.juxt ((appendAt (End.tangle k) m E).mapEnds (spliceEnd n i)) b)).WenFree) :
    toOpened K (of K true ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
      (Diagram.juxt ((appendAt (End.tangle k) m E).mapEnds (spliceEnd n i)) b))) =
    toOpened K (of K true ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
      (Diagram.juxt ((prependAt (End.tangle (k + 1)) m E).mapEnds (spliceEnd n i)) b))) := by
  have hEe := h.endsFst
  have c1 : Diagram.juxt ((appendAt (End.tangle k) m E).mapEnds (spliceEnd n i)) b =
      appendAt (End.tangle k) m (Diagram.juxt (E.mapEnds (spliceEnd n i)) b) := by
    rw [mapEnds_appendAt (fun e _ he => spliceEnd_eq_old (by omega) he),
      spliceEnd_old (Or.inl (by omega)), juxt_appendAt ?_]
    exact not_mem_map_shift_tangle (show k < E.ends by omega) _
  have c2 : Diagram.juxt ((prependAt (End.tangle (k + 1)) m E).mapEnds (spliceEnd n i)) b =
      prependAt (End.tangle (k + 1)) m (Diagram.juxt (E.mapEnds (spliceEnd n i)) b) := by
    rw [mapEnds_prependAt (fun e _ he => spliceEnd_eq_old (by omega) he),
      spliceEnd_old (Or.inl (by omega)), juxt_prependAt ?_]
    exact not_mem_map_shift_tangle (show k + 1 < E.ends by omega) _
  rw [c1] at hv hw
  rw [c1, c2]
  have hiso : ∀ q < n, (Diagram.juxt (E.mapEnds (spliceEnd n i)) b).isOut (End.tangle q) =
      E.isOut (End.tangle q) := fun q hq => by
    rw [isOut_juxt_left (A := E.mapEnds _) (show q < E.ends by omega),
      isOut_mapEnds_spliceEnd hq]
  refine toOpened_slide_finish h.joinsAt.ready (h.stays (Or.inl (by omega)))
    (h.stays (Or.inl (by omega))) (congrArg End.tangle (if_pos (by omega)))
    (congrArg End.tangle (if_pos (by omega))) (by rw [hiso k (by omega), h1])
    (by rw [hiso _ (by omega), h2]) h0 (show k + 2 ≤ n + 2 * L by omega) ?_ hv hw
  show Even (n + 2 * L - k)
  rw [Nat.even_iff] at hev ⊢
  omega

/-- A slide of the second input of an insertion at a cut survives. -/
theorem toOpened_splice_slide_snd (h : Spliceable n L i A E) (hn : 0 < n) {k : ℕ} (h0 : 0 < k)
    (hk : k + 2 ≤ E.ends) (hev : Even (E.ends - k)) (h1 : E.isOut (End.tangle k) = true)
    (h2 : E.isOut (End.tangle (k + 1)) = false)
    (hv : ((spliceClosing n L (A.vertices ++ E.vertices) i).finish
      (Diagram.juxt (A.mapEnds (spliceEnd n i)) (appendAt (End.tangle k) m E))).Valid)
    (hw : ((spliceClosing n L (A.vertices ++ E.vertices) i).finish
      (Diagram.juxt (A.mapEnds (spliceEnd n i)) (appendAt (End.tangle k) m E))).WenFree) :
    toOpened K (of K true ((spliceClosing n L (A.vertices ++ E.vertices) i).finish
      (Diagram.juxt (A.mapEnds (spliceEnd n i)) (appendAt (End.tangle k) m E)))) =
    toOpened K (of K true ((spliceClosing n L (A.vertices ++ E.vertices) i).finish
      (Diagram.juxt (A.mapEnds (spliceEnd n i)) (prependAt (End.tangle (k + 1)) m E)))) := by
  have hEe := h.endsSnd
  rw [hEe, Nat.even_iff] at hev
  have hk2 : 2 ≤ k := by omega
  set A' := A.mapEnds (spliceEnd n i)
  have hsh := h.shift_tangle
  have c1 : Diagram.juxt A' (appendAt (End.tangle k) m E) =
      appendAt (End.tangle (k + (n + 2))) (Mark.map (· + A'.chords.length) m)
        (Diagram.juxt A' E) := by
    rw [juxt_appendAt_right (fun hm => h.tangle_not_mem (q := k + (n + 2)) (by omega)
      (hsh k ▸ mem_strandEnds_of_mem_stops hm)), hsh]
  have c2 : Diagram.juxt A' (prependAt (End.tangle (k + 1)) m E) =
      prependAt (End.tangle (k + (n + 2) + 1)) (Mark.map (· + A'.chords.length) m)
        (Diagram.juxt A' E) := by
    rw [juxt_prependAt_right (fun hm => h.tangle_not_mem (q := k + 1 + (n + 2)) (by omega)
      (hsh (k + 1) ▸ mem_strandEnds_of_mem_starts hm)), hsh,
      show k + 1 + (n + 2) = k + (n + 2) + 1 by omega]
  rw [c1] at hv hw
  rw [c1, c2]
  have hiso : ∀ q, 2 ≤ q → (Diagram.juxt A' E).isOut (End.tangle (q + (n + 2))) =
      E.isOut (End.tangle q) := fun q hq => by
    rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_juxt, List.mem_append]
    constructor
    · rintro (hm | hm)
      · exact absurd (mem_strandEnds_of_mem_stops hm) (h.tangle_not_mem (by omega))
      · obtain ⟨z, hz, hze⟩ := List.mem_map.1 hm
        exact Diagram.shift_injective _ _ _ (hze.trans (hsh q).symm) ▸ hz
    · exact fun hm => Or.inr (List.mem_map.2 ⟨_, hm, hsh q⟩)
  refine toOpened_slide_finish h.joinsAt.ready (k' := n + (k - 2)) (h.stays (Or.inr (by omega)))
    (h.stays (Or.inr (by omega))) (congrArg End.tangle ((if_neg (by omega)).trans (by omega)))
    (congrArg End.tangle ((if_neg (by omega)).trans (by omega))) (by rw [hiso k hk2, h1])
    (by rw [show k + (n + 2) + 1 = k + 1 + (n + 2) by omega, hiso (k + 1) (by omega), h2])
    (by omega) (show n + (k - 2) + 2 ≤ n + 2 * L by omega) ?_ hv hw
  show Even (n + 2 * L - (n + (k - 2)))
  rw [Nat.even_iff]
  omega

/-- **A slide across the piece inserted at a cut survives**, for an image under `α`. -/
theorem toOpened_splice_slide_new (h : Spliceable n L i E b) (hn : 0 < n) (hb : b.Valid)
    (hbw : b.WenFree)
    (hp : ∀ j < L, b.isOut (End.tangle (2 + 2 * j)) = true ∧
      b.isOut (End.tangle (2 + 2 * j + 1)) = false)
    (hv : ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
      (Diagram.juxt ((appendAt (End.tangle n) m E).mapEnds (spliceEnd n i)) b)).Valid)
    (hw : ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
      (Diagram.juxt ((appendAt (End.tangle n) m E).mapEnds (spliceEnd n i)) b)).WenFree) :
    toOpened K (flipSum K true (shiftedChords E b)
      ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
        (Diagram.juxt ((appendAt (End.tangle n) m E).mapEnds (spliceEnd n i)) b))) =
    toOpened K (flipSum K true (shiftedChords E b)
      ((spliceClosing n L (E.vertices ++ b.vertices) i).finish
        (Diagram.juxt ((prependAt (End.tangle (n + 1)) m E).mapEnds (spliceEnd n i)) b))) := by
  have hi := h.lt
  set P := spliceClosing n L (E.vertices ++ b.vertices) i with hP
  set A' := E.mapEnds (spliceEnd n i) with hA'
  set x := End.tangle (n + 2 + i) with hx'
  set y := End.tangle (n + 2 + (1 - i)) with hy'
  have hsh := h.shift_tangle
  have hμn : ∀ e ∈ E.stops, spliceEnd n i e = spliceEnd n i (End.tangle n)
      → e = End.tangle n :=
    fun e he he' => spliceEnd_inj hi h.fst h.endsFst (mem_strandEnds_of_mem_stops he)
      (mem_strandEnds_of_mem_stops (isOut_iff.1 h.stopFst)) he'
  have hμn' : ∀ e ∈ E.starts, spliceEnd n i e = spliceEnd n i (End.tangle (n + 1)) →
      e = End.tangle (n + 1) :=
    fun e he he' => spliceEnd_inj hi h.fst h.endsFst (mem_strandEnds_of_mem_starts he)
      (h.fst.symm.subset (mem_skeletonEnds_tangle (by rw [h.endsFst]; omega))) he'
  have hbi : End.tangle i ∉ b.stops := fun hm => by
    rw [← isOut_iff, h.inSnd] at hm
    cases hm
  have hbj : End.tangle (1 - i) ∉ b.starts := fun hm =>
    HasSkeleton.not_mem_stops h.snd hm (isOut_iff.1 h.outSnd)
  have hix : x = End.tangle (i + (n + 2)) := congrArg End.tangle (by omega)
  have hjy : y = End.tangle (1 - i + (n + 2)) := congrArg End.tangle (by omega)
  set C := Diagram.juxt A' b with hC
  have c1 : Diagram.juxt ((appendAt (End.tangle n) m E).mapEnds (spliceEnd n i)) b =
      appendAt x m C := by
    rw [mapEnds_appendAt hμn, spliceEnd_stop, juxt_appendAt ?_]
    intro hm
    obtain ⟨z, hz, hze⟩ := List.mem_map.1 hm
    exact hbi (Diagram.shift_injective _ _ _ (hze.trans (hix.trans (hsh i).symm)) ▸ hz)
  have c2 : Diagram.juxt ((prependAt (End.tangle (n + 1)) m E).mapEnds (spliceEnd n i)) b =
      prependAt y m C := by
    rw [mapEnds_prependAt hμn', spliceEnd_start, juxt_prependAt ?_]
    intro hm
    obtain ⟨z, hz, hze⟩ := List.mem_map.1 hm
    exact hbj (Diagram.shift_injective _ _ _ (hze.trans (hjy.trans (hsh (1 - i)).symm)) ▸ hz)
  rw [c1] at hv hw
  rw [c1, c2]
  have hr := h.joinsAt.ready
  have hxs : x ∈ C.stops := by
    rw [hC, stops_juxt, stops_mapEnds]
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, isOut_iff.1 h.stopFst, spliceEnd_stop n i⟩)
  have hmQ : m ∈ (P.finish (appendAt x m C)).marks := by
    refine (P.marks_finish_perm _).mem_iff.2 ?_
    exact (marks_appendAt_perm hr.2.1 hxs m).mem_iff.2 List.mem_cons_self
  have hQC : (P.finish (appendAt x m C)).bindMarks (rmF m) = P.finish C := by
    rw [← Closing.finish_bindMarks]
    refine congrArg P.finish (bindMarks_appendAt_rmF ?_ x)
    have hc : (appendAt x m C).marks.count m = 1 := by
      rw [← (P.marks_finish_perm _).count_eq]
      exact count_marks_of_valid hv (fun e => hw (e ▸ hmQ)) hmQ
    rw [(marks_appendAt_perm hr.2.1 hxs m).count_eq, List.count_cons_self] at hc
    exact List.count_eq_zero.1 (Nat.succ.inj hc)
  have hren : ∀ q, n + 4 ≤ q → P.ren (End.tangle q) = End.tangle (q - 4) := fun q hq =>
    congrArg End.tangle (if_neg (by omega))
  have hA'e : (E.mapEnds (spliceEnd n i)).ends = n + 2 := h.endsFst
  have hbnd := toOpened_flipSum_boundary (K := K) (e := 2) (L := L) h.joinsAt hb h.capsSnd hbw
    hv hw hmQ hQC h.endsSnd (fun j hj => ⟨(hp j hj).1, (hp j hj).2,
      h.stays (Or.inr (by omega)), h.stays (Or.inr (by omega)), n + 2 * j,
      by rw [hren _ (by omega)]; exact congrArg End.tangle (by omega),
      by rw [hren _ (by omega)]; exact congrArg End.tangle (by omega),
      by omega, show n + 2 * j + 2 ≤ n + 2 * L by omega,
      show Even (n + 2 * L - (n + 2 * j)) from ⟨L - j, by omega⟩⟩)
    (fun q hq hm => h.tangle_not_mem (q := q) (by omega) hm)
  have hbs : End.tangle i ∈ b.starts := by
    obtain ⟨s, hs, he⟩ := List.mem_flatMap.1
      (h.snd.symm.subset (mem_skeletonEnds_tangle (show i < b.ends by rw [h.endsSnd]; omega)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · exact List.mem_map.2 ⟨s, hs, he.symm⟩
    · exact absurd (List.mem_map.2 ⟨s, hs, he.symm⟩) hbi
  set S := shiftedChords E b
  set φ := fun X : Diagram Unit => toOpened K (flipSum K true S (P.finish X))
  set Ls := b.strands.map fun s => (End.map (· + A'.ends) (· + A'.vertices.length)
    (· + A'.caps) s.1,
    s.2.1.map (Mark.map (· + A'.chords.length)),
    End.map (· + A'.ends) (· + A'.vertices.length) (· + A'.caps) s.2.2)
  have hLx : x ∈ Ls.map fun s => s.1 := by
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 hbs
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem hs, by
      show End.map _ _ _ s.1 = x
      rw [hse, hsh, hix]⟩
  have hLy : y ∉ Ls.map fun s => s.1 := by
    intro hm
    obtain ⟨s, hs, hse⟩ := List.mem_map.1 hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    refine hbj (List.mem_map.2 ⟨t, ht, ?_⟩)
    exact Diagram.shift_injective _ _ _ (hse.trans (hjy.trans (hsh _).symm))
  have hsum : φ (prependAt x m C) + -φ (appendAt y m C) = 0 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.cons_append, hA'e] at hbnd
    have hx : atEnd φ Ls m C (End.tangle (i + (n + 2))) = φ (prependAt x m C) := by
      rw [← hix]
      exact if_pos hLx
    have hy : atEnd φ Ls m C (End.tangle (1 - i + (n + 2))) = -φ (appendAt y m C) := by
      rw [← hjy]
      exact if_neg hLy
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [← hx, ← hy]
      exact hbnd
    · rw [← hx, ← hy, add_comm]
      exact hbnd
  have hfx : x ∈ P.fused := by simp [hP, spliceClosing, x]
  have hfy : y ∈ P.fused := by simp [hP, spliceClosing, y]
  refine (congrArg (toOpened K)
    (flipSum_of_relisted S (Closing.relisted_finish_appendAt_prependAt hr hfx m))).trans ?_
  refine Eq.trans ?_ (congrArg (toOpened K)
    (flipSum_of_relisted S (Closing.relisted_finish_appendAt_prependAt hr hfy m)))
  exact add_neg_eq_zero.1 hsum

/-- The closing step of an insertion at a cut is linear on the diagrams of one skeleton. -/
theorem exists_spliceMap {A₀ F : Diagram Unit} (h : Spliceable n L i A₀ F) :
    ∃ Φ : Raw K true →ₗ[K] Raw K true, ∀ d : Diagram Unit, d.Valid →
      SameEdges (Diagram.juxt A₀ F) d →
      Φ (of K true d) = of K true ((spliceClosing n L (A₀.vertices ++ F.vertices) i).finish
          (d.mapEnds (spliceEnd n i))) ∧
        ((spliceClosing n L (A₀.vertices ++ F.vertices) i).finish
          (d.mapEnds (spliceEnd n i))).Valid := by
  set μ := spliceEnd n i with hμ
  set P := spliceClosing n L (A₀.vertices ++ F.vertices) i with hP
  have hJ₀ : JoinsAt P (A₀.mapEnds μ) F := h.joinsAt
  have hj₀ : Diagram.juxt (A₀.mapEnds μ) F = (Diagram.juxt A₀ F).mapEnds μ :=
    juxt_mapEnds_spliceEnd A₀ F h.endsFst
  exact exists_closing_desc (K := K) (G := Diagram.juxt A₀ F)
    (show A₀.caps + F.caps = 0 by rw [h.capsFst, h.capsSnd]) μ P (hj₀ ▸ hJ₀.ready)
    (by simp [hP, spliceClosing, Diagram.juxt])
    (R := spliceRest n L (A₀.vertices.length + F.vertices.length))
    (by
      rw [← hj₀]
      exact strandEnds_splice h.lt h.fst h.capsFst h.endsFst h.snd h.capsSnd h.endsSnd)
    (by
      have hsk := strandEnds_foldr_fuse hJ₀.ready.2.2.1 hJ₀.ready.1 hJ₀.ready.2.1
        hJ₀.ready.2.2.2
        (strandEnds_splice h.lt h.fst h.capsFst h.endsFst h.snd h.capsSnd h.endsSnd)
      have h' := hJ₀.skeleton
      replace h' : (P.finish (Diagram.juxt (A₀.mapEnds μ) F)).strandEnds.Perm _ := h'
      rw [skeletonEnds_eq, Closing.caps_finish,
        show (Diagram.juxt (A₀.mapEnds μ) F).caps = 0 by
          show A₀.caps + F.caps = 0
          rw [h.capsFst, h.capsSnd],
        show (P.finish (Diagram.juxt (A₀.mapEnds μ) F)).strandEnds =
          (P.fused.foldr Diagram.fuse (Diagram.juxt (A₀.mapEnds μ) F)).strandEnds.map P.ren from
            strandEnds_mapEnds _ _] at h'
      exact (hsk.map P.ren).symm.trans h')
    (fun v l _ => by
      refine ⟨spliceEnd_leg _ _ _ _, rfl, ?_, fun e _ h => ?_, fun e _ _ h => ?_⟩
      · simp [hP, spliceClosing, Diagram.leg_ne_tangle]
      · unfold μ spliceEnd at h
        split_ifs at h
        · exact absurd h.symm (Diagram.leg_ne_tangle v l _)
        · exact absurd h.symm (Diagram.leg_ne_tangle v l _)
        · exact h
      · generalize μ e = z at h ⊢
        rcases z with k | ⟨u, l'⟩ | c
        · exact absurd h.symm (Diagram.leg_ne_tangle v l _)
        · exact h
        · exact absurd h fun e => by cases e)

/-- The map of a closing step on an image under `α`. -/
theorem spliceMap_orientSum {A₀ F X β : Diagram Unit} {Φ : Raw K true →ₗ[K] Raw K true}
    {P : Closing} {f : End → End}
    (hΦ : ∀ d : Diagram Unit, d.Valid → SameEdges (Diagram.juxt A₀ F) d →
      Φ (of K true d) = of K true (P.finish (d.mapEnds f)) ∧ (P.finish (d.mapEnds f)).Valid)
    (hX : X.Valid) (hβ : β.Valid) (hXs : SameEdges A₀ X) (hβs : SameEdges F β) :
    toOpened K (Φ (juxt K true (of K true X) (mk K true (Orientation.orientSum K β)))) =
      toOpened K (flipSum K true (shiftedChords X β)
        (P.finish ((Diagram.juxt X β).mapEnds f))) := by
  rw [juxt_mk_orientSum hX hβ, map_sum, flipSum,
    if_pos (hΦ _ (hX.juxt hβ) (hXs.juxt hβs)).2]
  refine congrArg (toOpened K) (Finset.sum_congr rfl fun T _ => ?_)
  rw [(hΦ _ (Orientation.valid_flip (hX.juxt hβ) T)
    ((hXs.juxt hβs).trans (sameEdges_mapMarks _ _))).1]
  refine congrArg (of K true) ?_
  rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, ← bindMarks_mapEnds,
    Closing.finish_bindMarks]

/-- **Inserting at a cut.** The diagrams on the skeleton of `G` cut at `ε`, joined to the first
two ends of those on the skeleton of `F`, give a bilinear map on the diagrams with the closed
components cut open. -/
theorem exists_openedSplice {G F : Diagram Unit} (hG : G.Valid) (hGc : G.caps = 0)
    (hn : 0 < G.ends) {ε : End} (hε : (G.strandAt ε).isSome) (hF : F.Valid) (hFc : F.caps = 0)
    (hi : i < 2) (hFe : F.ends = 2 + 2 * L) (hFi : F.isOut (End.tangle i) = false)
    (hFj : F.isOut (End.tangle (1 - i)) = true)
    (hFp : ∀ j < L, F.isOut (End.tangle (2 + 2 * j)) = true ∧
      F.isOut (End.tangle (2 + 2 * j + 1)) = false) :
    ∃ (B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K)
      (J : Raw K true →ₗ[K] Opened K →ₗ[K] Opened K),
      (∀ A E : Diagram Unit, A.Valid → E.Valid → A.WenFree → E.WenFree →
        SameEdges (openEdge ε G) A → SameEdges F E →
        J (of K true A) (toOpened K (of K true E)) = toOpened K (of K true
          ((spliceClosing G.ends L (G.vertices ++ F.vertices) i).finish
            ((Diagram.juxt A E).mapEnds (spliceEnd G.ends i))))) ∧
      (∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges G D → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ D.chords = []) →
          B (toOpened K (of K true D)) y = J (of K true (openEdge ε D)) y) ∧
      ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges (openEdge ε G) D → ∀ y : Opened K,
        (y ∈ LinearMap.range (openedAlpha K) ∨ D.chords = []) →
          B (toOpened K (rewire K true (glueLastWiring _ _ (isGlueLast_append G.boundary))
            (of K true D))) y = J (of K true D) y := by
  set n := G.ends with hndef
  obtain ⟨hA₀, hA₀b⟩ := hG.openEdge hε
  set A₀ := openEdge ε G with hA₀def
  have hA₀e : A₀.ends = n + 2 := by
    rw [← length_boundary, hA₀b, List.length_append, length_boundary]
    rfl
  have hv₀ : A₀.vertices = G.vertices := vertices_openEdge ε G
  have hA₀o : ∀ k < n + 2, A₀.isOut (End.tangle k) =
      (G.boundary ++ [true, false]).getD k false :=
    fun k hk => by rw [← getD_boundary (hA₀e ▸ hk), hA₀b]
  have h₀ : Spliceable n L i A₀ F := by
    refine ⟨hi, hA₀.1, (caps_openEdge ε G).trans hGc, hA₀e, ?_, ?_,
      hF.1, hFc, hFe, hFi, hFj⟩
    · rw [hA₀o n (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]),
        length_boundary, ← hndef, Nat.sub_self]
      rfl
    · rw [hA₀o _ (by omega), List.getD_append_right _ _ _ _ (by rw [length_boundary]; omega),
        length_boundary, ← hndef, Nat.add_sub_cancel_left]
      rfl
  obtain ⟨Φ, hΦ⟩ := exists_spliceMap (K := K) h₀
  rw [hv₀] at hΦ
  -- the map on two diagrams on the two skeleta
  have hQ : ∀ {A E : Diagram Unit}, A.Valid → E.Valid → SameEdges A₀ A → SameEdges F E →
      (toOpened K ∘ₗ Φ) (juxt K true (of K true A) (of K true E)) = toOpened K (of K true
        ((spliceClosing n L (G.vertices ++ F.vertices) i).finish
          (Diagram.juxt (A.mapEnds (spliceEnd n i)) E))) ∧
      ((spliceClosing n L (G.vertices ++ F.vertices) i).finish
        (Diagram.juxt (A.mapEnds (spliceEnd n i)) E)).Valid := by
    intro A E hA hE hAs hEs
    rw [juxt_mapEnds_spliceEnd A E (hAs.1.trans hA₀e), LinearMap.comp_apply,
      juxt_of K true hA hE, (hΦ _ (hA.juxt hE) (hAs.juxt hEs)).1]
    exact ⟨rfl, (hΦ _ (hA.juxt hE) (hAs.juxt hEs)).2⟩
  have hvs : ∀ {A E : Diagram Unit}, SameEdges A₀ A → SameEdges F E →
      G.vertices ++ F.vertices = A.vertices ++ E.vertices := fun hA hE => by
    rw [hA.2.1, hE.2.1, hv₀]
  refine Exists.elim (exists_openedBinary (F := F) hG hε (toOpened K ∘ₗ Φ) ?hfst ?hsnd ?hnew)
    fun B hB => ?hmain
  case hmain =>
    obtain ⟨J, hJ1, hJ2⟩ := hB
    refine ⟨B, J, fun A E hA hE hAw hEw hAs hEs => ?_, hJ2⟩
    rw [hJ1 A E hA hE hAw hEw hAs hEs, (hQ hA hE hAs hEs).1,
      juxt_mapEnds_spliceEnd A E (hAs.1.trans hA₀e)]
  case hfst =>
    intro E b hb hbw hbF hE k h0 hk hev h1 h2 m hv hw
    have h := h₀.congr hE hbF
    have hm := hE.trans (sameEdges_appendAt (End.tangle k) m E)
    have e1 : E.isOut (End.tangle k) = true := by
      rw [hE.isOut_eq, isOut_openEdge_tangle hG hε (by omega), h1]
    have e2 : E.isOut (End.tangle (k + 1)) = false := by
      rw [hE.isOut_eq, isOut_openEdge_tangle hG hε (by omega), h2]
    have hvp := StickShape.valid_prependAt_of_appendAt h.fst e1 e2 (by rw [h.endsFst]; omega) hv
    obtain ⟨a1, a2⟩ := hQ hv hb hm hbF
    rw [a1, (hQ hvp hb (hE.trans (sameEdges_prependAt _ m E)) hbF).1]
    rw [hvs hE hbF] at a2 ⊢
    exact toOpened_splice_slide_fst h h0 hk hev e1 e2 a2 (Spliceable.wenFree_finish hw hbw _ _)
  case hsnd =>
    intro A E hA hAw hAs hE k h0 hk hev h1 h2 m hv hw
    have h := h₀.congr hAs hE
    have hm := hE.trans (sameEdges_appendAt (End.tangle k) m E)
    have e1 : E.isOut (End.tangle k) = true := by rw [hE.isOut_eq, h1]
    have e2 : E.isOut (End.tangle (k + 1)) = false := by rw [hE.isOut_eq, h2]
    have hvp := StickShape.valid_prependAt_of_appendAt h.snd e1 e2 (by rw [hE.1]; omega) hv
    obtain ⟨a1, a2⟩ := hQ hA hv hAs hm
    rw [a1, (hQ hA hvp hAs (hE.trans (sameEdges_prependAt _ m E))).1]
    rw [hvs hAs hE] at a2 ⊢
    exact toOpened_splice_slide_snd h hn h0 (by rw [hE.1]; exact hk) (by rw [hE.1]; exact hev)
      e1 e2 a2 (Spliceable.wenFree_finish hAw hw _ _)
  case hnew =>
    intro E b hbF hE m hv hw
    have hbw : (openLoops (toFoam b.1)).WenFree :=
      wenFree_openLoops (wenFree_toFoam fun h => b.2.ne_wen h rfl)
    have hβv : (openLoops (toFoam b.1)).Valid := valid_openLoops_toFoam b.2.1
    have h := h₀.congr hE hbF
    have hm := hE.trans (sameEdges_appendAt (End.tangle n) m E)
    have hm' := hE.trans (sameEdges_prependAt (End.tangle (n + 1)) m E)
    have hvp := StickShape.valid_prependAt_of_appendAt h.fst h.stopFst h.startFst
      (by rw [h.endsFst]; omega) hv
    obtain ⟨-, a2⟩ := hQ hv hβv hm hbF
    rw [LinearMap.comp_apply, LinearMap.comp_apply, spliceMap_orientSum hΦ hv hβv hm hbF,
      spliceMap_orientSum hΦ hvp hβv hm' hbF,
      ← juxt_mapEnds_spliceEnd _ _ (hm.1.trans hA₀e),
      ← juxt_mapEnds_spliceEnd _ _ (hm'.1.trans hA₀e),
      show shiftedChords (appendAt (End.tangle n) m E) (openLoops (toFoam b.1)) =
        shiftedChords E (openLoops (toFoam b.1)) from rfl,
      show shiftedChords (prependAt (End.tangle (n + 1)) m E) (openLoops (toFoam b.1)) =
        shiftedChords E (openLoops (toFoam b.1)) from rfl]
    rw [hvs hE hbF] at a2 ⊢
    exact toOpened_splice_slide_new h hn hβv hbw
      (fun j hj => ⟨(hbF.isOut_eq _).trans (hFp j hj).1, (hbF.isOut_eq _).trans (hFp j hj).2⟩)
      a2 (Spliceable.wenFree_finish hw hbw _ _)

end ArrowSpace

end WFoamB
