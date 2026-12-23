import Canon.Lemmas.WFoam.SKTG.FlowParityUnzip

/-!
# Flows modulo two under the gluings of knotted graphs

A flow on a glued diagram restricts to flows on the two diagrams: the values at the ends of a
tangle with two ends are equal and that at the end of a tangle with one end is zero. The
self-pairing is the sum of the two self-pairings.

## Main results

* `WFoamB.SKTG.Parity.agree_glue`: the operations with two inputs keep agreement.
-/

namespace WFoamB

namespace SKTG

namespace Parity

open Diagram

variable {σ : Type}

/-! ### Values at the tangle ends -/

/-- The values of a flow at the tangle ends of a diagram without caps have sum zero. -/
theorem sum_ends_eq_zero {d : Diagram σ} (hd : d.HasSkeleton) (hc : d.caps = 0)
    {f : End → ZMod 2} (hf : IsFlow (vertexSet d) d f) :
    ((List.range d.ends).map fun k => f (End.tangle k)).sum = 0 := by
  have h0 : (d.strandEnds.map f).sum = 0 := by
    have : ∀ L : List Strand, (∀ t ∈ L, f t.1 = f t.2.2) →
        ((L.flatMap fun t => [t.1, t.2.2]).map f).sum = 0 := fun L hL => by
      induction L with
      | nil => rfl
      | cons t L ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append,
          ih fun u hu => hL u (List.mem_cons_of_mem _ hu)]
        simp [hL t List.mem_cons_self, CharTwo.add_self_eq_zero]
    exact this d.strands fun t ht => hf.eq ht
  have hlegs : (((List.range d.vertices.length).flatMap fun v =>
      [End.leg v 0, End.leg v 1, End.leg v 2]).map f).sum = 0 := by
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      List.map_congr_left (g := fun _ => (0 : ZMod 2)) fun v hv => ?_]
    · simp
    · simpa [add_assoc] using hf.2 v (List.mem_range.1 hv)
  have h := (hd.map f).sum_eq
  rw [h0] at h
  simp only [skeletonEnds, hc, List.range_zero, List.map_nil, List.append_nil, List.map_append,
    List.sum_append, hlegs, add_zero, List.map_map] at h
  exact h.symm

/-! ### Disjoint unions -/

/-- The ends of the second diagram in a disjoint union with `T`. -/
def shift (T : Diagram σ) : End → End :=
  End.map (· + T.ends) (· + T.vertices.length) (· + T.caps)

/-- The self-pairing on a disjoint union is the sum of those on the two diagrams. -/
theorem selfPairing_juxt {T : Diagram σ} (hT : T.Valid) (S : Diagram σ) (f : End → ZMod 2)
    (g : ℕ → ZMod 2) :
    selfPairing f g (juxt T S) = selfPairing f g T +
      selfPairing (f ∘ shift T) (fun k => g (T.loops.length + k)) S := by
  set n := T.chords.length
  have hw : ∀ φ, weigh f g (juxt T S) φ = weigh f g T φ +
      weigh (f ∘ shift T) (fun k => g (T.loops.length + k)) S (φ ∘ Mark.map (· + n)) :=
    fun φ => by
    rw [weigh_eq, weigh_eq, weigh_eq]
    show total φ (strandsVals f (T.strands ++ _)) + total φ (loopsVals g (T.loops ++ _)) = _
    rw [loopsVals_append, loopsVals_map, strandsVals, List.map_append, total_append, total_append]
    simp only [total, strandsVals, List.map_map, Function.comp_def, wordSum_map, shift, n]
    ring
  have hlen : (juxt T S).chords.length = n + S.chords.length := List.length_append
  unfold selfPairing
  rw [hlen, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc => ?_)
    (Finset.sum_congr rfl fun c _ => ?_)
  · have hc' : c < n := Finset.mem_range.1 hc
    have hne : ∀ x : Mark,
        Mark.map (· + n) x ≠ Mark.over c ∧ Mark.map (· + n) x ≠ Mark.under c := by
      rintro ((i | i) | u) <;> constructor <;> intro e <;> (cases e) <;>
        exact absurd hc' (Nat.not_lt.2 (Nat.le_add_left n i))
    have hz : ∀ x : Mark, (ind (Mark.over c) ∘ Mark.map (· + n)) x = 0 ∧
        (ind (Mark.under c) ∘ Mark.map (· + n)) x = 0 :=
      fun x => ⟨if_neg (hne x).1, if_neg (hne x).2⟩
    rw [hw, hw, weigh_eq_zero (φ := ind (Mark.over c) ∘ _) fun x _ => (hz x).1,
      weigh_eq_zero (φ := ind (Mark.under c) ∘ _) fun x _ => (hz x).2, add_zero, add_zero]
  · have hz : ∀ x ∈ T.marks, ind (Mark.over (n + c)) x = 0 ∧ ind (Mark.under (n + c)) x = 0 :=
      fun x hx => ⟨if_neg fun e => by
          have h1 := chord_lt hT hx (c := n + c) (by rw [e]; rfl)
          omega,
        if_neg fun e => by
          have h1 := chord_lt hT hx (c := n + c) (by rw [e]; rfl)
          omega⟩
    have ho : ind (Mark.over (n + c)) ∘ Mark.map (· + n) = ind (Mark.over c) := by
      funext x
      refine if_congr ⟨fun e => ?_, fun e => by subst e; exact congrArg Mark.over (add_comm c n)⟩
        rfl rfl
      rcases x with (i | i) | u
      · have h1 : i + n = n + c := Sum.inl.inj (Sum.inl.inj e)
        exact congrArg Mark.over (by omega)
      · cases e
      · cases e
    have hu : ind (Mark.under (n + c)) ∘ Mark.map (· + n) = ind (Mark.under c) := by
      funext x
      refine if_congr ⟨fun e => ?_, fun e => by subst e; exact congrArg Mark.under (add_comm c n)⟩
        rfl rfl
      rcases x with (i | i) | u
      · cases e
      · have h1 : i + n = n + c := Sum.inr.inj (Sum.inl.inj e)
        exact congrArg Mark.under (by omega)
      · cases e
    rw [hw, hw, ho, hu, weigh_eq_zero (φ := ind (Mark.over (n + c))) fun x hx => (hz x hx).1,
      weigh_eq_zero (φ := ind (Mark.under (n + c))) fun x hx => (hz x hx).2, zero_add, zero_add]

/-- The edges of a disjoint union. -/
theorem pairs_juxt (T S : Diagram σ) :
    pairs (juxt T S) = pairs T ++ (pairs S).map (Prod.map (shift T) (shift T)) := by
  simp [pairs, juxt, shift, List.map_map, Function.comp_def, Prod.map]

/-- Inputs of the operations with the same shape that agree on all flows. -/
structure Matches (a b : Diagram σ) : Prop where
  valid : a.Valid
  valid' : b.Valid
  ends : b.ends = a.ends
  vertices : b.vertices = a.vertices
  caps : b.caps = a.caps
  agree : Agree (vertexSet a) a b

/-- The disjoint union keeps agreement. -/
theorem Matches.juxt {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S') :
    Agree (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S) (Diagram.juxt T' S') := by
  have he : shift T' = shift T := by
    unfold shift
    rw [hT.ends, hT.vertices, hT.caps]
  refine ⟨?_, ?_, fun f g hf => ?_⟩
  · rw [pairs_juxt, pairs_juxt, he]
    exact hT.agree.1.append (hS.agree.1.map _)
  · show (T'.loops ++ _).length = (T.loops ++ _).length
    simp [hT.agree.2.1, hS.agree.2.1]
  · have hlen : (Diagram.juxt T S).vertices.length = T.vertices.length + S.vertices.length :=
      List.length_append
    have hfT : IsFlow (vertexSet T) T f :=
      ⟨fun p hp => hf.1 p (by rw [pairs_juxt]; exact List.mem_append_left _ hp),
        fun v hv => hf.2 v (show v < _ by rw [hlen]; exact Nat.lt_add_right _ hv)⟩
    have hfS : IsFlow (vertexSet S) S (f ∘ shift T) :=
      ⟨fun p hp => hf.1 (shift T p.1, shift T p.2) (by
          rw [pairs_juxt]
          exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)),
        fun v hv => hf.2 (v + T.vertices.length) (show _ < _ by rw [hlen]; exact
          (by have : v < S.vertices.length := hv; omega))⟩
    rw [selfPairing_juxt hT.valid, selfPairing_juxt hT.valid', he, hT.agree.2.1,
      hT.agree.2.2 f g hfT, hS.agree.2.2 _ _ hfS]

/-- Agreement is carried along a construction that carries flows back with their weights. -/
theorem Agree.of_lift {V V' : ℕ → Prop} {J J' X X' : Diagram σ} (hJ : Agree V J J')
    (hp : (pairs X').Perm (pairs X)) (hl : X'.loops.length = X.loops.length)
    (F : (End → ZMod 2) → End → ZMod 2) (G : (End → ZMod 2) → (ℕ → ZMod 2) → ℕ → ZMod 2)
    (hc : X.chords = J.chords) (hc' : X'.chords = J'.chords)
    (h : ∀ f g, IsFlow V' X f →
      IsFlow V J (F f) ∧ ∀ φ, weigh f g X φ = weigh (F f) (G f g) J φ)
    (h' : ∀ f g, IsFlow V' X' f → ∀ φ, weigh f g X' φ = weigh (F f) (G f g) J' φ) :
    Agree V' X X' := by
  refine ⟨hp, hl, fun f g hf => ?_⟩
  rw [selfPairing_congr' hc.symm (h f g hf).2,
    selfPairing_congr' hc'.symm (h' f g (hf.congr hp))]
  exact hJ.2.2 _ _ (h f g hf).1

/-- The values of the closed components, the value `x` put in at the place `k`. -/
def insertVal (g : ℕ → ZMod 2) (k : ℕ) (x : ZMod 2) : ℕ → ZMod 2 :=
  fun i => if i < k then g i else if i = k then x else g (i - 1)

theorem total_loopsVals_eraseIdx (φ : Mark → ZMod 2) (x : ZMod 2) : ∀ (g : ℕ → ZMod 2)
    (L : List (List Mark)) (k : ℕ) (w : List Mark), L[k]? = some w →
    total φ (loopsVals (insertVal g k x) L) =
      x * wordSum φ w + total φ (loopsVals g (L.eraseIdx k))
  | g, [], k, w, h => by simp at h
  | g, u :: L, 0, w, h => by
    obtain rfl : u = w := by simpa using h
    rw [List.eraseIdx_cons_zero, loopsVals, total_cons]
    rfl
  | g, u :: L, k + 1, w, h => by
    have hg : (fun i => insertVal g (k + 1) x (i + 1)) = insertVal (fun i => g (i + 1)) k x :=
      funext fun i => by
        unfold insertVal
        rcases Nat.lt_trichotomy i k with h1 | rfl | h1
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact congrArg g (by omega)
    rw [List.eraseIdx_cons_succ, loopsVals, loopsVals, total_cons, total_cons, hg,
      total_loopsVals_eraseIdx φ x (fun i => g (i + 1)) L k w (by simpa using h)]
    rw [show insertVal g (k + 1) x 0 = g 0 from if_pos (Nat.succ_pos k)]
    ring

/-! ### Insertions and stick-ons -/

/-- The edges of `S` in a disjoint union with `T`. -/
def shifted (T S : Diagram σ) : List Strand :=
  S.strands.map fun t => (shift T t.1, t.2.1.map (Mark.map (· + T.chords.length)), shift T t.2.2)

theorem strands_juxt_erase {T S : Diagram σ} {s : Strand} (hs : s ∈ T.strands) :
    (juxt T S).strands.erase s = T.strands.erase s ++ shifted T S :=
  List.erase_append_left _ hs

theorem pairs_shifted (T S : Diagram σ) :
    (shifted T S).map (fun t => (t.1, t.2.2)) = (pairs S).map (Prod.map (shift T) (shift T)) := by
  simp [shifted, pairs, List.map_map, Function.comp_def, Prod.map]

/-- The edges of the diagram in which `s` is cut open to receive `S`. -/
theorem pairs_cut {T S : Diagram σ} {s : Strand} (hs : s ∈ T.strands) :
    (s.1, s.2.2) :: ((juxt T S).strands.erase s).map (fun t => (t.1, t.2.2)) |>.Perm
      (pairs (juxt T S)) :=
  ((List.perm_cons_erase (List.mem_append_left _ hs : s ∈ (juxt T S).strands)).map
    fun t : Strand => (t.1, t.2.2)).symm

theorem perm_erase_juxt {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    {s s' : Strand} (hs : s ∈ T.strands) (hs' : s' ∈ T'.strands) (e1 : s'.1 = s.1)
    (e2 : s'.2.2 = s.2.2) :
    (((Diagram.juxt T' S').strands.erase s').map fun t => (t.1, t.2.2)).Perm
      (((Diagram.juxt T S).strands.erase s).map fun t => (t.1, t.2.2)) := by
  have h := ((pairs_cut (S := S') hs').trans (hT.juxt hS).1).trans (pairs_cut (S := S) hs).symm
  rw [e1, e2] at h
  exact h.cons_inv

/-- The diagram in which an edge of `T` is cut open to receive `S`. -/
def cutEdge (T S : Diagram σ) (s : Strand) (i : ℕ) : Diagram σ :=
  (Diagram.juxt T S).setStrands ((s.1, [], End.tangle (T.ends + i)) ::
    (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2) :: (Diagram.juxt T S).strands.erase s)

/-- The two values at the ends of an inserted tangle are equal. -/
theorem eq_at_insert {T S : Diagram σ} (hS : S.Valid) (hc : S.caps = 0) (h2 : S.ends = 2)
    {i : ℕ} (hi : i ≤ 1) {f : End → ZMod 2}
    (hbal : ∀ p ∈ pairs S, f (shift T p.1) = f (shift T p.2))
    (hlaw : ∀ v < S.vertices.length, f (shift T (End.leg v 0)) + f (shift T (End.leg v 1)) +
      f (shift T (End.leg v 2)) = 0) :
    f (End.tangle (T.ends + i)) = f (End.tangle (T.ends + (1 - i))) := by
  have h := sum_ends_eq_zero hS.1 hc (f := f ∘ shift T) ⟨hbal, hlaw⟩
  rw [h2] at h
  rw [show List.range 2 = [0, 1] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have h' : f (End.tangle (T.ends + 0)) + f (End.tangle (T.ends + 1)) = 0 := by
    rw [Nat.add_comm T.ends, Nat.add_comm T.ends]
    exact h
  have := CharTwo.add_eq_zero.1 h'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · exact this
  · exact this.symm

theorem weigh_cutEdge {T S : Diagram σ} (hS : S.Valid) (hc : S.caps = 0) (h2 : S.ends = 2)
    {s : Strand} (hs : s ∈ T.strands) {i : ℕ} (hi : i ≤ 1) {f : End → ZMod 2}
    (hf : IsFlow (vertexSet (Diagram.juxt T S)) (cutEdge T S s i) f) (g : ℕ → ZMod 2) :
    IsFlow (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S) f ∧
      ∀ φ, weigh f g (cutEdge T S s i) φ = weigh f g (Diagram.juxt T S) φ := by
  have hA : f s.1 = f (End.tangle (T.ends + i)) :=
    hf.eq (s := (s.1, [], End.tangle (T.ends + i))) List.mem_cons_self
  have hB : f (End.tangle (T.ends + (1 - i))) = f s.2.2 :=
    hf.eq (s := (End.tangle (T.ends + (1 - i)), s.2.1, s.2.2))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrest : ∀ t ∈ (Diagram.juxt T S).strands.erase s, f t.1 = f t.2.2 := fun t ht =>
    hf.eq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  have hmid := eq_at_insert (T := T) hS hc h2 hi (f := f)
    (fun p hp => by
      have : Prod.map (shift T) (shift T) p ∈ (shifted T S).map fun t => (t.1, t.2.2) := by
        rw [pairs_shifted]
        exact List.mem_map_of_mem hp
      obtain ⟨t, ht, hte⟩ := List.mem_map.1 this
      obtain ⟨e1, e2⟩ := Prod.mk.inj hte
      rw [← e1, ← e2]
      exact hrest t (by rw [strands_juxt_erase hs]; exact List.mem_append_right _ ht))
    (fun v hv => hf.2 (v + T.vertices.length) (show _ < (T.vertices ++ S.vertices).length by
      rw [List.length_append]; omega))
  have hm : s ∈ (Diagram.juxt T S).strands := List.mem_append_left _ hs
  have hp := List.perm_cons_erase hm
  refine ⟨⟨fun p hp' => ?_, hf.2⟩, fun φ => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp'
    rcases List.mem_cons.1 (hp.subset ht) with rfl | ht
    · exact hA.trans (hmid.trans hB)
    · exact hrest t ht
  · rw [weigh_eq, weigh_eq, total_strandsVals_perm φ f hp, total_strandsVals_cons]
    show total φ (strandsVals f (_ :: _ :: _)) + total φ (loopsVals g (Diagram.juxt T S).loops) = _
    rw [total_strandsVals_cons, total_strandsVals_cons, ← hmid, ← hA]
    simp [wordSum]

/-- The two passages of an inserted tangle are its only edges at these ends. -/
theorem nodup_cutEdge {T S : Diagram σ} (hT : T.Valid) (hS : S.Valid) (hi : Insertable S)
    {s : Strand} (hs : s ∈ T.strands) :
    (cutEdge T S s (if S.isOut (End.tangle 0) then 1 else 0)).starts.Nodup ∧
      (cutEdge T S s (if S.isOut (End.tangle 0) then 1 else 0)).stops.Nodup := by
  have hJ : (Diagram.juxt T S).Valid := Valid.juxt hT hS
  obtain ⟨n1, n2⟩ := insertable_mem hS.1 hJ.1 hi
  have hp := List.perm_cons_erase (List.mem_append_left _ hs : s ∈ (Diagram.juxt T S).strands)
  constructor
  · simp only [cutEdge, Diagram.starts, setStrands, strands_mk, List.map_cons]
    refine (List.Perm.swap _ s.1 _).nodup_iff.2 ?_
    exact List.nodup_cons.2 ⟨fun e => n2 ((hp.map fun t : Strand => t.1).symm.subset e),
      (hp.map fun t : Strand => t.1).nodup_iff.1 (HasSkeleton.nodup_starts hJ.1)⟩
  · simp only [cutEdge, Diagram.stops, setStrands, strands_mk, List.map_cons]
    exact List.nodup_cons.2 ⟨fun e => n1 ((hp.map fun t : Strand => t.2.2).symm.subset e),
      (hp.map fun t : Strand => t.2.2).nodup_iff.1 (HasSkeleton.nodup_stops hJ.1)⟩

/-- Joining the two ends of an inserted tangle and forgetting them keeps agreement. -/
theorem Agree.fuse_two {V : ℕ → Prop} {X X' : Diagram σ} (h : Agree V X X') (hs : X.starts.Nodup)
    (ht : X.stops.Nodup) (i j n : ℕ) :
    Agree V ((Diagram.fuse (End.tangle i) (Diagram.fuse (End.tangle j) X)).setEnds n)
      ((Diagram.fuse (End.tangle i) (Diagram.fuse (End.tangle j) X')).setEnds n) := by
  have hV : ∀ (k : ℕ) (v : ℕ), V v → ∀ l, End.leg v l ≠ End.tangle k :=
    fun k v _ l e => by cases e
  exact ((h.fuse hs ht (hV j)).fuse (nodup_fuse hs ht).1 (nodup_fuse hs ht).2 (hV i)).setEnds _ _

theorem vertices_fuse_two (X : Diagram σ) (i j n : ℕ) :
    ((Diagram.fuse (End.tangle i) (Diagram.fuse (End.tangle j) X)).setEnds n).vertices =
      X.vertices := by
  show (Diagram.fuse _ (Diagram.fuse _ X)).vertices = _
  rw [vertices_fuse, vertices_fuse]

/-- An insertion keeps agreement. -/
theorem agree_insert {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    (hc : S.caps = 0) (ε : End) :
    Agree (vertexSet (SKTG.insert ε T S)) (SKTG.insert ε T S) (SKTG.insert ε T' S') := by
  have hout : ∀ e, S'.isOut e = S.isOut e := isOut_eq hS.agree.1
  have hins : Insertable S' ↔ Insertable S := by simp only [Insertable, hS.ends, hout]
  unfold SKTG.insert
  cases hs : T.strandAt ε with
  | none =>
    rw [strandAt_eq_none hT.agree.1 hT.valid.1 hs]
    exact hT.agree
  | some s =>
    obtain ⟨s', hs', e1, e2⟩ := strandAt_of_pairs_perm hT.agree.1 hT.valid'.1 hs
    rw [hs']
    dsimp only
    by_cases hi : Insertable S
    swap
    · rw [if_neg hi, if_neg (mt hins.1 hi)]
      exact hT.agree
    rw [if_pos hi, if_pos (hins.2 hi), hout, hT.ends]
    have hsm : s ∈ T.strands := List.mem_of_find?_eq_some hs
    have hsm' : s' ∈ T'.strands := List.mem_of_find?_eq_some hs'
    have hn := nodup_cutEdge hT.valid hS.valid hi hsm
    have hile : (if S.isOut (End.tangle 0) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i at hn hile ⊢
    have hV : vertexSet (Diagram.juxt T' S') = vertexSet (Diagram.juxt T S) := funext fun v => by
      show (v < (T'.vertices ++ S'.vertices).length) = _
      rw [hT.vertices, hS.vertices]
      rfl
    have hX : Agree (vertexSet (Diagram.juxt T S)) (cutEdge T S s i) (cutEdge T' S' s' i) := by
      refine (hT.juxt hS).of_lift ?_ (hT.juxt hS).2.1 id (fun _ g => g) rfl rfl
        (fun f g hf => weigh_cutEdge hS.valid hc (hi.1) hsm hile hf g) fun f g hf => ?_
      · show ((s'.1, End.tangle (T'.ends + i)) :: (End.tangle (T'.ends + (1 - i)), s'.2.2) :: _ :
          List (End × End)).Perm _
        rw [hT.ends, e1, e2]
        exact ((perm_erase_juxt hT hS hsm hsm' e1 e2).cons _).cons _
      · exact (weigh_cutEdge hS.valid' (hS.caps.trans hc) (hins.2 hi).1 hsm' hile
          (by rw [hV]; exact hf) g).2
    have h := hX.fuse_two hn.1 hn.2 (T.ends + (1 - i)) (T.ends + i) T.ends
    rw [show cutEdge T' S' s' i = (Diagram.juxt T' S').setStrands
        ((s'.1, [], End.tangle (T.ends + i)) :: (End.tangle (T.ends + (1 - i)), s'.2.1, s'.2.2) ::
          (Diagram.juxt T' S').strands.erase s') by rw [cutEdge, hT.ends]] at h
    have hset : vertexSet ((Diagram.fuse (End.tangle (T.ends + (1 - i)))
        (Diagram.fuse (End.tangle (T.ends + i)) (cutEdge T S s i))).setEnds T.ends) =
        vertexSet (Diagram.juxt T S) := funext fun u => by
      unfold vertexSet
      rw [vertices_fuse_two]
      rfl
    rw [← hset] at h
    exact h

/-- The diagram in which a closed component of `T` is cut open to receive `S`. -/
def cutLoop (T S : Diagram σ) (w : List Mark) (k i : ℕ) : Diagram σ :=
  (((Diagram.juxt T S).setStrands ((End.tangle (T.ends + (1 - i)), w, End.tangle (T.ends + i)) ::
    (Diagram.juxt T S).strands)).setLoops ((Diagram.juxt T S).loops.eraseIdx k))

theorem getElem?_loops_juxt {T : Diagram σ} (S : Diagram σ) {k : ℕ} {w : List Mark}
    (hw : T.loops[k]? = some w) : (Diagram.juxt T S).loops[k]? = some w := by
  show (T.loops ++ _)[k]? = some w
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1, hw]

theorem weigh_cutLoop {T S : Diagram σ} {w : List Mark} {k : ℕ} (hw : T.loops[k]? = some w)
    {i : ℕ} {f : End → ZMod 2}
    (hf : IsFlow (vertexSet (Diagram.juxt T S)) (cutLoop T S w k i) f) (g : ℕ → ZMod 2) :
    IsFlow (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S) f ∧
      ∀ φ, weigh f g (cutLoop T S w k i) φ =
        weigh f (insertVal g k (f (End.tangle (T.ends + (1 - i))))) (Diagram.juxt T S) φ := by
  refine ⟨⟨fun p hp => hf.1 p (List.mem_cons_of_mem _ hp), hf.2⟩, fun φ => ?_⟩
  rw [weigh_eq, weigh_eq, total_loopsVals_eraseIdx φ _ g _ k w (getElem?_loops_juxt S hw)]
  show total φ (strandsVals f (_ :: _)) + total φ (loopsVals g (List.eraseIdx _ _)) = _
  rw [total_strandsVals_cons]
  ring

theorem nodup_cutLoop {T S : Diagram σ} (hT : T.Valid) (hS : S.Valid) (hi : Insertable S)
    (w : List Mark) (k : ℕ) :
    (cutLoop T S w k (if S.isOut (End.tangle 0) then 1 else 0)).starts.Nodup ∧
      (cutLoop T S w k (if S.isOut (End.tangle 0) then 1 else 0)).stops.Nodup := by
  have hJ : (Diagram.juxt T S).Valid := Valid.juxt hT hS
  obtain ⟨n1, n2⟩ := insertable_mem hS.1 hJ.1 hi
  constructor
  · simp only [cutLoop, Diagram.starts, setLoops, setStrands, strands_mk, List.map_cons]
    exact List.nodup_cons.2 ⟨n2, HasSkeleton.nodup_starts hJ.1⟩
  · simp only [cutLoop, Diagram.stops, setLoops, setStrands, strands_mk, List.map_cons]
    exact List.nodup_cons.2 ⟨n1, HasSkeleton.nodup_stops hJ.1⟩

theorem getElem?_loops_of_length {a b : Diagram σ} (h : b.loops.length = a.loops.length) {k : ℕ} :
    (a.loops[k]? = none → b.loops[k]? = none) ∧
      ∀ w, a.loops[k]? = some w → ∃ w', b.loops[k]? = some w' := by
  refine ⟨fun e => ?_, fun w e => ?_⟩
  · rw [List.getElem?_eq_none_iff] at e ⊢
    omega
  · have := (List.getElem?_eq_some_iff.1 e).1
    exact ⟨_, List.getElem?_eq_getElem (show k < b.loops.length by omega)⟩

/-- An insertion into a closed component keeps agreement. -/
theorem agree_insertLoop {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    (k : ℕ) :
    Agree (vertexSet (insertLoop k T S)) (insertLoop k T S) (insertLoop k T' S') := by
  have hout : ∀ e, S'.isOut e = S.isOut e := isOut_eq hS.agree.1
  have hins : Insertable S' ↔ Insertable S := by simp only [Insertable, hS.ends, hout]
  obtain ⟨h0, h1⟩ := getElem?_loops_of_length (k := k) hT.agree.2.1
  unfold insertLoop
  cases hs : T.loops[k]? with
  | none =>
    rw [h0 hs]
    exact hT.agree
  | some w =>
    obtain ⟨w', hs'⟩ := h1 w hs
    rw [hs']
    dsimp only
    by_cases hi : Insertable S
    swap
    · rw [if_neg hi, if_neg (mt hins.1 hi)]
      exact hT.agree
    rw [if_pos hi, if_pos (hins.2 hi), hout, hT.ends]
    have hn := nodup_cutLoop hT.valid hS.valid hi w k
    generalize (if S.isOut (End.tangle 0) = true then 1 else 0) = i at hn ⊢
    have hV : vertexSet (Diagram.juxt T' S') = vertexSet (Diagram.juxt T S) := funext fun v => by
      show (v < (T'.vertices ++ S'.vertices).length) = _
      rw [hT.vertices, hS.vertices]
      rfl
    have hX : Agree (vertexSet (Diagram.juxt T S)) (cutLoop T S w k i) (cutLoop T' S' w' k i) := by
      refine (hT.juxt hS).of_lift ?_ ?_ id
        (fun f g => insertVal g k (f (End.tangle (T.ends + (1 - i))))) rfl rfl
        (fun f g hf => weigh_cutLoop hs hf g) fun f g hf => ?_
      · show ((End.tangle (T'.ends + (1 - i)), End.tangle (T'.ends + i)) :: _ :
          List (End × End)).Perm _
        rw [hT.ends]
        exact (hT.juxt hS).1.cons _
      · show (List.eraseIdx _ k).length = (List.eraseIdx _ k).length
        rw [List.length_eraseIdx, List.length_eraseIdx, (hT.juxt hS).2.1]
      · have h := (weigh_cutLoop (S := S') hs' (i := i) (f := f) (by rw [hV]; exact hf) g).2
        rw [hT.ends] at h
        exact h
    have h := hX.fuse_two hn.1 hn.2 (T.ends + (1 - i)) (T.ends + i) T.ends
    rw [show cutLoop T' S' w' k i = (((Diagram.juxt T' S').setStrands
        ((End.tangle (T.ends + (1 - i)), w', End.tangle (T.ends + i)) ::
          (Diagram.juxt T' S').strands)).setLoops ((Diagram.juxt T' S').loops.eraseIdx k)) by
      rw [cutLoop, hT.ends]] at h
    have hset : vertexSet ((Diagram.fuse (End.tangle (T.ends + (1 - i)))
        (Diagram.fuse (End.tangle (T.ends + i)) (cutLoop T S w k i))).setEnds T.ends) =
        vertexSet (Diagram.juxt T S) := funext fun u => by
      unfold vertexSet
      rw [vertices_fuse_two]
      rfl
    rw [← hset] at h
    exact h

/-- The renaming of the end of `S` in a stick-on. -/
def stickEnd (n nv : ℕ) (lS : Leg) : End → End :=
  fun x => if x = End.tangle n then End.leg nv lS else x

theorem stickEnd_leg (n nv : ℕ) (lS : Leg) (v : ℕ) (l : Leg) :
    stickEnd n nv lS (End.leg v l) = End.leg v l :=
  if_neg fun e => by cases e

/-- A flow on the disjoint union from one on a stick-on. -/
theorem isFlow_of_stick {T S : Diagram σ} {nv : ℕ}
    (hnv : nv = T.vertices.length + S.vertices.length)
    {lS : Leg} {X : Diagram σ} {f : End → ZMod 2}
    (hf : IsFlow (fun v => v < nv + 1) X f)
    (hrest : ∀ p ∈ pairs (Diagram.juxt T S),
      f (stickEnd T.ends nv lS p.1) = f (stickEnd T.ends nv lS p.2)) :
    IsFlow (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S) (f ∘ stickEnd T.ends nv lS) := by
  refine ⟨hrest, fun v hv => ?_⟩
  have hv' : v < nv + 1 := by
    have : v < (T.vertices ++ S.vertices).length := hv
    rw [List.length_append] at this
    omega
  simpa [Function.comp_apply, stickEnd_leg] using hf.2 v hv'

theorem value_stuck {T S : Diagram σ} {nv : ℕ} (hnv : nv = T.vertices.length + S.vertices.length)
    {lS : Leg} (hS : S.Valid) (hc : S.caps = 0) (h1 : S.ends = 1) {X : Diagram σ}
    {f : End → ZMod 2} (hf : IsFlow (fun v => v < nv + 1) X f)
    (hrest : ∀ p ∈ pairs S,
      f (stickEnd T.ends nv lS (shift T p.1)) = f (stickEnd T.ends nv lS (shift T p.2))) :
    f (End.leg nv lS) = 0 := by
  have h := sum_ends_eq_zero hS.1 hc (f := f ∘ stickEnd T.ends nv lS ∘ shift T)
    ⟨hrest, fun v hv => by
      have hv' : v + T.vertices.length < nv + 1 := by
        have : v < S.vertices.length := hv
        omega
      have e : ∀ l, stickEnd T.ends nv lS (shift T (End.leg v l)) =
          End.leg (v + T.vertices.length) l := fun l => if_neg fun e => by cases e
      show f _ + f _ + f _ = 0
      simp only [Function.comp_apply, e]
      exact hf.2 (v + T.vertices.length) hv'⟩
  rw [h1, show List.range 1 = [0] from rfl] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Function.comp_apply] at h
  rwa [show stickEnd T.ends nv lS (shift T (End.tangle 0)) = End.leg nv lS from
    if_pos (congrArg End.tangle (Nat.zero_add T.ends))] at h

/-- The edges of a stick-on onto an edge. -/
def stickEdge (T S : Diagram σ) (s : Strand) (sg : Bool) : Diagram σ :=
  let nv : ℕ := T.vertices.length + S.vertices.length
  let lIn : Leg := if sg then 1 else 0
  let lOut : Leg := if sg then 0 else 2
  let lS : Leg := if sg then 2 else 1
  Diagram.mk T.ends ((Diagram.juxt T S).vertices ++ [sg]) (Diagram.juxt T S).caps
    ((s.1, [], End.leg nv lIn) :: (End.leg nv lOut, s.2.1, s.2.2) ::
      ((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands.erase s)
    (Diagram.juxt T S).loops (Diagram.juxt T S).chords

theorem mapped_stick {T S : Diagram σ} (hT : T.Valid) {s : Strand} (hs : s ∈ T.strands) (nv : ℕ)
    (lS : Leg) :
    s ∈ ((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands ∧
      stickEnd T.ends nv lS s.1 = s.1 ∧ stickEnd T.ends nv lS s.2.2 = s.2.2 := by
  obtain ⟨n1, n2⟩ := ne_tangle_ends hT.1 hs
  refine ⟨List.mem_map.2 ⟨s, List.mem_append_left _ hs, ?_⟩, if_neg n1, if_neg n2⟩
  simp only [stickEnd, if_neg n1, if_neg n2]

theorem weigh_stickEdge {T S : Diagram σ} (hT : T.Valid) (hS : S.Valid) (hc : S.caps = 0)
    (h1 : S.ends = 1) {s : Strand} (hs : s ∈ T.strands) {sg : Bool} {f : End → ZMod 2}
    (hf : IsFlow (vertexSet (stickEdge T S s sg)) (stickEdge T S s sg) f) (g : ℕ → ZMod 2) :
    IsFlow (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S)
        (f ∘ stickEnd T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1)) ∧
      ∀ φ, weigh f g (stickEdge T S s sg) φ =
        weigh (f ∘ stickEnd T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1))
          g (Diagram.juxt T S) φ := by
  set nv := T.vertices.length + S.vertices.length with hnv
  set lS : Leg := if sg then 2 else 1 with hlS
  obtain ⟨hm, h3, h4⟩ := mapped_stick (S := S) hT hs nv lS
  have hp := List.perm_cons_erase hm
  have hrestX : ∀ t ∈ ((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands.erase s,
      f t.1 = f t.2.2 := fun t ht => hf.eq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
  have hA : f s.1 = f (End.leg nv (if sg then 1 else 0)) :=
    hf.eq (s := (s.1, [], End.leg nv (if sg then 1 else 0))) List.mem_cons_self
  have hB : f (End.leg nv (if sg then 0 else 2)) = f s.2.2 :=
    hf.eq (s := (End.leg nv (if sg then 0 else 2), s.2.1, s.2.2))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have hf' : IsFlow (fun v => v < nv + 1) (stickEdge T S s sg) f :=
    ⟨hf.1, fun v hv => hf.2 v (show v < ((T.vertices ++ S.vertices) ++ [sg]).length by
      rw [List.length_append, List.length_append]
      exact hv)⟩
  have hmid : f s.1 = f s.2.2 := by
    have hz := value_stuck (T := T) hnv (lS := lS) hS hc h1 hf' fun p hp' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp'
      have hmem : ((stickEnd T.ends nv lS (shift T t.1),
          t.2.1.map (Mark.map (· + T.chords.length)),
          stickEnd T.ends nv lS (shift T t.2.2)) : Strand) ∈
          ((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands :=
        List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨t, ht, rfl⟩), rfl⟩
      rcases List.mem_cons.1 (hp.subset hmem) with e | e
      · have hs1 : s.1 ∈ T.skeletonEnds := hT.1.subset (List.mem_flatMap.2
          ⟨s, hs, List.mem_cons_self⟩)
        have e' := congrArg Prod.fst e
        simp only at e'
        have hj := Valid.juxt hT hS
        exfalso
        refine (List.nodup_append.1 (show (T.strands.map (fun u => u.1) ++
          (shifted T S).map fun u => u.1).Nodup by
            rw [← List.map_append]; exact HasSkeleton.nodup_starts hj.1)).2.2
          _ (List.mem_map.2 ⟨s, hs, rfl⟩) _ ?_ rfl
        refine List.mem_map.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
        show shift T t.1 = s.1
        unfold stickEnd at e'
        split_ifs at e' with h
        · exfalso
          rw [← e'] at hs1
          have := lt_of_leg_mem_skeletonEnds hs1
          omega
        · exact e'
      · exact hrestX _ e
    have hlaw := hf'.2 nv (Nat.lt_succ_self nv)
    rw [hA, ← hB]
    revert hz hlaw
    cases sg <;> simp only [lS, Bool.false_eq_true, if_false, if_true] <;> intro hz hlaw <;>
      rw [hz] at hlaw <;> simp only [add_zero] at hlaw
    · exact CharTwo.add_eq_zero.1 hlaw
    · exact (CharTwo.add_eq_zero.1 hlaw).symm
  refine ⟨isFlow_of_stick hnv hf' fun p hp' => ?_, fun φ => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp'
    have hmem : ((stickEnd T.ends nv lS t.1, t.2.1, stickEnd T.ends nv lS t.2.2) : Strand) ∈
        ((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands :=
      List.mem_map.2 ⟨t, ht, rfl⟩
    rcases List.mem_cons.1 (hp.subset hmem) with e | e
    · show f (stickEnd T.ends nv lS t.1) = f (stickEnd T.ends nv lS t.2.2)
      have ea : stickEnd T.ends nv lS t.1 = s.1 := congrArg Prod.fst e
      have eb : stickEnd T.ends nv lS t.2.2 = s.2.2 := congrArg (fun u : Strand => u.2.2) e
      rw [ea, eb]
      exact hmid
    · exact hrestX _ e
  · rw [← weigh_mapEnds (stickEnd T.ends nv lS) (Diagram.juxt T S) f g φ, weigh_eq, weigh_eq,
      total_strandsVals_perm φ f hp, total_strandsVals_cons]
    show total φ (strandsVals f (_ :: _ :: _)) + total φ (loopsVals g (Diagram.juxt T S).loops) = _
    rw [total_strandsVals_cons, total_strandsVals_cons]
    show _ = _ + total φ (loopsVals g (Diagram.juxt T S).loops)
    rw [show f (End.leg nv (if sg = true then 0 else 2)) = f s.1 from hB.trans hmid.symm]
    simp [wordSum]
    rfl

theorem pairs_erase_mapped {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    {s s' : Strand} (hs : s ∈ T.strands) (hs' : s' ∈ T'.strands) (e1 : s'.1 = s.1)
    (e2 : s'.2.2 = s.2.2) (nv : ℕ) (lS : Leg) :
    ((((Diagram.juxt T' S').mapEnds (stickEnd T'.ends nv lS)).strands.erase s').map
        fun t => (t.1, t.2.2)).Perm
      ((((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands.erase s).map
        fun t => (t.1, t.2.2)) := by
  obtain ⟨hm, -, -⟩ := mapped_stick (S := S) hT.valid hs nv lS
  obtain ⟨hm', -, -⟩ := mapped_stick (S := S') hT.valid' hs' nv lS
  have h := (hT.juxt hS).1.map (Prod.map (stickEnd T.ends nv lS) (stickEnd T.ends nv lS))
  rw [← pairs_mapEnds, ← pairs_mapEnds] at h
  rw [hT.ends] at hm' ⊢
  have h' := (((List.perm_cons_erase hm').map fun t : Strand => (t.1, t.2.2)).symm.trans h).trans
    ((List.perm_cons_erase hm).map fun t : Strand => (t.1, t.2.2))
  rw [List.map_cons, List.map_cons, e1, e2] at h'
  exact h'.cons_inv

/-- A stick-on onto an edge keeps agreement. -/
theorem agree_stick {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    (hc : S.caps = 0) (ε : End) (sg : Bool) :
    Agree (vertexSet (stick ε sg T S)) (stick ε sg T S) (stick ε sg T' S') := by
  unfold stick
  cases hs : T.strandAt ε with
  | none =>
    rw [strandAt_eq_none hT.agree.1 hT.valid.1 hs]
    exact hT.agree
  | some s =>
    obtain ⟨s', hs', e1, e2⟩ := strandAt_of_pairs_perm hT.agree.1 hT.valid'.1 hs
    rw [hs']
    dsimp only
    by_cases h1 : S.ends = 1
    swap
    · rw [if_neg h1, if_neg (by rw [hS.ends]; exact h1)]
      exact hT.agree
    rw [if_pos h1, if_pos (hS.ends.trans h1)]
    have hsm : s ∈ T.strands := List.mem_of_find?_eq_some hs
    have hsm' : s' ∈ T'.strands := List.mem_of_find?_eq_some hs'
    have hv : T'.vertices.length + S'.vertices.length = T.vertices.length + S.vertices.length := by
      rw [hT.vertices, hS.vertices]
    have hV : vertexSet (stickEdge T' S' s' sg) = vertexSet (stickEdge T S s sg) :=
      funext fun v => by
        show (v < ((T'.vertices ++ S'.vertices) ++ [sg]).length) = _
        rw [hT.vertices, hS.vertices]
        rfl
    show Agree (vertexSet (stickEdge T S s sg)) (stickEdge T S s sg) (stickEdge T' S' s' sg)
    refine (hT.juxt hS).of_lift ?_ (hT.juxt hS).2.1
      (fun f => f ∘ stickEnd T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1))
      (fun _ g => g) rfl rfl
      (fun f g hf => weigh_stickEdge hT.valid hS.valid hc h1 hsm hf g) fun f g hf => ?_
    · show ((s'.1, End.leg (T'.vertices.length + S'.vertices.length) _) ::
        (End.leg (T'.vertices.length + S'.vertices.length) _, s'.2.2) :: _ :
          List (End × End)).Perm _
      rw [hv, e1, e2]
      exact ((pairs_erase_mapped hT hS hsm hsm' e1 e2 _ _).cons _).cons _
    · have h := (weigh_stickEdge hT.valid' hS.valid' (hS.caps.trans hc) (hS.ends.trans h1) hsm'
        (sg := sg) (f := f) (by rw [hV]; exact hf) g).2
      rw [hv, hT.ends] at h
      exact h

/-- The edges of a stick-on onto a closed component. -/
def stickedLoop (T S : Diagram σ) (w : List Mark) (k : ℕ) (sg : Bool) : Diagram σ :=
  let nv : ℕ := T.vertices.length + S.vertices.length
  let lIn : Leg := if sg then 1 else 0
  let lOut : Leg := if sg then 0 else 2
  let lS : Leg := if sg then 2 else 1
  Diagram.mk T.ends ((Diagram.juxt T S).vertices ++ [sg]) (Diagram.juxt T S).caps
    ((End.leg nv lOut, w, End.leg nv lIn) ::
      ((Diagram.juxt T S).mapEnds (stickEnd T.ends nv lS)).strands)
    ((Diagram.juxt T S).loops.eraseIdx k) (Diagram.juxt T S).chords

theorem weigh_stickedLoop {T S : Diagram σ} {w : List Mark} {k : ℕ} (hw : T.loops[k]? = some w)
    {sg : Bool} {f : End → ZMod 2}
    (hf : IsFlow (vertexSet (stickedLoop T S w k sg)) (stickedLoop T S w k sg) f)
    (g : ℕ → ZMod 2) :
    IsFlow (vertexSet (Diagram.juxt T S)) (Diagram.juxt T S)
        (f ∘ stickEnd T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1)) ∧
      ∀ φ, weigh f g (stickedLoop T S w k sg) φ =
        weigh (f ∘ stickEnd T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1))
          (insertVal g k (f (End.leg (T.vertices.length + S.vertices.length)
            (if sg then 0 else 2)))) (Diagram.juxt T S) φ := by
  set nv := T.vertices.length + S.vertices.length with hnv
  have hf' : IsFlow (fun v => v < nv + 1) (stickedLoop T S w k sg) f :=
    ⟨hf.1, fun v hv => hf.2 v (show v < ((T.vertices ++ S.vertices) ++ [sg]).length by
      rw [List.length_append, List.length_append]
      exact hv)⟩
  refine ⟨isFlow_of_stick hnv hf' fun p hp => ?_, fun φ => ?_⟩
  · refine hf.1 (stickEnd T.ends nv _ p.1, stickEnd T.ends nv _ p.2) (List.mem_cons_of_mem _ ?_)
    show _ ∈ pairs ((Diagram.juxt T S).mapEnds _)
    rw [pairs_mapEnds]
    exact List.mem_map_of_mem hp
  · rw [← weigh_mapEnds _ (Diagram.juxt T S) f, weigh_eq, weigh_eq]
    show total φ (strandsVals f (_ :: _)) + total φ (loopsVals g (List.eraseIdx _ _)) =
      _ + total φ (loopsVals _ (Diagram.juxt T S).loops)
    rw [total_strandsVals_cons, total_loopsVals_eraseIdx φ _ g _ k w (getElem?_loops_juxt S hw)]
    ring

/-- A stick-on onto a closed component keeps agreement. -/
theorem agree_stickLoop {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    (k : ℕ) (sg : Bool) :
    Agree (vertexSet (stickLoop k sg T S)) (stickLoop k sg T S) (stickLoop k sg T' S') := by
  obtain ⟨h0, h1⟩ := getElem?_loops_of_length (k := k) hT.agree.2.1
  unfold stickLoop
  cases hs : T.loops[k]? with
  | none =>
    rw [h0 hs]
    exact hT.agree
  | some w =>
    obtain ⟨w', hs'⟩ := h1 w hs
    rw [hs']
    dsimp only
    by_cases he : S.ends = 1
    swap
    · rw [if_neg he, if_neg (by rw [hS.ends]; exact he)]
      exact hT.agree
    rw [if_pos he, if_pos (hS.ends.trans he)]
    have hv : T'.vertices.length + S'.vertices.length = T.vertices.length + S.vertices.length := by
      rw [hT.vertices, hS.vertices]
    have hV : vertexSet (stickedLoop T' S' w' k sg) = vertexSet (stickedLoop T S w k sg) :=
      funext fun v => by
        show (v < ((T'.vertices ++ S'.vertices) ++ [sg]).length) = _
        rw [hT.vertices, hS.vertices]
        rfl
    show Agree (vertexSet (stickedLoop T S w k sg)) (stickedLoop T S w k sg)
      (stickedLoop T' S' w' k sg)
    refine (hT.juxt hS).of_lift ?_ ?_
      (fun f => f ∘ stickEnd T.ends (T.vertices.length + S.vertices.length) (if sg then 2 else 1))
      (fun f g => insertVal g k (f (End.leg (T.vertices.length + S.vertices.length)
        (if sg then 0 else 2)))) rfl rfl
      (fun f g hf => weigh_stickedLoop hs hf g) fun f g hf => ?_
    · show ((End.leg (T'.vertices.length + S'.vertices.length) _,
        End.leg (T'.vertices.length + S'.vertices.length) _) ::
          pairs ((Diagram.juxt T' S').mapEnds _) : List (End × End)).Perm
        (_ :: pairs ((Diagram.juxt T S).mapEnds _))
      rw [hv, hT.ends, pairs_mapEnds, pairs_mapEnds]
      exact ((hT.juxt hS).1.map _).cons _
    · show (List.eraseIdx _ k).length = (List.eraseIdx _ k).length
      rw [List.length_eraseIdx, List.length_eraseIdx, (hT.juxt hS).2.1]
    · have h := (weigh_stickedLoop (S := S') hs' (sg := sg) (f := f) (by rw [hV]; exact hf) g).2
      rw [hv, hT.ends] at h
      exact h

/-- The operations with two inputs keep agreement. -/
theorem agree_glue {T T' S S' : Diagram σ} (hT : Matches T T') (hS : Matches S S')
    (hc : S.caps = 0) (j : Op₂) :
    Agree (vertexSet (glue j T S)) (glue j T S) (glue j T' S') := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · exact agree_insert hT hS hc ε
  · exact agree_insertLoop hT hS k
  · show Agree (vertexSet (union T S)) (union T S) (union T' S')
    unfold union
    by_cases h : T.ends = 1 ∧ S.ends = 1
    · rw [if_pos h, if_pos (by rw [hT.ends, hS.ends]; exact h)]
      exact hT.juxt hS
    · rw [if_neg h, if_neg (by rw [hT.ends, hS.ends]; exact h)]
      exact hT.agree
  · exact agree_stick hT hS hc ε sg
  · exact agree_stickLoop hT hS k sg

end Parity

end SKTG

end WFoamB
