import Canon.Lemmas.WFoam.SKTG.FlowParity
import Canon.Lemmas.WFoam.ArrowFlow
import Canon.WFoam.SKTGStructure

/-!
# Flows modulo two under the orientation switches of knotted graphs

The operations of signed knotted trivalent graphs carry every flow modulo two on their result
back to flows on their inputs, with the same self-pairing. This file treats the steps of which the
operations are made, the joining of edges, the renaming of ends and the renumbering of crossings,
and the orientation switches.

## Main results

* `WFoamB.SKTG.Parity.Agree.fuse`, `WFoamB.SKTG.Parity.Agree.mapEnds`,
  `WFoamB.SKTG.Parity.Agree.compact`: the steps keep agreement.
* `WFoamB.SKTG.Parity.agree_switch`, `WFoamB.SKTG.Parity.agree_switchLoop`: the orientation switches
  keep agreement.
-/

namespace WFoamB

namespace SKTG

namespace Parity

open Diagram

variable {σ : Type}

/-! ### Joining edges, renaming ends, renumbering -/

theorem starts_eq_pairs (d : Diagram σ) : d.starts = (pairs d).map Prod.fst := by
  simp [Diagram.starts, pairs, List.map_map, Function.comp_def]

theorem stops_eq_pairs (d : Diagram σ) : d.stops = (pairs d).map Prod.snd := by
  simp [Diagram.stops, pairs, List.map_map, Function.comp_def]

theorem nodup_of_pairs_perm {a b : Diagram σ} (h : (pairs b).Perm (pairs a))
    (hs : a.starts.Nodup) (ht : a.stops.Nodup) : b.starts.Nodup ∧ b.stops.Nodup := by
  rw [starts_eq_pairs, stops_eq_pairs] at *
  exact ⟨(h.map _).nodup_iff.2 hs, (h.map _).nodup_iff.2 ht⟩

/-- The value at an end is changed to `a`. -/
def setAt (f : End → ZMod 2) (ε : End) (a : ZMod 2) : End → ZMod 2 :=
  fun e => if e = ε then a else f e

theorem setAt_self (f : End → ZMod 2) (ε : End) (a : ZMod 2) : setAt f ε a ε = a :=
  if_pos rfl

theorem setAt_of_ne {f : End → ZMod 2} {ε e : End} {a : ZMod 2} (h : e ≠ ε) :
    setAt f ε a e = f e :=
  if_neg h

/-- The values of the edges in a list. -/
def strandsVals (f : End → ZMod 2) (L : List Strand) : List (ZMod 2 × List Mark) :=
  L.map fun s => (f s.1, s.2.1)

theorem total_append (φ : Mark → ZMod 2) (A B : List (ZMod 2 × List Mark)) :
    total φ (A ++ B) = total φ A + total φ B := by
  simp [total]

theorem total_cons (φ : Mark → ZMod 2) (p : ZMod 2 × List Mark) (A : List (ZMod 2 × List Mark)) :
    total φ (p :: A) = p.1 * wordSum φ p.2 + total φ A :=
  rfl

theorem weigh_eq (f : End → ZMod 2) (g : ℕ → ZMod 2) (d : Diagram σ) (φ : Mark → ZMod 2) :
    weigh f g d φ = total φ (strandsVals f d.strands) + total φ (loopsVals g d.loops) :=
  total_append φ _ _

theorem total_strandsVals_cons (φ : Mark → ZMod 2) (f : End → ZMod 2) (s : Strand)
    (L : List Strand) :
    total φ (strandsVals f (s :: L)) = f s.1 * wordSum φ s.2.1 + total φ (strandsVals f L) :=
  rfl

theorem total_strandsVals_perm (φ : Mark → ZMod 2) (f : End → ZMod 2) {L L' : List Strand}
    (h : L.Perm L') : total φ (strandsVals f L) = total φ (strandsVals f L') :=
  total_perm (h.map _)

theorem total_strandsVals_congr (φ : Mark → ZMod 2) {f f' : End → ZMod 2} {L : List Strand}
    (h : ∀ s ∈ L, f s.1 = f' s.1) :
    total φ (strandsVals f L) = total φ (strandsVals f' L) :=
  congrArg (total φ) (List.map_congr_left fun s hs => by rw [h s hs])

/-- Of the edges with pairwise different starts and stops, those other than the one that stops
and the one that starts at `ε` do not touch `ε`. -/
theorem not_touch {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {ε : End}
    {x y z : Strand} (hx : x ∈ d.strands) (hxe : x.2.2 = ε) (hy : y ∈ d.strands)
    (hye : y.1 = ε) (hz : z ∈ (d.strands.erase x).erase y) : z.1 ≠ ε ∧ z.2.2 ≠ ε := by
  have hn : d.strands.Nodup := List.Nodup.of_map _ hs
  obtain ⟨hzy, hz⟩ := ((hn.erase x).mem_erase_iff).1 hz
  obtain ⟨hzx, hz⟩ := hn.mem_erase_iff.1 hz
  exact ⟨fun e => hzy (List.inj_on_of_nodup_map hs hz hy (e.trans hye.symm)),
    fun e => hzx (List.inj_on_of_nodup_map ht hz hx (e.trans hxe.symm))⟩

/-- Joining at an end carries the flows back, with the same weights. -/
theorem exists_flow_of_fuse {V : ℕ → Prop} {ε : End} (hV : ∀ v, V v → ∀ l, End.leg v l ≠ ε)
    {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {x y : Strand}
    (hx : d.strandInto ε = some x) (hy : d.strandFrom ε = some y) (f : End → ZMod 2)
    (g : ℕ → ZMod 2) :
    (IsFlow V (fuse ε d) f →
      IsFlow V d (setAt f ε (if x.1 = ε then g 0 else f x.1)) ∧
      ∀ φ, weigh f g (fuse ε d) φ = weigh (setAt f ε (if x.1 = ε then g 0 else f x.1))
        (if x.1 = ε then fun k => g (k + 1) else g) d φ) ∧
    (x.1 = ε → (pairs d).Perm ((ε, ε) :: pairs (fuse ε d)) ∧
      (fuse ε d).loops.length = d.loops.length + 1) ∧
    (x.1 ≠ ε → (pairs d).Perm ((x.1, ε) :: (ε, y.2.2) :: (pairs (fuse ε d)).tail) ∧
      pairs (fuse ε d) = (x.1, y.2.2) :: (pairs (fuse ε d)).tail ∧
      (fuse ε d).loops.length = d.loops.length) := by
  have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
  have hym : y ∈ d.strands := List.mem_of_find?_eq_some hy
  have hxe : x.2.2 = ε := by simpa using List.find?_some hx
  have hye : y.1 = ε := by simpa using List.find?_some hy
  have hn : d.strands.Nodup := List.Nodup.of_map _ hs
  have hlaw : ∀ (f : End → ZMod 2) a,
      (∀ v, V v → f (End.leg v 0) + f (End.leg v 1) + f (End.leg v 2) = 0) →
      ∀ v, V v → setAt f ε a (End.leg v 0) + setAt f ε a (End.leg v 1) +
        setAt f ε a (End.leg v 2) = 0 := fun f a h v hv => by
    rw [setAt_of_ne (hV v hv 0), setAt_of_ne (hV v hv 1), setAt_of_ne (hV v hv 2)]
    exact h v hv
  by_cases he : x.1 = ε
  · have hxy : x = y := List.inj_on_of_nodup_map hs hxm hym (he.trans hye.symm)
    subst hxy
    rw [fuse_of_eq hx hy, if_pos he, if_pos he]
    have hp := List.perm_cons_erase hxm
    have hoff : ∀ z ∈ d.strands.erase x, z.1 ≠ ε ∧ z.2.2 ≠ ε := fun z hz =>
      ⟨fun e => (hn.mem_erase_iff.1 hz).1
        (List.inj_on_of_nodup_map hs (List.mem_of_mem_erase hz) hxm (e.trans he.symm)),
      fun e => (hn.mem_erase_iff.1 hz).1
        (List.inj_on_of_nodup_map ht (List.mem_of_mem_erase hz) hxm (e.trans hxe.symm))⟩
    refine ⟨fun hf => ⟨⟨?_, hlaw f _ hf.2⟩, fun φ => ?_⟩, fun _ => ⟨?_, by simp⟩,
      fun h => absurd he h⟩
    · rintro p hp'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp'
      rcases List.mem_cons.1 (hp.subset hz) with rfl | hz
      · show setAt f ε _ z.1 = setAt f ε _ z.2.2
        rw [he, hxe]
      · show setAt f ε _ z.1 = setAt f ε _ z.2.2
        rw [setAt_of_ne (hoff z hz).1, setAt_of_ne (hoff z hz).2]
        exact hf.eq hz
    · rw [weigh_eq, weigh_eq, total_strandsVals_perm φ _ hp, total_strandsVals_cons, he,
        setAt_self, total_strandsVals_congr φ (fun z hz => setAt_of_ne (hoff z hz).1)]
      show total φ (strandsVals f (d.strands.erase x)) +
        (g 0 * wordSum φ x.2.1 + total φ (loopsVals (fun k => g (k + 1)) d.loops)) = _
      ring
    · have := hp.map fun s : Strand => (s.1, s.2.2)
      rw [List.map_cons, he, hxe] at this
      exact this
  · have hxy : x ≠ y := fun e => he (e ▸ hye)
    rw [fuse_of_ne hx hy hxy, if_neg he, if_neg he]
    have hye' : y ∈ d.strands.erase x := hn.mem_erase_iff.2 ⟨Ne.symm hxy, hym⟩
    have hp : d.strands.Perm (x :: y :: (d.strands.erase x).erase y) :=
      (List.perm_cons_erase hxm).trans ((List.perm_cons_erase hye').cons x)
    have hy2 : y.2.2 ≠ ε := fun e => hxy (List.inj_on_of_nodup_map ht hxm hym (hxe.trans e.symm))
    refine ⟨fun hf => ?_, fun h => absurd h he, fun _ => ⟨?_, rfl, rfl⟩⟩
    · have hnew : f x.1 = f y.2.2 := hf.eq (s := (x.1, x.2.1 ++ y.2.1, y.2.2)) List.mem_cons_self
      refine ⟨⟨?_, hlaw f _ hf.2⟩, fun φ => ?_⟩
      · rintro p hp'
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp'
        show setAt f ε _ z.1 = setAt f ε _ z.2.2
        rcases List.mem_cons.1 (hp.subset hz) with rfl | hz
        · rw [hxe, setAt_self, setAt_of_ne he]
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [hye, setAt_self, setAt_of_ne hy2]
          exact hnew
        · obtain ⟨h1, h2⟩ := not_touch hs ht hxm hxe hym hye hz
          rw [setAt_of_ne h1, setAt_of_ne h2]
          exact hf.eq (List.mem_cons_of_mem _ hz)
      · rw [weigh_eq, weigh_eq, total_strandsVals_perm φ _ hp]
        show f x.1 * wordSum φ (x.2.1 ++ y.2.1) +
          total φ (strandsVals f ((d.strands.erase x).erase y)) + _ = _
        rw [total_strandsVals_cons, total_strandsVals_cons, setAt_of_ne he, hye, setAt_self,
          total_strandsVals_congr φ (fun z hz => setAt_of_ne
            (not_touch hs ht hxm hxe hym hye hz).1), wordSum_append]
        show _ + total φ (loopsVals g d.loops) = _
        ring
    · have := hp.map fun s : Strand => (s.1, s.2.2)
      rw [List.map_cons, List.map_cons, hxe, hye] at this
      exact this

/-- The edge that stops at an end has the same ends in diagrams with the same edges. -/
theorem strandInto_of_pairs_perm {a b : Diagram σ} (h : (pairs b).Perm (pairs a))
    (ht : b.stops.Nodup) {ε : End} {x : Strand} (hx : a.strandInto ε = some x) :
    ∃ x', b.strandInto ε = some x' ∧ x'.1 = x.1 := by
  have hxe : x.2.2 = ε := by simpa using List.find?_some hx
  obtain ⟨z, hz, hze⟩ := List.mem_map.1 (h.symm.subset
    (List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, rfl⟩ : (x.1, x.2.2) ∈ pairs a))
  obtain ⟨h1, h2⟩ := Prod.mk.inj hze
  exact ⟨z, ArrowFlow.find?_eq_some_of_unique hz (by simpa using h2.trans hxe) fun q hq hqe =>
    List.inj_on_of_nodup_map ht hq hz ((of_decide_eq_true hqe : q.2.2 = ε).trans
      (h2.trans hxe).symm), h1⟩

/-- The edge that starts at an end has the same ends in diagrams with the same edges. -/
theorem strandFrom_of_pairs_perm {a b : Diagram σ} (h : (pairs b).Perm (pairs a))
    (hs : b.starts.Nodup) {ε : End} {x : Strand} (hx : a.strandFrom ε = some x) :
    ∃ x', b.strandFrom ε = some x' ∧ x'.1 = x.1 ∧ x'.2.2 = x.2.2 := by
  have hxe : x.1 = ε := by simpa using List.find?_some hx
  obtain ⟨z, hz, hze⟩ := List.mem_map.1 (h.symm.subset
    (List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, rfl⟩ : (x.1, x.2.2) ∈ pairs a))
  obtain ⟨h1, h2⟩ := Prod.mk.inj hze
  exact ⟨z, ArrowFlow.find?_eq_some_of_unique hz (by simpa using h1.trans hxe) fun q hq hqe =>
    List.inj_on_of_nodup_map hs hq hz ((of_decide_eq_true hqe : q.1 = ε).trans
      (h1.trans hxe).symm), h1, h2⟩

theorem selfPairing_congr' {d : Diagram σ} {f : End → ZMod 2} {g : ℕ → ZMod 2}
    {d' : Diagram σ} {f' : End → ZMod 2} {g' : ℕ → ZMod 2}
    (hn : d'.chords = d.chords) (h : ∀ φ, weigh f g d φ = weigh f' g' d' φ) :
    selfPairing f g d = selfPairing f' g' d' :=
  selfPairing_congr (by rw [hn]) h

/-- Joining at an end keeps agreement. -/
theorem Agree.fuse {V : ℕ → Prop} {a b : Diagram σ} (h : Agree V a b) (hs : a.starts.Nodup)
    (ht : a.stops.Nodup) {ε : End} (hV : ∀ v, V v → ∀ l, End.leg v l ≠ ε) :
    Agree V (Diagram.fuse ε a) (Diagram.fuse ε b) := by
  obtain ⟨hs', ht'⟩ := nodup_of_pairs_perm h.1 hs ht
  cases hx : a.strandInto ε with
  | none =>
    have hb : b.strandInto ε = none := by
      cases hb : b.strandInto ε with
      | none => rfl
      | some x =>
        obtain ⟨z, hz, -⟩ := strandInto_of_pairs_perm h.1.symm ht hb
        rw [hx] at hz
        cases hz
    rw [fuse_of_strandInto_eq_none hx, fuse_of_strandInto_eq_none hb]
    exact h
  | some x =>
    cases hy : a.strandFrom ε with
    | none =>
      have hb : b.strandFrom ε = none := by
        cases hb : b.strandFrom ε with
        | none => rfl
        | some y =>
          obtain ⟨z, hz, -⟩ := strandFrom_of_pairs_perm h.1.symm hs hb
          rw [hy] at hz
          cases hz
      rw [fuse_of_strandFrom_eq_none hy, fuse_of_strandFrom_eq_none hb]
      exact h
    | some y =>
      obtain ⟨x', hx', ex⟩ := strandInto_of_pairs_perm h.1 ht' hx
      obtain ⟨y', hy', -, ey⟩ := strandFrom_of_pairs_perm h.1 hs' hy
      obtain ⟨-, ha1, ha2⟩ := exists_flow_of_fuse hV hs ht hx hy (fun _ => 0) (fun _ => 0)
      obtain ⟨-, hb1, hb2⟩ := exists_flow_of_fuse hV hs' ht' hx' hy' (fun _ => 0) (fun _ => 0)
      rw [ex] at hb1 hb2
      rw [ey] at hb2
      have key : (pairs (Diagram.fuse ε b)).Perm (pairs (Diagram.fuse ε a)) ∧
          (Diagram.fuse ε b).loops.length = (Diagram.fuse ε a).loops.length := by
        by_cases he : x.1 = ε
        · exact ⟨(((hb1 he).1.symm.trans h.1).trans (ha1 he).1).cons_inv,
            by rw [(ha1 he).2, (hb1 he).2, h.2.1]⟩
        · refine ⟨?_, by rw [(ha2 he).2.2, (hb2 he).2.2, h.2.1]⟩
          rw [(ha2 he).2.1, (hb2 he).2.1]
          exact ((((hb2 he).1.symm.trans h.1).trans (ha2 he).1).cons_inv.cons_inv).cons _
      refine ⟨key.1, key.2, fun f g hf => ?_⟩
      obtain ⟨hf₀, hwa⟩ := (exists_flow_of_fuse hV hs ht hx hy f g).1 hf
      obtain ⟨-, hwb⟩ := (exists_flow_of_fuse hV hs' ht' hx' hy' f g).1 (hf.congr key.1)
      rw [ex] at hwb
      rw [selfPairing_congr' (chords_fuse ε a).symm hwa,
        selfPairing_congr' (chords_fuse ε b).symm hwb]
      exact h.2.2 _ _ hf₀

theorem weigh_mapEnds (h : End → End) (d : Diagram σ) (f : End → ZMod 2) (g : ℕ → ZMod 2)
    (φ : Mark → ZMod 2) : weigh f g (d.mapEnds h) φ = weigh (f ∘ h) g d φ := by
  simp [weigh, valued, Diagram.mapEnds, List.map_map, Function.comp_def]

theorem pairs_mapEnds (h : End → End) (d : Diagram σ) :
    pairs (d.mapEnds h) = (pairs d).map (Prod.map h h) := by
  simp [pairs, Diagram.mapEnds, List.map_map, Function.comp_def, Prod.map]

/-- Renaming the ends keeps agreement. -/
theorem Agree.mapEnds {V V' : ℕ → Prop} {a b : Diagram σ} (h : Agree V a b) (e : End → End)
    (hV : ∀ v, V v → ∃ v', V' v' ∧ ∀ l, e (End.leg v l) = End.leg v' l) :
    Agree V' (a.mapEnds e) (b.mapEnds e) := by
  refine ⟨by rw [pairs_mapEnds, pairs_mapEnds]; exact h.1.map _, h.2.1, fun f g hf => ?_⟩
  rw [selfPairing_congr' (d := a.mapEnds e) (f' := f ∘ e) (g' := g) (d' := a) rfl
      (weigh_mapEnds e a f g),
    selfPairing_congr' (d := b.mapEnds e) (f' := f ∘ e) (g' := g) (d' := b) rfl
      (weigh_mapEnds e b f g)]
  refine h.2.2 _ _ ⟨fun p hp => ?_, fun v hv => ?_⟩
  · exact hf.1 (e p.1, e p.2) (by rw [pairs_mapEnds]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  · obtain ⟨v', hv', he⟩ := hV v hv
    simpa [Function.comp_apply, he] using hf.2 v' hv'

theorem Agree.setVertices {V : ℕ → Prop} {a b : Diagram σ} (h : Agree V a b) (vs ws : List Bool) :
    Agree V (a.setVertices vs) (b.setVertices ws) :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem Agree.setEnds {V : ℕ → Prop} {a b : Diagram σ} (h : Agree V a b) (n m : ℕ) :
    Agree V (a.setEnds n) (b.setEnds m) :=
  ⟨h.1, h.2.1, h.2.2⟩

theorem pairs_compact (d : Diagram σ) : pairs (compact d) = pairs d :=
  pairs_reword (fun s => s.2.1.map _) rfl

/-- Forgetting crossings without marks keeps agreement. -/
theorem Agree.compact {V : ℕ → Prop} {a b : Diagram σ} (h : Agree V a b)
    (ha : ∀ x ∈ a.marks, ∀ c, x.chord = some c → c < a.chords.length)
    (hb : ∀ x ∈ b.marks, ∀ c, x.chord = some c → c < b.chords.length) :
    Agree V (Diagram.compact a) (Diagram.compact b) := by
  refine ⟨by rw [pairs_compact, pairs_compact]; exact h.1, ?_, fun f g hf => ?_⟩
  · exact (List.length_map _).trans (h.2.1.trans (List.length_map _).symm)
  · rw [selfPairing_compact ha, selfPairing_compact hb]
    exact h.2.2 f g (hf.congr (by rw [pairs_compact]))

/-! ### The shape given by a skeleton -/

theorem relisted_trans {a b c : Diagram σ} (h : Relisted a b) (h' : Relisted b c) :
    Relisted a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.1.trans h.2.2.2.2.1, h'.2.2.2.2.2.trans h.2.2.2.2.2⟩

/-- Valid diagrams with one skeleton have skeleta that are written differently. -/
theorem relisted_of_skeletonOf_eq {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (h : skeletonOf a = skeletonOf b) :
    Relisted (a.skeleton : Diagram Unit) b.skeleton := by
  unfold skeletonOf at h
  rw [proper_eq ha, proper_eq hb] at h
  exact Relation.EqvGen.rec (motive := fun x y _ => Relisted x y) (fun _ _ e => e.2)
    (fun _ => ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, rfl⟩) (fun _ _ _ e => relisted_symm' e)
    (fun _ _ _ _ _ e e' => relisted_trans e e') (Quot.eqvGen_exact h)

theorem pairs_skeleton (d : Diagram Bool) : pairs (d.skeleton : Diagram Unit) = pairs d := by
  simp [pairs, Diagram.skeleton, List.map_map, Function.comp_def]

/-- Two diagrams with one shape: the same numbers of ends, the same vertices, the same edges
and the same number of closed components. -/
theorem shape_of_relisted {a b : Diagram Bool}
    (h : Relisted (a.skeleton : Diagram Unit) b.skeleton) :
    b.ends = a.ends ∧ b.vertices = a.vertices ∧ b.caps = a.caps ∧
      (pairs b).Perm (pairs a) ∧ b.loops.length = a.loops.length := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · rw [← pairs_skeleton, ← pairs_skeleton]
    exact h.2.2.2.2.1.map _
  · have hl : (b.skeleton : Diagram Unit).loops.length =
        (a.skeleton : Diagram Unit).loops.length := by
      simpa using congrArg List.length h.2.2.2.2.2
    simpa [Diagram.skeleton] using hl

theorem strandAt_of_pairs_perm {a b : Diagram σ} (h : (pairs b).Perm (pairs a))
    (hb : b.HasSkeleton) {ε : End} {x : Strand} (hx : a.strandAt ε = some x) :
    ∃ x', b.strandAt ε = some x' ∧ x'.1 = x.1 ∧ x'.2.2 = x.2.2 := by
  have hxe : x.1 = ε ∨ x.2.2 = ε := by simpa using List.find?_some hx
  obtain ⟨z, hz, hze⟩ := List.mem_map.1 (h.symm.subset
    (List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, rfl⟩ : (x.1, x.2.2) ∈ pairs a))
  obtain ⟨h1, h2⟩ := Prod.mk.inj hze
  exact ⟨z, ArrowFlow.find?_eq_some_of_unique hz (by simpa [h1, h2] using hxe) fun q hq hqe =>
    eq_of_at hb hq hz (of_decide_eq_true hqe) (by simpa [h1, h2] using hxe), h1, h2⟩

theorem strandAt_eq_none {a b : Diagram σ} (h : (pairs b).Perm (pairs a)) (ha : a.HasSkeleton)
    {ε : End} (hx : a.strandAt ε = none) : b.strandAt ε = none := by
  cases hb : b.strandAt ε with
  | none => rfl
  | some x =>
    obtain ⟨z, hz, -⟩ := strandAt_of_pairs_perm h.symm ha hb
    rw [hx] at hz
    cases hz

theorem isOut_eq {a b : Diagram σ} (h : (pairs b).Perm (pairs a)) (e : End) :
    b.isOut e = a.isOut e := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff, stops_eq_pairs, stops_eq_pairs]
  exact (h.map _).mem_iff

theorem isSome_strandFrom_eq {a b : Diagram σ} (h : (pairs b).Perm (pairs a)) (e : End) :
    (b.strandFrom e).isSome = (a.strandFrom e).isSome := by
  rw [Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff, starts_eq_pairs,
    starts_eq_pairs]
  exact (h.map _).mem_iff

/-! ### Orientation switches -/

/-- Switching an edge keeps the weights of flows. -/
theorem switchWith_facts {a : Diagram Bool} (ha : a.HasSkeleton) {ε : End} {s : Strand}
    (hs : a.strandAt ε = some s) :
    pairs (switch ε a) = (pairs a).map (fun p => if p = (s.1, s.2.2) then p.swap else p) ∧
    (switch ε a).loops.length = a.loops.length ∧
    (switch ε a).vertices.length = a.vertices.length ∧
    (switch ε a).chords.length = a.chords.length ∧
    ∀ f g φ, f s.1 = f s.2.2 → weigh f g (switch ε a) φ = weigh f g a φ := by
  have hsm : s ∈ a.strands := List.mem_of_find?_eq_some hs
  have hiff : ∀ t ∈ a.strands, (t.1, t.2.2) = (s.1, s.2.2) ↔ t = s := fun t ht =>
    ⟨fun e => ha.eq_of_start ht hsm (Prod.mk.inj e).1, fun e => e ▸ rfl⟩
  have hflip : ∀ (e : End) (vs : List Bool), (flipAt e vs).length = vs.length := fun e vs => by
    unfold flipAt
    split
    · split_ifs <;> simp
    · rfl
  unfold SKTG.switch switchWith
  rw [hs]
  simp only [Diagram.switch, hs]
  refine ⟨?_, rfl, by simp [hflip], by simp, fun f g φ he => ?_⟩
  · simp only [pairs, setVertices, setStrands, setChords, strands_mk, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply]
    by_cases h : t = s
    · subst h
      simp
    · rw [if_neg h, if_neg fun e => h ((hiff t ht).1 e)]
  · simp only [weigh, valued, setVertices, setStrands, setChords, strands_mk, loops_mk,
      List.map_map]
    simp only [total, List.map_append, List.sum_append, List.map_map]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun t _ => ?_))
    simp only [Function.comp_apply]
    split_ifs with h
    · subst h
      rw [← he, wordSum, wordSum, ((List.reverse_perm _).map φ).sum_eq]
    · rfl

/-- Switching an edge keeps agreement. -/
theorem agree_switch {a b : Diagram Bool} (h : Agree (vertexSet a) a b) (ha : a.HasSkeleton)
    (hb : b.HasSkeleton) (ε : End) :
    Agree (vertexSet (switch ε a)) (switch ε a) (switch ε b) := by
  cases hs : a.strandAt ε with
  | none =>
    have hs' := strandAt_eq_none h.1 ha hs
    unfold SKTG.switch switchWith
    rw [hs, hs']
    exact h
  | some s =>
    obtain ⟨s', hs', e1, e2⟩ := strandAt_of_pairs_perm h.1 hb hs
    obtain ⟨p, l, v, c, w⟩ := switchWith_facts ha hs
    obtain ⟨p', l', -, c', w'⟩ := switchWith_facts hb hs'
    have hp : (pairs (switch ε b)).Perm (pairs (switch ε a)) := by
      rw [p, p', e1, e2]
      exact h.1.map _
    refine ⟨hp, by rw [l, l', h.2.1], fun f g hf => ?_⟩
    have hf₀ : IsFlow (vertexSet a) a f := by
      refine ⟨fun q hq => ?_, fun u hu => hf.2 u (show u < _ by rw [v]; exact hu)⟩
      have := hf.1 _ (by rw [p]; exact List.mem_map.2 ⟨q, hq, rfl⟩)
      split_ifs at this
      · exact this.symm
      · exact this
    have he : f s.1 = f s.2.2 := hf₀.eq (List.mem_of_find?_eq_some hs)
    rw [selfPairing_congr c (w f g · he), selfPairing_congr c' (w' f g · (by rw [e1, e2, he]))]
    exact h.2.2 f g hf₀

/-- Switching a closed component keeps agreement. -/
theorem agree_switchLoop {a b : Diagram Bool} (h : Agree (vertexSet a) a b) (k : ℕ) :
    Agree (vertexSet (switchLoop not k a)) (switchLoop not k a) (switchLoop not k b) := by
  have key : ∀ d : Diagram Bool, pairs (switchLoop not k d) = pairs d ∧
      (switchLoop not k d).vertices = d.vertices ∧
      (switchLoop not k d).loops.length = d.loops.length ∧
      (switchLoop not k d).chords.length = d.chords.length ∧
      ∀ f g φ, weigh f g (switchLoop not k d) φ = weigh f g d φ := fun d => by
    unfold switchLoop
    cases hs : d.loops[k]? with
    | none => exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | some w =>
      refine ⟨rfl, rfl, List.length_set, by simp, fun f g φ => ?_⟩
      rw [weigh_eq, weigh_eq]
      refine congrArg (_ + ·) (total_loopsVals_congr φ g (List.forall₂_iff_get.2
        ⟨List.length_set, fun i hi hi' => ?_⟩))
      obtain ⟨hk, hkw⟩ := List.getElem?_eq_some_iff.1 hs
      by_cases e : i = k
      · subst e
        simp [hkw, List.reverse_perm]
      · simp [Ne.symm e]
  obtain ⟨p, v, l, c, w⟩ := key a
  obtain ⟨p', -, l', c', w'⟩ := key b
  refine ⟨by rw [p, p']; exact h.1, by rw [l, l', h.2.1], fun f g hf => ?_⟩
  rw [selfPairing_congr c (w f g), selfPairing_congr c' (w' f g)]
  exact h.2.2 f g ⟨fun q hq => hf.1 q (by rw [p]; exact hq),
    fun u hu => hf.2 u (show u < _ by rw [v]; exact hu)⟩

/-! ### Doubling -/

/-- The self-pairing after doubling an edge with the word `w`, the near copy having the value
`N` and the far one `F`, is that before with the value `N + F` on the edge. -/
theorem sum_double (signs : List Bool) (t : Bool) (w : List Mark)
    (L : List (ZMod 2 × List Mark)) (N F : ZMod 2)
    (hw : ∀ x ∈ w, ∀ c, x.chord = some c → c < signs.length)
    (hL : ∀ p ∈ L, ∀ x ∈ p.2, ∀ c, x.chord = some c → c < signs.length)
    (val : (Mark → ZMod 2) → ZMod 2)
    (hval : ∀ φ, val φ = total (fun x => wordSum φ (doubleMark signs t w false x)) L +
      N * wordSum (fun x => wordSum φ (doubleMark signs t w false x)) w +
      F * wordSum (fun x => wordSum φ (doubleMark signs t w true x)) w) :
    ∑ c ∈ Finset.range (signs.length + signs.length + signs.length + signs.length),
        val (ind (Mark.over c)) * val (ind (Mark.under c)) =
      ∑ c ∈ Finset.range signs.length, (total (ind (Mark.over c)) ((N + F, w) :: L)) *
        total (ind (Mark.under c)) ((N + F, w) :: L) := by
  set n := signs.length
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c < n := Finset.mem_range.1 hc
  have hlin : ∀ (k : ZMod 2) (ψ : Mark → ZMod 2) (u : List Mark),
      wordSum (fun x => k * ψ x) u = k * wordSum ψ u := fun k ψ u => by
    simp [wordSum, List.sum_map_mul_left]
  have htot : ∀ (k : ZMod 2) (ψ : Mark → ZMod 2),
      total (fun x => k * ψ x) L = k * total ψ L := fun k ψ => by
    unfold total
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun p _ => by rw [hlin]; ring)
  have hev : ∀ (m m' : Mark) (a b : ZMod 2),
      (∀ x, (∀ i, x.chord = some i → i < n) →
        wordSum (ind m) (doubleMark signs t w false x) = a * ind m' x ∧
        wordSum (ind m) (doubleMark signs t w true x) = b * ind m' x) →
      val (ind m) = a * (total (ind m') L + N * wordSum (ind m') w) +
        b * (F * wordSum (ind m') w) := fun m m' a b h => by
    rw [hval]
    have e1 : total (fun x => wordSum (ind m) (doubleMark signs t w false x)) L =
        total (fun x => a * ind m' x) L :=
      congrArg List.sum (List.map_congr_left fun p hp => congrArg (p.1 * ·)
        (wordSum_congr fun x hx => (h x (hL p hp x hx)).1))
    rw [e1, htot, wordSum_congr fun x hx => (h x (hw x hx)).1, hlin,
      wordSum_congr fun x hx => (h x (hw x hx)).2, hlin]
    ring
  set cu : ZMod 2 := if Mark.under c ∈ w then 1 else 0
  set co : ZMod 2 := if Mark.over c ∈ w then 1 else 0
  have hover : ∀ (j : ℕ) (a b : ZMod 2),
      (j = c ∧ a = 1 ∧ b = 0) ∨ (j = n + c ∧ a = 0 ∧ b = 1) ∨
        (j = n + n + c ∧ a = cu ∧ b = 0) ∨ (j = n + n + n + c ∧ a = 0 ∧ b = cu) →
      ∀ x, (∀ i, x.chord = some i → i < n) →
        wordSum (ind (Mark.over j)) (doubleMark signs t w false x) = a * ind (Mark.over c) x ∧
        wordSum (ind (Mark.over j)) (doubleMark signs t w true x) = b * ind (Mark.over c) x := by
    intro j a b hj x hx
    have hinj : ∀ p q : ℕ, Mark.over p = Mark.over q ↔ p = q :=
      fun p q => ⟨fun e => Sum.inl.inj (Sum.inl.inj e), congrArg Mark.over⟩
    rcases x with (i | i) | u
    · have hi : i < n := hx i rfl
      have key : ∀ φ : Mark → ZMod 2,
          wordSum φ (doubleMark signs t w false (Mark.over i)) = φ (Mark.over (i)) +
            (if Mark.under i ∈ w then 1 else 0) * φ (Mark.over (i + 2 * n)) ∧
          wordSum φ (doubleMark signs t w true (Mark.over i)) = φ (Mark.over (i + n)) +
            (if Mark.under i ∈ w then 1 else 0) * φ (Mark.over (i + n + 2 * n)) := fun φ => by
        constructor <;> simp only [doubleMark, Bool.false_eq_true, if_false, if_true, add_zero] <;>
          split_ifs <;> simp [wordSum, n, add_comm]
      show wordSum _ (doubleMark signs t w false (Mark.over i)) = _ * ind _ (Mark.over i) ∧
        wordSum _ (doubleMark signs t w true (Mark.over i)) = _ * ind _ (Mark.over i)
      rw [(key _).1, (key _).2]
      simp only [ind, hinj, cu] at hj ⊢
      by_cases hic : i = c
      on_goal 1 => subst hic
      all_goals rcases hj with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals constructor <;> split_ifs <;> first
        | (exfalso; omega)
        | simp
    · have hne : ∀ p q, Mark.under p ≠ Mark.over q := fun p q e => by cases e
      show wordSum _ (doubleMark signs t w false (Mark.under i)) = _ * ind _ (Mark.under i) ∧
        wordSum _ (doubleMark signs t w true (Mark.under i)) = _ * ind _ (Mark.under i)
      constructor <;> simp only [doubleMark] <;> split_ifs <;> simp [wordSum, ind, hne]
    · have hne : ∀ q, Mark.wen ≠ Mark.over q := fun q e => by cases e
      show wordSum _ (doubleMark signs t w false Mark.wen) = _ * ind _ Mark.wen ∧
        wordSum _ (doubleMark signs t w true Mark.wen) = _ * ind _ Mark.wen
      constructor <;> simp [doubleMark, wordSum, ind, hne]
  have hunder : ∀ (j : ℕ) (a b : ZMod 2),
      (j = c ∧ a = 1 ∧ b = 0) ∨ (j = n + c ∧ a = co ∧ b = 0) ∨
        (j = n + n + c ∧ a = 0 ∧ b = 1) ∨ (j = n + n + n + c ∧ a = 0 ∧ b = co) →
      ∀ x, (∀ i, x.chord = some i → i < n) →
        wordSum (ind (Mark.under j)) (doubleMark signs t w false x) = a * ind (Mark.under c) x ∧
        wordSum (ind (Mark.under j)) (doubleMark signs t w true x) = b * ind (Mark.under c) x := by
    intro j a b hj x hx
    have hinj : ∀ p q : ℕ, Mark.under p = Mark.under q ↔ p = q :=
      fun p q => ⟨fun e => Sum.inr.inj (Sum.inl.inj e), congrArg Mark.under⟩
    rcases x with (i | i) | u
    · have hne : ∀ p q, Mark.over p ≠ Mark.under q := fun p q e => by cases e
      show wordSum _ (doubleMark signs t w false (Mark.over i)) = _ * ind _ (Mark.over i) ∧
        wordSum _ (doubleMark signs t w true (Mark.over i)) = _ * ind _ (Mark.over i)
      constructor <;> simp only [doubleMark] <;> split_ifs <;> simp [wordSum, ind, hne]
    · have hi : i < n := hx i rfl
      have key : ∀ φ : Mark → ZMod 2,
          wordSum φ (doubleMark signs t w false (Mark.under i)) = φ (Mark.under (i)) +
            (if Mark.over i ∈ w then 1 else 0) * φ (Mark.under (i + n)) ∧
          wordSum φ (doubleMark signs t w true (Mark.under i)) = φ (Mark.under (i + 2 * n)) +
            (if Mark.over i ∈ w then 1 else 0) * φ (Mark.under (i + 2 * n + n)) := fun φ => by
        constructor <;> simp only [doubleMark, Bool.false_eq_true, if_false, if_true, add_zero] <;>
          split_ifs <;> simp [wordSum, n, add_comm]
      show wordSum _ (doubleMark signs t w false (Mark.under i)) = _ * ind _ (Mark.under i) ∧
        wordSum _ (doubleMark signs t w true (Mark.under i)) = _ * ind _ (Mark.under i)
      rw [(key _).1, (key _).2]
      simp only [ind, hinj, co] at hj ⊢
      by_cases hic : i = c
      on_goal 1 => subst hic
      all_goals rcases hj with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals constructor <;> split_ifs <;> first
        | (exfalso; omega)
        | simp
    · have hne : ∀ q, Mark.wen ≠ Mark.under q := fun q e => by cases e
      show wordSum _ (doubleMark signs t w false Mark.wen) = _ * ind _ Mark.wen ∧
        wordSum _ (doubleMark signs t w true Mark.wen) = _ * ind _ Mark.wen
      constructor <;> simp [doubleMark, wordSum, ind, hne]
  rw [hev _ _ _ _ (hover c 1 0 (Or.inl ⟨rfl, rfl, rfl⟩)),
    hev _ _ _ _ (hunder c 1 0 (Or.inl ⟨rfl, rfl, rfl⟩)),
    hev _ _ _ _ (hover (n + c) 0 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
    hev _ _ _ _ (hunder (n + c) co 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
    hev _ _ _ _ (hover (n + n + c) cu 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
    hev _ _ _ _ (hunder (n + n + c) 0 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
    hev _ _ _ _ (hover (n + n + n + c) 0 cu (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))),
    hev _ _ _ _ (hunder (n + n + n + c) 0 co (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))),
    total_cons, total_cons]
  have ho : co * wordSum (ind (Mark.over c)) w = wordSum (ind (Mark.over c)) w := by
    simp only [co]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul, wordSum_eq_zero]
      exact fun x hx => if_neg fun (e : x = Mark.over c) => h (e ▸ hx)
  have hu : cu * wordSum (ind (Mark.under c)) w = wordSum (ind (Mark.under c)) w := by
    simp only [cu]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul, wordSum_eq_zero]
      exact fun x hx => if_neg fun (e : x = Mark.under c) => h (e ▸ hx)
  generalize wordSum (ind (Mark.over c)) w = o at ho ⊢
  generalize wordSum (ind (Mark.under c)) w = u at hu ⊢
  generalize total (ind (Mark.over c)) L = O
  generalize total (ind (Mark.under c)) L = U
  linear_combination (F * (U + N * u)) * ho + (F * (O + N * o) + F * F * co * o) * hu +
    (F * F * u) * ho

end Parity

end SKTG

end WFoamB
