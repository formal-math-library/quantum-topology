import Canon.Lemmas.WFoam.SKTG.FlowParityOps

/-!
# Flows modulo two under the unzip of knotted graphs

A flow on the unzipped diagram gives one on the diagram itself, on which the unzipped edge
carries the sum of the values of its two copies, with the same self-pairing.

## Main results

* `WFoamB.SKTG.Parity.agree_gaussUnary`: the operations with one input keep agreement.
-/

namespace WFoamB

namespace SKTG

namespace Parity

open Diagram

theorem total_map_flatMap (φ : Mark → ZMod 2) (G : Mark → List Mark)
    (L : List (ZMod 2 × List Mark)) :
    total φ (L.map fun p => (p.1, p.2.flatMap G)) = total (fun x => wordSum φ (G x)) L := by
  simp [total, List.map_map, Function.comp_def, wordSum_flatMap]

/-- The diagram in which the edge from the leg `0` of `v` to that of `v'` is doubled and its two
copies are separate edges, before they are joined to the edges next to them. -/
def split (v v' : ℕ) (s : Strand) (d : Diagram Bool) : Diagram Bool :=
  let D := doubleEdge v s.2.1 d
  let t := d.vertices.getD v true
  D.1.setStrands ((End.leg v 1, (if t then D.2.2 else D.2.1), End.leg v' 2) ::
    (End.leg v 2, (if t then D.2.1 else D.2.2), End.leg v' 1) ::
      D.1.strands.erase (s.1, D.2.1, s.2.2))

/-- The vertices that stay at an unzip. -/
abbrev otherVertices (v v' : ℕ) (d : Diagram Bool) : ℕ → Prop :=
  fun u => u < d.vertices.length ∧ u ≠ v ∧ u ≠ v'

section

variable {d : Diagram Bool} {v v' : ℕ} {s : Strand}

theorem erase_double_perm (hs : s ∈ d.strands) :
    ((doubleEdge v s.2.1 d).1.strands.erase (s.1, (doubleEdge v s.2.1 d).2.1, s.2.2)).Perm
      ((d.strands.erase s).map fun t =>
        (t.1, t.2.1.flatMap (doubleMark d.chords (d.vertices.getD v true) s.2.1 false),
          t.2.2)) := by
  have h := (List.perm_cons_erase hs).map fun t : Strand =>
    ((t.1, t.2.1.flatMap (doubleMark d.chords (d.vertices.getD v true) s.2.1 false), t.2.2) :
      Strand)
  rw [List.map_cons] at h
  have hm : (s.1, (doubleEdge v s.2.1 d).2.1, s.2.2) ∈ (doubleEdge v s.2.1 d).1.strands :=
    List.mem_map.2 ⟨s, hs, rfl⟩
  exact ((List.perm_cons_erase hm).symm.trans h).cons_inv

theorem pairs_split (hs : s ∈ d.strands) :
    (pairs (split v v' s d)).Perm ((End.leg v 1, End.leg v' 2) :: (End.leg v 2, End.leg v' 1) ::
      ((d.strands.erase s).map fun t => (t.1, t.2.2))) := by
  refine List.Perm.cons _ (List.Perm.cons _ ?_)
  have h := (erase_double_perm (v := v) hs).map fun t : Strand => (t.1, t.2.2)
  rw [List.map_map] at h
  exact h

theorem pairs_of_mem (hs : s ∈ d.strands) :
    (pairs d).Perm ((s.1, s.2.2) :: ((d.strands.erase s).map fun t => (t.1, t.2.2))) :=
  (List.perm_cons_erase hs).map _

theorem loops_length_split : (split v v' s d).loops.length = d.loops.length :=
  List.length_map _

variable (hd : d.Valid) (hs : s ∈ d.strands) (hs1 : s.1 = End.leg v 0)
  (hs2 : s.2.2 = End.leg v' 0)
include hd hs hs1 hs2 in
/-- A flow on the split diagram gives the self-pairing of a flow on the diagram. -/
theorem exists_flow_split (f : End → ZMod 2) (g : ℕ → ZMod 2)
    (hf : IsFlow (otherVertices v v' d) (split v v' s d) f) :
    IsFlow (vertexSet d) d (setAt (setAt f (End.leg v 0) (f (End.leg v 1) + f (End.leg v 2)))
        (End.leg v' 0) (f (End.leg v 1) + f (End.leg v 2))) ∧
      selfPairing f g (split v v' s d) =
        selfPairing (setAt (setAt f (End.leg v 0) (f (End.leg v 1) + f (End.leg v 2)))
          (End.leg v' 0) (f (End.leg v 1) + f (End.leg v 2))) g d := by
  set A := f (End.leg v 1)
  set B := f (End.leg v 2)
  set f₀ := setAt (setAt f (End.leg v 0) (A + B)) (End.leg v' 0) (A + B) with hf₀
  have hA : A = f (End.leg v' 2) := hf.1 (End.leg v 1, End.leg v' 2)
    ((pairs_split hs).symm.subset List.mem_cons_self)
  have hB : B = f (End.leg v' 1) := hf.1 (End.leg v 2, End.leg v' 1)
    ((pairs_split hs).symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hn : d.strands.Nodup := List.Nodup.of_map _ (HasSkeleton.nodup_starts hd.1)
  have hoff : ∀ z ∈ d.strands.erase s, f₀ z.1 = f z.1 ∧ f₀ z.2.2 = f z.2.2 := fun z hz => by
    obtain ⟨hne, hzm⟩ := hn.mem_erase_iff.1 hz
    have h1 : ∀ e, (s.1 = e ∨ s.2.2 = e) → z.1 ≠ e ∧ z.2.2 ≠ e := fun e he =>
      ⟨fun h => hne (eq_of_at hd.1 hzm hs (Or.inl h) he),
        fun h => hne (eq_of_at hd.1 hzm hs (Or.inr h) he)⟩
    obtain ⟨a1, a2⟩ := h1 _ (Or.inl hs1)
    obtain ⟨b1, b2⟩ := h1 _ (Or.inr hs2)
    exact ⟨(setAt_of_ne b1).trans (setAt_of_ne a1), (setAt_of_ne b2).trans (setAt_of_ne a2)⟩
  have hv'0 : f₀ (End.leg v' 0) = A + B := setAt_self _ _ _
  have hv0 : f₀ (End.leg v 0) = A + B := by
    by_cases h : End.leg v 0 = End.leg v' 0
    · rw [h, hv'0]
    · rw [hf₀, setAt_of_ne h, setAt_self]
  have hl : ∀ (u : ℕ) (l : Leg), l ≠ 0 → f₀ (End.leg u l) = f (End.leg u l) := fun u l hl =>
    (setAt_of_ne fun e => hl (leg_inj.1 e).2).trans (setAt_of_ne fun e => hl (leg_inj.1 e).2)
  refine ⟨⟨fun p hp => ?_, fun u hu => ?_⟩, ?_⟩
  · rcases List.mem_cons.1 ((pairs_of_mem hs).subset hp) with rfl | hp'
    · show f₀ s.1 = f₀ s.2.2
      rw [hs1, hs2, hv0, hv'0]
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp'
      show f₀ z.1 = f₀ z.2.2
      rw [(hoff z hz).1, (hoff z hz).2]
      exact hf.1 _ ((pairs_split hs).symm.subset
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp')))
  · rw [hl u 1 (by decide), hl u 2 (by decide)]
    by_cases h1 : u = v
    · rw [h1, hv0]
      rw [add_assoc]
      exact CharTwo.add_self_eq_zero (A + B)
    · by_cases h2 : u = v'
      · rw [h2, hv'0, ← hA, ← hB, add_assoc, add_comm B A]
        exact CharTwo.add_self_eq_zero (A + B)
      · rw [hf₀, setAt_of_ne fun e => h2 (leg_inj.1 e).1,
          setAt_of_ne fun e => h1 (leg_inj.1 e).1]
        exact hf.2 u ⟨hu, h1, h2⟩
  · set L := strandsVals f (d.strands.erase s) ++ loopsVals g d.loops with hL
    have hbound : ∀ x ∈ d.marks, ∀ c, x.chord = some c → c < d.chords.length :=
      fun x hx c hc => chord_lt hd hx hc
    set t := d.vertices.getD v true
    have hval : ∀ φ, weigh f g (split v v' s d) φ =
        total (fun x => wordSum φ (doubleMark d.chords t s.2.1 false x)) L +
        (if t then B else A) *
          wordSum (fun x => wordSum φ (doubleMark d.chords t s.2.1 false x)) s.2.1 +
        (if t then A else B) *
          wordSum (fun x => wordSum φ (doubleMark d.chords t s.2.1 true x)) s.2.1 := fun φ => by
      rw [hL, total_append, weigh_eq]
      show A * wordSum φ (if t then _ else _) + (B * wordSum φ (if t then _ else _) +
        total φ (strandsVals f _)) + total φ (loopsVals g (d.loops.map _)) = _
      rw [loopsVals_map, total_map_flatMap, total_strandsVals_perm φ f (erase_double_perm hs),
        show total φ (strandsVals f ((d.strands.erase s).map fun u =>
            (u.1, u.2.1.flatMap (doubleMark d.chords t s.2.1 false), u.2.2))) =
          total (fun x => wordSum φ (doubleMark d.chords t s.2.1 false x))
            (strandsVals f (d.strands.erase s)) by
          rw [← total_map_flatMap]
          simp [strandsVals, List.map_map, Function.comp_def]]
      have e1 : wordSum φ (doubleEdge v s.2.1 d).2.1 =
          wordSum (fun x => wordSum φ (doubleMark d.chords t s.2.1 false x)) s.2.1 :=
        wordSum_flatMap _ _ _
      have e2 : wordSum φ (doubleEdge v s.2.1 d).2.2 =
          wordSum (fun x => wordSum φ (doubleMark d.chords t s.2.1 true x)) s.2.1 :=
        wordSum_flatMap _ _ _
      rcases Bool.eq_false_or_eq_true (d.vertices.getD v true) with ht | ht <;>
        simp only [t, ht, Bool.false_eq_true, if_false, if_true] at e1 e2 ⊢ <;> rw [e1, e2] <;> ring
    have hlen : (split v v' s d).chords.length =
        d.chords.length + d.chords.length + d.chords.length + d.chords.length := by
      show (d.chords ++ d.chords ++ d.chords ++ d.chords).length = _
      simp only [List.length_append]
    have h0 : ∀ φ, weigh f₀ g d φ =
        total φ (((if t then B else A) + (if t then A else B), s.2.1) :: L) := fun φ => by
      rw [weigh_eq, total_strandsVals_perm φ f₀ (List.perm_cons_erase hs),
        total_strandsVals_cons, hs1, hv0, total_strandsVals_congr φ (fun z hz => (hoff z hz).1),
        total_cons, hL, total_append]
      cases t <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring
    unfold selfPairing
    rw [hlen]
    simp only [h0]
    refine sum_double d.chords t s.2.1 L _ _ (fun x hx => hbound x (mem_marks_of_mem_strand hs hx))
      (fun p hp x hx => ?_) _ hval
    have hp' : p.2 ∈ d.words := by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
        exact List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_of_mem_erase hz, rfl⟩)
      · refine List.mem_append_right _ ?_
        have := List.mem_map_of_mem (f := Prod.snd) hp
        rwa [loopsVals_map_snd] at this
    exact hbound x (List.mem_flatten.2 ⟨p.2, hp', hx⟩)

include hd hs in
/-- The split diagram has pairwise different starts and stops of edges. -/
theorem nodup_split (hu : Unzippable v v' d) :
    (split v v' s d).starts.Nodup ∧ (split v v' s d).stops.Nodup := by
  obtain ⟨-, -, ho1, ho2, hf1, hf2⟩ := hu
  have hleg : ∀ (u : ℕ) (p q : Leg), p ≠ q → End.leg u p ≠ End.leg u q :=
    fun u p q hpq e => hpq (leg_inj.1 e).2
  have hp := pairs_of_mem hs
  rw [starts_eq_pairs, stops_eq_pairs, ((pairs_split hs).map _).nodup_iff,
    ((pairs_split hs).map _).nodup_iff]
  have hsub : ∀ e, e ∈ ((d.strands.erase s).map fun t => (t.1, t.2.2)).map Prod.fst →
      e ∈ d.starts := fun e he => by
    rw [starts_eq_pairs]
    exact (hp.map _).symm.subset (List.mem_cons_of_mem _ he)
  have hsub' : ∀ e, e ∈ ((d.strands.erase s).map fun t => (t.1, t.2.2)).map Prod.snd →
      e ∈ d.stops := fun e he => by
    rw [stops_eq_pairs]
    exact (hp.map _).symm.subset (List.mem_cons_of_mem _ he)
  have n1 := HasSkeleton.nodup_starts hd.1
  have n2 := HasSkeleton.nodup_stops hd.1
  rw [starts_eq_pairs, (hp.map _).nodup_iff, List.map_cons, List.nodup_cons] at n1
  rw [stops_eq_pairs, (hp.map _).nodup_iff, List.map_cons, List.nodup_cons] at n2
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
  have hns : ∀ p, d.isOut (End.leg v p) = true → End.leg v p ∉ d.starts := fun p hp e =>
    HasSkeleton.not_mem_stops hd.1 e (isOut_iff.1 hp)
  have hnt : ∀ p, (d.strandFrom (End.leg v' p)).isSome → End.leg v' p ∉ d.stops := fun p hp =>
    HasSkeleton.not_mem_stops hd.1 (strandFrom_isSome_iff.1 hp)
  exact ⟨⟨⟨hleg v 1 2 (by decide), fun e => hns 1 ho1 (hsub _ e)⟩,
      fun e => hns 2 ho2 (hsub _ e), n1.2⟩,
    ⟨⟨hleg v' 2 1 (by decide), fun e => hnt 2 hf2 (hsub' _ e)⟩,
      fun e => hnt 1 hf1 (hsub' _ e), n2.2⟩⟩

end

/-- The unzip keeps the bound on the numbers of the crossings. -/
theorem chord_lt_unzipWith {d : Diagram Bool} (hd : d.Valid) {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s) (v' : ℕ) {A B : List Mark}
    (hA : A = (doubleEdge v s.2.1 d).2.1 ∨ A = (doubleEdge v s.2.1 d).2.2)
    (hB : B = (doubleEdge v s.2.1 d).2.1 ∨ B = (doubleEdge v s.2.1 d).2.2) :
    ∀ x ∈ (unzipWith v v' A B (doubleEdge v s.2.1 d).1).marks, ∀ c, x.chord = some c →
      c < (unzipWith v v' A B (doubleEdge v s.2.1 d).1).chords.length := by
  intro x hx c hc
  rw [chords_unzipWith]
  show c < (d.chords ++ d.chords ++ d.chords ++ d.chords).length
  simp only [List.length_append]
  have hs' : (doubleEdge v s.2.1 d).1.strandFrom (End.leg v 0) =
      some (s.1, (doubleEdge v s.2.1 d).2.1, s.2.2) := by
    show (d.bindMarks _).strandFrom _ = _
    rw [strandFrom_bindMarks, hs]
    rfl
  have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have hmem := (marks_unzipWith_perm hs' v' A B).subset (List.mem_append_left _ hx)
  obtain ⟨far, y, hy, hxy⟩ : ∃ far, ∃ y ∈ d.marks,
      x ∈ doubleMark d.chords (d.vertices.getD v true) s.2.1 far y := by
    have hw : ∀ {P : List Mark}, (P = (doubleEdge v s.2.1 d).2.1 ∨
        P = (doubleEdge v s.2.1 d).2.2) → x ∈ P → ∃ far, ∃ y ∈ d.marks,
        x ∈ doubleMark d.chords (d.vertices.getD v true) s.2.1 far y := by
      intro P hP hxP
      rcases hP with rfl | rfl <;> obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hxP <;>
        exact ⟨_, y, mem_marks_of_mem_strand hsm hy, hxy⟩
    rcases List.mem_append.1 hmem with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · exact hw hA hm
      · exact hw hB hm
    · have hm' : x ∈ (d.bindMarks
          (doubleMark d.chords (d.vertices.getD v true) s.2.1 false)).marks := hm
      rw [marks_bindMarks] at hm'
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hm'
      exact ⟨_, y, hy, hxy⟩
  rcases y with (i | i) | u
  · have hi := chord_lt hd hy (c := i) rfl
    change x ∈ doubleMark _ _ _ _ (Mark.over i) at hxy
    simp only [doubleMark] at hxy
    split_ifs at hxy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy <;>
      (try rcases hxy with rfl | rfl) <;>
      cases hc <;> omega
  · have hi := chord_lt hd hy (c := i) rfl
    change x ∈ doubleMark _ _ _ _ (Mark.under i) at hxy
    simp only [doubleMark] at hxy
    split_ifs at hxy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy <;>
      (try rcases hxy with rfl | rfl) <;>
      cases hc <;> omega
  · change x ∈ doubleMark _ _ _ _ Mark.wen at hxy
    simp only [doubleMark, List.mem_cons, List.not_mem_nil, or_false] at hxy
    subst hxy
    cases hc

/-- Unzipping keeps agreement. -/
theorem agree_unzipFrom {a b : Diagram Bool} (h : Agree (vertexSet a) a b) (ha : a.Valid)
    (hb : b.Valid) (hV : b.vertices = a.vertices) (v : ℕ) :
    Agree (vertexSet (unzipFrom v a)) (unzipFrom v a) (unzipFrom v b) := by
  cases hs : a.strandFrom (End.leg v 0) with
  | none =>
    have hs' : b.strandFrom (End.leg v 0) = none := by
      rw [← Option.not_isSome_iff_eq_none, isSome_strandFrom_eq h.1, hs]
      decide
    unfold unzipFrom
    rw [hs, hs']
    exact h
  | some s =>
    obtain ⟨s', hs', e1, e2⟩ :=
      strandFrom_of_pairs_perm h.1 (HasSkeleton.nodup_starts hb.1) hs
    obtain ⟨p, w, q⟩ := s
    obtain ⟨p', w', q'⟩ := s'
    obtain rfl : p' = p := e1
    obtain rfl : q' = q := e2
    unfold unzipFrom
    rw [hs, hs']
    rcases q' with i | ⟨v', l⟩ | c
    · exact h
    swap
    · exact h
    dsimp only
    have hiff : Unzippable v v' b ↔ Unzippable v v' a := by
      simp only [Unzippable, hV, isOut_eq h.1, isSome_strandFrom_eq h.1]
    by_cases hc : l = 0 ∧ Unzippable v v' a
    swap
    · rw [if_neg hc, if_neg fun e => hc ⟨e.1, hiff.1 e.2⟩]
      exact h
    rw [if_pos hc, if_pos (show l = 0 ∧ Unzippable v v' b from ⟨hc.1, hiff.2 hc.2⟩)]
    obtain ⟨rfl, hu⟩ := hc
    have hp : p' = End.leg v 0 := by simpa using List.find?_some hs
    subst hp
    replace hs : a.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0) := hs
    replace hs' : b.strandFrom (End.leg v 0) = some (End.leg v 0, w', End.leg v' 0) := hs'
    have hsm : (End.leg v 0, w, End.leg v' 0) ∈ a.strands := List.mem_of_find?_eq_some hs
    have hsm' : (End.leg v 0, w', End.leg v' 0) ∈ b.strands := List.mem_of_find?_eq_some hs'
    have hsplit : Agree (otherVertices v v' a) (split v v' (End.leg v 0, w, End.leg v' 0) a)
        (split v v' (End.leg v 0, w', End.leg v' 0) b) := by
      have hp : (pairs (split v v' (End.leg v 0, w', End.leg v' 0) b)).Perm
          (pairs (split v v' (End.leg v 0, w, End.leg v' 0) a)) :=
        (pairs_split hsm').trans (List.Perm.trans (((((pairs_of_mem hsm').symm.trans h.1).trans
          (pairs_of_mem hsm)).cons_inv.cons _).cons _) (pairs_split hsm).symm)
      refine ⟨hp, by rw [loops_length_split, loops_length_split, h.2.1], fun f g hf => ?_⟩
      have hf' : IsFlow (otherVertices v v' b) (split v v' (End.leg v 0, w', End.leg v' 0) b) f :=
        ⟨(hf.congr hp).1, fun u hu => hf.2 u ⟨hV ▸ hu.1, hu.2⟩⟩
      obtain ⟨hf₀, e⟩ := exists_flow_split ha hsm rfl rfl f g hf
      obtain ⟨-, e'⟩ := exists_flow_split hb hsm' rfl rfl f g hf'
      rw [e, e']
      exact h.2.2 _ g hf₀
    obtain ⟨hn1, hn2⟩ := nodup_split ha hsm hu
    have hneV : ∀ x, x = v ∨ x = v' → ∀ u, otherVertices v v' a u → ∀ (k l : Leg),
        End.leg u k ≠ End.leg x l := fun x hx u hu k l e => by
      rcases hx with rfl | rfl
      · exact hu.2.1 (leg_inj.1 e).1
      · exact hu.2.2 (leg_inj.1 e).1
    have h4 := ((((hsplit.fuse hn1 hn2 (ε := End.leg v 1)
        fun u hu k => hneV v (Or.inl rfl) u hu k 1).fuse
      (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2 (ε := End.leg v' 2)
        fun u hu k => hneV v' (Or.inr rfl) u hu k 2).fuse
      (nodup_fuse (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2).1
      (nodup_fuse (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2).2 (ε := End.leg v 2)
        fun u hu k => hneV v (Or.inl rfl) u hu k 2).fuse
      (nodup_fuse (nodup_fuse (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2).1
        (nodup_fuse (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2).2).1
      (nodup_fuse (nodup_fuse (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2).1
        (nodup_fuse (nodup_fuse hn1 hn2).1 (nodup_fuse hn1 hn2).2).2).2 (ε := End.leg v' 1)
        fun u hu k => hneV v' (Or.inr rfl) u hu k 1)
    have heq : ∀ (d : Diagram Bool) (u : List Mark),
        d.strandFrom (End.leg v 0) = some (End.leg v 0, u, End.leg v' 0) →
        unzipWith v v'
          (if d.vertices.getD v true then (doubleEdge v u d).2.2 else (doubleEdge v u d).2.1)
          (if d.vertices.getD v true then (doubleEdge v u d).2.1 else (doubleEdge v u d).2.2)
          (doubleEdge v u d).1 =
        ((fuse (End.leg v' 1) (fuse (End.leg v 2) (fuse (End.leg v' 2) (fuse (End.leg v 1)
          (split v v' (End.leg v 0, u, End.leg v' 0) d))))).mapEnds
            (End.map id (shiftDown [v, v']) id)).setVertices
              ((d.vertices.eraseIdx (max v v')).eraseIdx (min v v')) := fun d u hd => by
      have hD : (doubleEdge v u d).1.strandFrom (End.leg v 0) =
          some (End.leg v 0, (doubleEdge v u d).2.1, End.leg v' 0) := by
        show (d.bindMarks _).strandFrom _ = _
        rw [strandFrom_bindMarks, hd]
        rfl
      unfold unzipWith split
      rw [hD]
      rfl
    set n := a.vertices.length
    have hvs : ((a.vertices.eraseIdx (max v v')).eraseIdx (min v v')).length = n - 2 := by
      have hv : v < n := lt_of_leg_mem_skeletonEnds (ha.1.subset (List.mem_flatMap.2
        ⟨_, hsm, List.mem_cons_self⟩))
      have hv' : v' < n := lt_of_leg_mem_skeletonEnds (ha.1.subset (List.mem_flatMap.2
        ⟨_, hsm, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      have := hu.1
      rw [List.length_eraseIdx, List.length_eraseIdx]
      split_ifs <;> omega
    have hshift : ∀ u, otherVertices v v' a u → shiftDown [v, v'] u < n - 2 := fun u hu' => by
      have hv : v < n := lt_of_leg_mem_skeletonEnds (ha.1.subset (List.mem_flatMap.2
        ⟨_, hsm, List.mem_cons_self⟩))
      have hv' : v' < n := lt_of_leg_mem_skeletonEnds (ha.1.subset (List.mem_flatMap.2
        ⟨_, hsm, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      have := hu.1
      obtain ⟨h1, h2, h3⟩ := hu'
      rw [shiftDown_pair]
      split_ifs <;> omega
    have h5 : Agree (fun u => u < n - 2)
        (unzipWith v v'
          (if a.vertices.getD v true then (doubleEdge v w a).2.2 else (doubleEdge v w a).2.1)
          (if a.vertices.getD v true then (doubleEdge v w a).2.1 else (doubleEdge v w a).2.2)
          (doubleEdge v w a).1)
        (unzipWith v v'
          (if b.vertices.getD v true then (doubleEdge v w' b).2.2 else (doubleEdge v w' b).2.1)
          (if b.vertices.getD v true then (doubleEdge v w' b).2.1 else (doubleEdge v w' b).2.2)
          (doubleEdge v w' b).1) := by
      rw [heq a w hs, heq b w' hs']
      exact (h4.mapEnds _ fun u hu => ⟨_, hshift u hu, fun _ => rfl⟩).setVertices _ _
    have h6 := h5.compact
      (chord_lt_unzipWith ha hs v' (by split_ifs <;> simp) (by split_ifs <;> simp))
      (chord_lt_unzipWith hb hs' v' (by split_ifs <;> simp) (by split_ifs <;> simp))
    have hlen : (compact (unzipWith v v'
        (if a.vertices.getD v true then (doubleEdge v w a).2.2 else (doubleEdge v w a).2.1)
        (if a.vertices.getD v true then (doubleEdge v w a).2.1 else (doubleEdge v w a).2.2)
        (doubleEdge v w a).1)).vertices.length = n - 2 := by
      rw [heq a w hs]
      exact hvs
    have hset : vertexSet (compact (unzipWith v v'
        (if a.vertices.getD v true then (doubleEdge v w a).2.2 else (doubleEdge v w a).2.1)
        (if a.vertices.getD v true then (doubleEdge v w a).2.1 else (doubleEdge v w a).2.2)
        (doubleEdge v w a).1)) = fun u => u < n - 2 := funext fun u => by rw [vertexSet, hlen]
    rw [hset]
    exact h6

/-- The orientation switch and the unzip keep agreement. -/
theorem agree_gaussUnary {a b : Diagram Bool} (h : Agree (vertexSet a) a b) (ha : a.Valid)
    (hb : b.Valid) (hV : b.vertices = a.vertices) (i : Op₁) :
    Agree (vertexSet (gaussUnary i a)) (gaussUnary i a) (gaussUnary i b) := by
  rcases i with (ε | k) | ε
  · exact agree_switch h ha.1 hb.1 ε
  · exact agree_switchLoop h k
  · show Agree (vertexSet (SKTG.unzip ε a)) (SKTG.unzip ε a) (SKTG.unzip ε b)
    rcases ε with i | ⟨v, l⟩ | c
    · exact h
    · simp only [SKTG.unzip]
      by_cases hl : l = 0
      · rw [if_pos hl, if_pos hl]
        have hI : ∀ x, a.strandInto (End.leg v 0) = some x →
            ∃ x', b.strandInto (End.leg v 0) = some x' ∧ x'.1 = x.1 :=
          fun x hx => strandInto_of_pairs_perm h.1 (HasSkeleton.nodup_stops hb.1) hx
        have hFs := isSome_strandFrom_eq h.1 (End.leg v 0)
        rcases hf : a.strandFrom (End.leg v 0) with _ | s
        · rw [hf] at hFs
          rw [Option.not_isSome_iff_eq_none.1 (by rw [hFs]; decide :
            ¬(b.strandFrom (End.leg v 0)).isSome)]
          rcases hi : a.strandInto (End.leg v 0) with _ | ⟨p, w, q⟩
          · have hIs := isOut_eq h.1 (End.leg v 0)
            unfold isOut at hIs
            rw [hi] at hIs
            rw [Option.not_isSome_iff_eq_none.1 (by rw [hIs]; decide :
              ¬(b.strandInto (End.leg v 0)).isSome)]
            exact h
          · obtain ⟨⟨p', w', q'⟩, hi', e⟩ := hI _ hi
            obtain rfl : p' = p := e
            rw [hi']
            rcases p' with i | ⟨v', l'⟩ | c
            · exact h
            · dsimp only
              by_cases hl' : l' = 0
              · rw [if_pos hl', if_pos hl']
                exact agree_unzipFrom h ha hb hV v'
              · rw [if_neg hl', if_neg hl']
                exact h
            · exact h
        · obtain ⟨s', hs', -⟩ :=
            strandFrom_of_pairs_perm h.1 (HasSkeleton.nodup_starts hb.1) hf
          rw [hs']
          exact agree_unzipFrom h ha hb hV v
      · rw [if_neg hl, if_neg hl]
        exact h
    · exact h

end Parity

end SKTG

end WFoamB
