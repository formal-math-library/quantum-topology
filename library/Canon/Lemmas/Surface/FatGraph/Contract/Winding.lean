/-
The winding of runs over a collapsed edge round the puncture at its head.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpComp
import Canon.Lemmas.Surface.FatGraph.Contract.Turns

/-!
# Winding of runs over a collapsed edge

In the blown up image of a fat map a run over the edge `e`, its junctions included, is a path
between the two ends which makes some number of turns round the head.  With a marked strand `m`
at the head as a cut, twice the number is the pairing of the pieces of the run with `m`.

## Main definitions

* `Surface.FatGraph.FatMap.prefixWord`: the image of a dart up to one of its strands.
* `Surface.FatGraph.FatMap.IsTurnLinked`: a path makes the turns of a sum of pieces.

## Main results

* `Surface.FatGraph.FatMap.exists_isTurnLinked_run`: runs over the edge.
* `Surface.FatGraph.FatMap.orderPairing_point_eq`: the turns of kept strands are those of their
  pieces.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

namespace FatMap

variable (g : FatMap K G)

/-- The image of a dart up to the strand at a place, with the junction before it. -/
def prefixWord (d : K.Dart) (i : ℕ) : List G.blowUp.Dart :=
  g.innerWord d i ++ g.junctionAt d i

@[simp] theorem prefixWord_zero (d : K.Dart) : g.prefixWord d 0 = [] := by
  simp [prefixWord, innerWord]

theorem prefixWord_succ {d : K.Dart} {i : ℕ} (hi : i < (g.word d).length) :
    g.prefixWord d (i + 1) = g.prefixWord d i ++
      ([Sum.inl ((g.word d)[i])] : List G.blowUp.Dart) ++ g.junctionAt d (i + 1) := by
  simp only [prefixWord, g.innerWord_succ hi, List.append_assoc]

theorem isWalk_prefixWord (d : K.Dart) : ∀ i, (hi : i < (g.word d).length) →
    G.blowUp.IsWalk (.inl (g.base d)) (g.prefixWord d i) (.inl (g.strandAt d i hi).over) := by
  intro i hi
  rw [← g.over_first]
  cases i with
  | zero =>
    rw [prefixWord_zero]
    exact isWalk_refl _
  | succ i =>
    have hv := g.sameVertex_over (g.sameVertex_strandCross (s := g.strandAt d (i + 1) hi)
      (by simp [strandAt]))
    have e₁ : (g.strandCross (g.strandAt d (i + 1) hi) (by simp [strandAt])).over =
        G.τ ((g.word d)[i]) := by
      show Strand.over (g.strandCross ⟨d, ⟨i + 1, hi⟩⟩ _) = _
      rw [g.strandCross_eq_strandRev hi, g.over_strandRev]
      rfl
    refine (g.isWalk_innerWord i (by omega)).append ?_
    rw [g.junctionAt_of_pos i.succ_pos hi, ← e₁]
    exact g.isWalk_junction hv

/-- The image of a dart is the part up to the strand after a place and the reversed part of the
reversed dart. -/
theorem innerWord_length_eq {d : K.Dart} {i : ℕ} (hi : i < (g.word d).length) :
    g.innerWord d (g.word d).length = g.innerWord d (i + 1) ++
      G.blowUp.revWalk (g.prefixWord (K.τ d) ((g.word d).length - (i + 1))) := by
  have h := g.revWalk_innerWord (d := d) (i + 1) (Nat.succ_pos i) hi
  have h' := congrArg G.blowUp.revWalk (g.revWalk_innerWord_length d)
  rw [revWalk_revWalk] at h'
  rw [h', g.length_word_reverse, h, revWalk_append, revWalk_revWalk, prefixWord]

variable (e)

/-- The path makes the turns of pieces whose sum with chords over the edge leads from the first
strand to the second, counted with the cut at `m`. -/
def IsTurnLinked (m x y : g.Strands) (l : List G.blowUp.Dart) : Prop :=
  ∃ U ∈ AddSubgroup.closure (g.innerPieces e), ∃ V ∈ AddSubgroup.closure (g.edgeChords e),
    ∃ k : ℤ, U + V = chord x y ∧
      (G.τ e ∈ G.marked → 2 * k = orderPairing (g.endPos e) U (point m)) ∧
      G.blowUp.PathEquiv l (G.headLink e x.over y.over k)

variable {e} {g}

theorem IsTurnLinked.refl (m x : g.Strands) : g.IsTurnLinked e m x x [] :=
  ⟨0, zero_mem _, 0, zero_mem _, 0, by rw [chord_self, add_zero], fun _ => by simp,
    (pathEquiv_headLink_self _).symm⟩

theorem IsTurnLinked.trans {m x y z : g.Strands} {l l' : List G.blowUp.Dart}
    (hx : G.AtEnds e x.over) (hy : G.AtEnds e y.over)
    (h : g.IsTurnLinked e m x y l) (h' : g.IsTurnLinked e m y z l') :
    g.IsTurnLinked e m x z (l ++ l') := by
  obtain ⟨U, hU, V, hV, k, hUV, hk, hl⟩ := h
  obtain ⟨U', hU', V', hV', k', hUV', hk', hl'⟩ := h'
  refine ⟨U + U', add_mem hU hU', V + V', add_mem hV hV', k + k', ?_, fun hm => ?_,
    (hl.append hl').trans (pathEquiv_headLink_trans hx hy _ k k')⟩
  · rw [← chord_add_chord x y z, ← hUV, ← hUV']
    abel
  · rw [map_add, LinearMap.add_apply, ← hk hm, ← hk' hm, mul_add]

theorem IsTurnLinked.of_letter (he : G.IsCollapsibleEdge e) (m : g.Strands) {x y : g.Strands}
    (h : x.IsRev y) (hx : G.OnEdge e x.over) :
    g.IsTurnLinked e m x y ([Sum.inl x.over] : List G.blowUp.Dart) := by
  have hy : y.over = G.τ x.over := g.toWalkMap.over_of_isRev h
  rcases hx with hx | hx
  · refine ⟨0, zero_mem _, _, AddSubgroup.subset_closure ⟨x, y, hx, h, rfl⟩, 0, zero_add _,
      fun _ => by simp, PathEquiv.of_eq ?_⟩
    rw [hy, hx, headLink_edge he]
  · have hye : y.over = e := by rw [hy, hx, G.τ_τ]
    refine ⟨0, zero_mem _, _, neg_mem (AddSubgroup.subset_closure
      ⟨y, x, hye, g.toWalkMap.isRev_symm h, rfl⟩), 0, by rw [zero_add, neg_chord],
      fun _ => by simp, PathEquiv.of_eq ?_⟩
    rw [hye, hx, headLink_edge_τ he]

variable (g)

/-- The arc between two strands over a marked head. -/
theorem forwardArc_eq_headLink (he : G.IsCollapsibleEdge e) {x y : g.Strands}
    (hx : G.SameVertex (G.τ e) x.over) (hy : G.SameVertex (G.τ e) y.over) :
    g.forwardArc x y = G.headLink e x.over y.over
      (if g.endPos e x < g.endPos e y then 0 else 1) := by
  have key : (G.headPos e x.over < G.headPos e y.over ∨ (x.over = y.over ∧ g.lt x y)) ↔
      g.endPos e x < g.endPos e y := by
    have hk : ∀ {d : G.Dart}, G.SameVertex (G.τ e) d →
        G.endKey e d = G.steps e e + 1 + G.headPos e d := fun h => by
      rw [he.endKey_of_right h, headPos, insertBase_of_right he h]
    constructor
    · rintro (h | ⟨ho, hl⟩)
      · exact g.endPos_lt_of_endKey_lt _ _ (by rw [hk hx, hk hy]; omega)
      · exact (g.lt_iff_endPos _ _ ho).1 hl
    · intro h
      by_cases ho : x.over = y.over
      · exact Or.inr ⟨ho, (g.lt_iff_endPos _ _ ho).2 h⟩
      · refine Or.inl (lt_of_not_ge fun hle => ?_)
        rcases hle.lt_or_eq with k | k
        · exact (g.endPos_lt_of_endKey_lt (e := e) y x (by rw [hk hx, hk hy]; omega)).not_gt h
        · exact ho (he.endKey_injOn (Or.inr hx) (Or.inr hy) (by rw [hk hx, hk hy, k]))
  rw [g.forwardArc_eq, ← signedArc_natCast, g.arcLen_eq_headPos he hx hy, if_congr key rfl rfl,
    headLink, toHead_of_right he hx, toHead_of_right he hy, insertBase_of_right he hx,
    revWalk_nil, List.nil_append, List.append_nil]

theorem orderSign_eq_indicator {x m : g.Strands} (he : G.IsCollapsibleEdge e)
    (hx : G.AtEnds e x.over) (hm : G.AtEnds e m.over) (hne : x ≠ m) :
    orderSign (g.endPos e) x m = 2 * (if g.endPos e m < g.endPos e x then 0 else 1 : ℤ) - 1 := by
  rcases lt_or_gt_of_ne fun h => hne (g.endPos_injOn he hx hm h) with h | h
  · rw [orderSign_of_lt _ h, if_neg h.not_gt]
    rfl
  · rw [orderSign_of_gt _ h, if_pos h]
    rfl

/-- A junction at the ends of the edge makes the turns of its piece. -/
theorem exists_headLink_junction (he : G.IsCollapsibleEdge e) {m x y : g.Strands}
    (hm : G.τ e ∈ G.marked → m.IsMarked ∧ G.SameVertex (G.τ e) m.over)
    (hxy : x.SameVertex y) (hxu : ¬ x.IsMarked) (hx : G.AtEnds e x.over) :
    ∃ k : ℤ, (G.τ e ∈ G.marked → 2 * k = orderPairing (g.endPos e) (chord x y) (point m)) ∧
      G.blowUp.PathEquiv (g.junction x y) (G.headLink e x.over y.over k) := by
  have hv := g.sameVertex_over hxy
  have hy := (atEnds_congr hv).1 hx
  have hpair : orderPairing (g.endPos e) (chord x y) (point m) =
      orderSign (g.endPos e) y m - orderSign (g.endPos e) x m := by
    simp only [chord, map_sub, LinearMap.sub_apply, orderPairing_single]
  rcases hx with hu | hv'
  · -- at the tail
    refine ⟨0, fun hmk => ?_, ?_⟩
    · obtain ⟨hmm, hmv⟩ := hm hmk
      have hlt : ∀ {z : g.Strands}, G.SameVertex e z.over →
          g.endPos e z < g.endPos e m := fun {z} hz => g.endPos_lt_of_endKey_lt _ _ (by
        rw [he.endKey_of_left hz, he.endKey_of_right hmv]
        have := steps_le_self hz
        omega)
      rw [hpair, orderSign_of_lt _ (hlt hu), orderSign_of_lt _ (hlt (hu.trans hv))]
      rfl
    · rw [g.junction_of_notMem hxy fun h => he.notMem (hu.mem_marked.2 h)]
      have h0 : ∀ {z}, G.SameVertex e z → G.headPos e z = 0 := fun h => headPos_of_left h
      rw [headLink, h0 hu, h0 (hu.trans hv), toHead, if_pos hu, toHead, if_pos (hu.trans hv)]
      simpa using (pathEquiv_self_revWalk
        ([Sum.inl e] : List G.blowUp.Dart)).symm
  · have hvy := hv'.trans hv
    by_cases hmk : G.τ e ∈ G.marked
    swap
    · refine ⟨0, fun h => absurd h hmk, PathEquiv.of_eq ?_⟩
      rw [g.junction_of_notMem hxy fun h => hmk (hv'.mem_marked.2 h),
        headLink_of_notMem hmk (Or.inr hv'), toHead_of_right he hv', toHead_of_right he hvy]
      rfl
    obtain ⟨hmm, hmv⟩ := hm hmk
    have hxm : x ≠ m := fun h => hxu (h ▸ hmm)
    have hym : y ≠ m := fun h => hxu ((g.isMarked_iff_of_sameVertex hxy).2 (h ▸ hmm))
    refine ⟨(if g.endPos e m < g.endPos e y then 0 else 1) -
      (if g.endPos e m < g.endPos e x then 0 else 1), fun _ => ?_, ?_⟩
    · rw [hpair, g.orderSign_eq_indicator he (Or.inr hvy) (Or.inr hmv) hym,
        g.orderSign_eq_indicator he (Or.inr hv') (Or.inr hmv) hxm]
      omega
    · refine (g.pathEquiv_junction hxy hxu hmm (hmv.symm.trans hv')).trans ?_
      rw [g.forwardArc_eq_headLink he hmv hv', g.forwardArc_eq_headLink he hmv hvy]
      refine ((pathEquiv_revWalk_headLink (Or.inr hmv) (Or.inr hv') _).append
        (PathEquiv.refl _)).trans ?_
      refine (pathEquiv_headLink_trans (Or.inr hv') (Or.inr hmv) _ _ _).trans ?_
      exact PathEquiv.of_eq (congrArg (G.headLink e x.over y.over) (by omega))

theorem IsTurnLinked.of_piece (he : G.IsCollapsibleEdge e) {m x y : g.Strands}
    (hm : G.τ e ∈ G.marked → m.IsMarked ∧ G.SameVertex (G.τ e) m.over)
    (hxy : x.SameVertex y) (h0 : (x.2 : ℕ) ≠ 0) (hx : G.AtEnds e x.over) :
    g.IsTurnLinked e m x y (g.junction x y) := by
  obtain ⟨k, hk, hp⟩ := g.exists_headLink_junction he hm hxy (g.not_isMarked_of_ne_zero h0) hx
  exact ⟨_, AddSubgroup.subset_closure ⟨x, y, hxy, h0, hx, rfl⟩, 0, zero_mem _, k, add_zero _,
    hk, hp⟩

/-- A run over the edge makes the turns of its pieces. -/
theorem exists_isTurnLinked_run (he : G.IsCollapsibleEdge e) {m : g.Strands}
    (hm : G.τ e ∈ G.marked → m.IsMarked ∧ G.SameVertex (G.τ e) m.over)
    {d : K.Dart} {i j : ℕ} (hij : i ≤ j) (hj : j < (g.word d).length)
    (hi : G.AtEnds e (g.strandAt d i (by omega)).over)
    (h : ∀ k (hk : k < j), i ≤ k → G.OnEdge e ((g.word d)[k]'(by omega))) :
    G.AtEnds e (g.strandAt d j hj).over ∧ ∃ l, g.prefixWord d j = g.prefixWord d i ++ l ∧
      g.IsTurnLinked e m (g.strandAt d i (by omega)) (g.strandAt d j hj) l := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨hi, [], by simp, IsTurnLinked.refl m _⟩
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨hi, [], by simp, IsTurnLinked.refl m _⟩
    · obtain ⟨hjE, l, hl, hlk⟩ := ih (by omega) (by omega) hi fun k hk hik => h k (by omega) hik
      have hon : G.OnEdge e (g.strandAt d j (by omega)).over := h j (Nat.lt_succ_self j) (by omega)
      obtain ⟨r, hr⟩ := g.toWalkMap.exists_isRev (g.strandAt d j (by omega))
      have hcross : r = g.strandCross (g.strandAt d (j + 1) hj) (by simp [strandAt]) := by
        refine strand_ext hr.1 ?_
        have h2 := hr.2
        simp only [strandAt, strandCross] at h2 ⊢
        omega
      have hsv : r.SameVertex (g.strandAt d (j + 1) hj) := hcross ▸ g.sameVertex_strandCross _
      have hr0 : (r.2 : ℕ) ≠ 0 := by
        rw [hcross]
        simp only [strandCross, strandAt]
        omega
      have hrE : G.AtEnds e r.over := atEnds_of_onEdge (by
        rw [g.toWalkMap.over_of_isRev hr]
        exact hon.τ)
      refine ⟨(atEnds_congr (g.sameVertex_over hsv)).1 hrE,
        l ++ (([Sum.inl ((g.word d)[j]'(by omega))] : List G.blowUp.Dart) ++
            g.junctionAt d (j + 1)),
        ?_, ?_⟩
      · rw [g.prefixWord_succ (by omega), hl]
        simp only [List.append_assoc]
      · refine hlk.trans hi hjE ((IsTurnLinked.of_letter he m hr hon).trans hjE hrE ?_)
        rw [g.junctionAt_of_pos j.succ_pos hj]
        have := IsTurnLinked.of_piece g he hm hsv hr0 hrE
        rw [hcross] at this ⊢
        exact this

theorem orderPairing_edgeChords_point (he : G.IsCollapsibleEdge e) {V : g.Strands → ℤ}
    (hV : V ∈ AddSubgroup.closure (g.edgeChords e)) {a : g.Strands} (ha : G.AtEnds e a.over)
    (ha₀ : ¬ G.OnEdge e a.over) : orderPairing (g.endPos e) V (point a) = 0 :=
  orderPairing_eq_zero_of_mem _ (A := g.edgeChords e) (B := {point a})
    (fun _ ⟨s, t, hs, hst, hc⟩ _ hd => by
      obtain rfl : _ = point a := hd
      subst hc
      exact g.orderPairing_chord_single he hs hst ha ha₀) hV (AddSubgroup.subset_closure rfl)

/-- The turns between kept strands are those of the pieces between them. -/
theorem orderPairing_point_eq (he : G.IsCollapsibleEdge e) {x y a b m m' : g.Strands}
    (hxy : x.SameVertex y) (hx : G.AtEnds e x.over)
    (ha : G.AtEnds e a.over) (ha₀ : ¬ G.OnEdge e a.over)
    (hb : G.AtEnds e b.over) (hb₀ : ¬ G.OnEdge e b.over)
    (hm' : G.AtEnds e m'.over) (hm₀' : ¬ G.OnEdge e m'.over) (hmm' : g.IsJoined e m m')
    {U V : g.Strands → ℤ} (hU : U ∈ AddSubgroup.closure (g.innerPieces e))
    (hV : V ∈ AddSubgroup.closure (g.edgeChords e)) (h : chord x y + U + V = chord a b) :
    orderPairing (g.endPos e) (chord a b) (point m') =
      orderPairing (g.endPos e) (chord x y + U) (point m) := by
  obtain ⟨U', hU', V', hV', h'⟩ := hmm'
  have hpt : point m' = point m + U' + V' := by
    rw [add_assoc, h']
    unfold chord
    abel
  have h₁ : orderPairing (g.endPos e) (chord a b) V' = 0 := by
    rw [orderPairing_swap, g.orderPairing_edgeChords_chord he hV' ha ha₀ hb hb₀, neg_zero]
  have h₂ : orderPairing (g.endPos e) (chord x y + U) U' = 0 := by
    rw [map_add, LinearMap.add_apply, g.orderPairing_innerPieces he hU hU', add_zero,
      orderPairing_swap, g.orderPairing_innerPieces_chord he hU' hxy hx, neg_zero]
  have h₃ := g.orderPairing_edgeChords hV hV'
  have h₄ : orderPairing (g.endPos e) V (point m') = 0 :=
    g.orderPairing_edgeChords_point he hV hm' hm₀'
  rw [hpt, map_add, map_add, h₃] at h₄
  rw [← h] at h₁ ⊢
  rw [hpt]
  simp only [map_add, LinearMap.add_apply] at h₁ h₂ h₄ ⊢
  omega

end FatMap

end FatGraph

end Surface

end
