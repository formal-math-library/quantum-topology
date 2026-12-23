/-
The branches of the marks in the node of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.FootDegree
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.PointBranches

/-!
# The branches of the marks in an end node

With the quads at the frontier unglued the vertices of the node are the points of the ball, the
feet of the band and the old vertices inside. At each the marks meet in twos or threes. In a closed
chain they branch nowhere. In an open one they branch at the two points and the two feet of the open
sides, and, when a mark crosses the ball, at its point and once inside.

## Main results

* `IsEndBall.markDegree_mem`: the number of marks at a vertex is `0`, `2` or `3`.
* `IsEndBall.card_exits`: the marks that come to the band are those inside and of the open sides.
* `IsEndBall.ncard_branches`: the branches are those of a plate.
* `IsEndBall.eq_of_mark_exit`: one mark at most comes to the band at a vertex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}
  (h : P.IsEndBall s K b U) (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
  {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)

include hG hs hN

omit hG in
/-- At an inner foot the dart is one of the band exactly when it comes to the band. -/
theorem bandEndTail_foot_iff {d : Fin C.size}
    (hd : cutEquiv P (.seg ⟨d, 0⟩) ∈ P.innerLakeDarts s b K U N) :
    bandEndTail (C := h.opened) (P.capBand s b K U) (cutEquiv P (.seg ⟨d, 0⟩)) ↔
      IsExitFoot K U d := by
  refine ⟨fun ht => by_contra fun hf => ?_, fun hf => by_contra fun ht => ?_⟩
  · exact ((h.mem_innerLakeDarts_foot_iff hs hN d).1
      ⟨(mem_innerLakeDarts.1 hd).1, h.kind_of_mem_innerLakeDarts hd, hf⟩).2 ht
  · exact ((h.mem_innerLakeDarts_foot_iff hs hN d).2 ⟨hd, ht⟩).2.2 hf

/-- **At a vertex of the node no, two or three marks end.** -/
theorem markDegree_mem {w : Fin (C.cut P).size} (hw : w ∈ N) :
    h.opened.markDegree w ∈ ({0, 2, 3} : Finset ℕ) := by
  by_cases hfoot : ∀ d, w ≠ cutEquiv P (.seg ⟨d, 0⟩)
  · exact (h.markDegree_point_mem hN hs hG.steady hw hfoot).1
  simp only [not_forall, not_not] at hfoot
  obtain ⟨d, rfl⟩ := hfoot
  exact h.markDegree_foot_mem hG hs hN hw

/-- The marks that come to the band are the inner marks and those of the open sides. -/
theorem card_exits :
    Nat.card {d // d ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark d = true ∧
      bandEndTail (C := h.opened) (P.capBand s b K U) d} =
      Nat.card {e // P.IsTailEnd K U e} + Nat.card {e // P.IsHeadEnd K U e} +
        P.innerMarks U := by
  classical
  rw [← h.card_innerMark_foot hG hs hN, ← h.card_point_exits hG hs hN, add_comm, ← Nat.card_sum]
  have hfoot : ∀ d : {u // u ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark u = true ∧
      ∃ d, IsExitFoot K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩)},
      bandEndTail (C := h.opened) (P.capBand s b K U) d.1 := by
    rintro ⟨_, hd, -, x, hx, rfl⟩
    exact (h.bandEndTail_foot_iff hs hN hd).2 hx
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
    (fun d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩)
    fun d => ⟨d.1, d.2.1, d.2.2.1, hfoot d⟩) ⟨?_, ?_⟩)).symm
  · rintro (x | x) (y | y) e <;> have e' := congrArg Subtype.val e
    · exact congrArg Sum.inl (Subtype.ext e')
    · obtain ⟨z, -, hz⟩ := y.2.2.2
      exact absurd (e'.trans hz) (x.2.2.2.2 z)
    · obtain ⟨z, -, hz⟩ := x.2.2.2
      exact absurd (e'.symm.trans hz) (y.2.2.2.2 z)
    · exact congrArg Sum.inr (Subtype.ext e')
  · rintro ⟨d, hd, hm, ht⟩
    by_cases hp : ∀ e, d ≠ cutEquiv P (.seg ⟨e, 0⟩)
    · exact ⟨.inl ⟨d, hd, hm, ht, hp⟩, rfl⟩
    · simp only [not_forall, not_not] at hp
      obtain ⟨e, rfl⟩ := hp
      exact ⟨.inr ⟨_, hd, hm, e, (h.bandEndTail_foot_iff hs hN hd).1 ht, rfl⟩, rfl⟩

variable {out : List (Fin (C.cut P).size)} {closed : Bool}
  (hch : h.opened.IsOuterChain out closed)
  (hout : ∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩))
  (hclosed : closed = false ↔ 2 ≤ P.lakeEnds U)

include hch hout hclosed in
/-- **The branches of the node are those of a plate.** -/
theorem ncard_branches :
    {d | d ∈ N ∧ h.opened.kind d = .lake ∧ h.opened.mark d = true ∧
      h.opened.markDegree d = 3}.ncard =
      if closed then 0 else if P.innerMarks U = 0 then 12 else 18 := by
  classical
  set A : Set (Fin (C.cut P).size) := {u | u ∈ N ∧ h.opened.kind u = .lake ∧
    h.opened.mark u = true ∧ h.opened.markDegree u = 3 ∧ ∀ d, u ≠ cutEquiv P (.seg ⟨d, 0⟩)}
  set B : Set (Fin (C.cut P).size) := {u | u ∈ N ∧ h.opened.kind u = .lake ∧
    h.opened.mark u = true ∧ h.opened.markDegree u = 3 ∧
      ∃ d, IsExitFoot K U d ∧ u = cutEquiv P (.seg ⟨d, 0⟩)}
  set D : Set (Fin (C.cut P).size) := {u | (u ∈ P.innerLakeDarts s b K U N ∧
    h.opened.mark u = true ∧ ¬ bandEndTail (C := h.opened) (P.capBand s b K U) u) ∧
      h.opened.markDegree u = 3}
  have hsplit : {d | d ∈ N ∧ h.opened.kind d = .lake ∧ h.opened.mark d = true ∧
      h.opened.markDegree d = 3} = A ∪ B ∪ D := by
    refine Set.ext fun u => ⟨fun ⟨hu, hk, hm, h3⟩ => ?_, ?_⟩
    · by_cases hp : ∀ d, u ≠ cutEquiv P (.seg ⟨d, 0⟩)
      · exact Or.inl (Or.inl ⟨hu, hk, hm, h3, hp⟩)
      simp only [not_forall, not_not] at hp
      obtain ⟨d, rfl⟩ := hp
      by_cases hf : IsExitFoot K U d
      · exact Or.inl (Or.inr ⟨hu, hk, hm, h3, d, hf, rfl⟩)
      · obtain ⟨hd, ht⟩ := (h.mem_innerLakeDarts_foot_iff hs hN d).1 ⟨hu, hk, hf⟩
        exact Or.inr ⟨⟨hd, hm, ht⟩, h3⟩
    · rintro ((⟨a, b, c, d, -⟩ | ⟨a, b, c, d, -⟩) | ⟨⟨a, c, -⟩, d⟩)
      exacts [⟨a, b, c, d⟩, ⟨a, b, c, d⟩,
        ⟨(mem_innerLakeDarts.1 a).1, h.kind_of_mem_innerLakeDarts a, c, d⟩]
  have hAB : Disjoint A B := Set.disjoint_left.2 fun u ⟨_, _, _, _, hp⟩ ⟨_, _, _, _, d, _, e⟩ =>
    hp d e
  have hABD : Disjoint (A ∪ B) D := Set.disjoint_left.2 fun u hu ⟨⟨hd, _, ht⟩, _⟩ => by
    obtain ⟨d, rfl⟩ := h.exists_foot_of_mem_innerLakeDarts hs hN hd ht
    rcases hu with ⟨-, -, -, -, hp⟩ | ⟨-, -, -, -, d', hf, e⟩
    · exact hp d rfl
    · obtain rfl : d = d' := congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective e))
      exact ht ((h.bandEndTail_foot_iff hs hN hd).2 hf)
  rw [hsplit, Set.ncard_union_eq hABD, Set.ncard_union_eq hAB]
  have hA : A.ncard = 3 * Nat.card {q // IsBranchPoint h N q} := h.ncard_point_branches hG hs hN
  have hB : B.ncard = 3 * (Nat.card {e // P.IsTailEnd K U e} +
      Nat.card {e // P.IsHeadEnd K U e}) := h.ncard_foot_branches hG hs hN
  have hD : D.ncard = if Nat.card {e // P.IsTailEnd K U e} + Nat.card {e // P.IsHeadEnd K U e} +
      P.innerMarks U = 3 then 3 else 0 := by
    rw [← h.card_exits hG hs hN, ← Nat.card_coe_set_eq]
    exact (h.innerMarks_branches hG hs hN).2.1
  rw [hA, hB, hD, h.card_branchPoint hG hs hN, h.card_tailEnd hG hch hout,
    h.card_headEnd hG hch hout]
  have hcr := h.crossings_le
  cases closed
  · have h2 := hclosed.1 rfl
    simp only [Bool.false_eq_true, if_false]
    split_ifs <;> omega
  · have h0 : P.innerMarks U = 0 := by
      have hlt : P.lakeEnds U < 2 := by
        by_contra hn
        exact Bool.noConfusion (hclosed.2 (Nat.le_of_not_lt hn))
      have : IsEmpty {p // U p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner U p} :=
        ⟨fun p => kind_ne_lake_of_lakeEnds_lt h.arc h.flip h.connected h.exists_frontier
          h.openEuler_eq h.crossings_le hlt p.2.1 p.2.2.1⟩
      rw [innerMarks, Nat.card_of_isEmpty]
    simp [h0]

/-- **One mark at most comes to the band at a vertex.** -/
theorem eq_of_mark_exit {x : Fin (C.cut P).size} (hx : x ∈ P.innerLakeDarts s b K U N)
    {y : Fin (C.cut P).size} (hy : y ∈ P.innerLakeDarts s b K U N)
    (hxm : h.opened.mark x = true) (hym : h.opened.mark y = true)
    (ht : bandEndTail (C := h.opened) (P.capBand s b K U) x)
    (hxy : h.opened.vertexSetoid x y) : x = y := by
  classical
  have hkx := h.kind_of_mem_innerLakeDarts hx
  have hky := h.kind_of_mem_innerLakeDarts hy
  rcases h.exists_of_bandEndTail hs ht with ⟨p, -, -, rfl⟩ | ⟨v, d, hv, hd, -, rfl⟩
  · have hne : ∀ e, cutEquiv P (.seg (P.flipPoint p).place) ≠ cutEquiv P (.seg ⟨e, 0⟩) :=
      fun e he => by
        have := congrArg (fun z : Place P.count => (z.2 : ℕ))
          (CutDart.seg.inj ((cutEquiv P).injective he))
        simp [Point.place] at this
    obtain ⟨hyN, hyo, hyb⟩ := mem_innerLakeDarts.1 hy
    have hny := h.ne_seg_zero_of_vertexSetoid hN hs (mem_innerLakeDarts.1 hx).1 hne hxy
    obtain ⟨w, rfl⟩ := (cutEquiv P).surjective y
    rcases w with z | q | q
    · have h0 : z.2.1 ≠ 0 := fun e0 => hny z.1 (congrArg (cutEquiv P ∘ CutDart.seg)
        (Place.ext_val rfl e0))
      obtain ⟨q, rfl⟩ : ∃ q : Point P.count, z = q.place :=
        ⟨⟨z.1, ⟨z.2.1 - 1, by have := z.2.2; omega⟩⟩,
          Place.ext_val rfl (by simp [Point.place]; omega)⟩
      rw [h.seg_place_unique hN hs (mem_innerLakeDarts.1 hx).1 hkx hyN hky hxy]
    · exact absurd (show P.capBand s b K U (cutEquiv P (.along q)) from
        (capBand_cutEquiv _).2 ((h.mem_along_iff hN q).1 hyN)) hyb
    · exact absurd rfl (hyo.2 q)
  · obtain ⟨d', rfl, -⟩ := h.isExitFoot_of_vertexSetoid hG.steady hG.separateCaps hs hxy
    exact h.eq_of_innerMark_foot hG hs hN ((h.bandEndTail_foot_iff hs hN hx).1 ht) hx hy hxm hym
      (Setoid.refl' _ _) hxy

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
