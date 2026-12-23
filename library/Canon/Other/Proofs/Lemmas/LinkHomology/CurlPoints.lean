import Canon.Other.Proofs.Lemmas.LinkHomology.Kink.Generators
import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Curl

/-!
# The circles of a curl, by points

Every point of a diagram with a curl lies, in every state, on the circle of a point of the diagram
without it or on that of the loop. Where the loop is cut off, these give the old circles and one
more; otherwise the loop is on one of the old circles. Both curls behave alike.
-/

namespace Canon

open LinkHomology

namespace UnorientedDiagram.IsSplitKink

variable {D D' : UnorientedDiagram} {e : Fin D.numCrossings → Fin D'.numCrossings}
  {a : Fin D'.numCrossings} {s : Fin 4}

theorem point_cases (h : D'.IsSplitKink D e a s) (q : MarkedPoint D') :
    (∃ p, ∀ B', markedCircle q B' = markedCircle (mapPoint e (kinkPoint a s) p) B') ∨
      ∀ B', markedCircle q B' = markedCircle (.inl (a, s)) B' := by
  have hf := h.numFreeCircles_eq
  have strand : ∃ p, ∀ B', markedCircle (.inl (a, s + 2)) B' =
      markedCircle (mapPoint e (kinkPoint a s) p) B' := by
    rcases h.edge_arc with hl | ⟨hP, -⟩
    · rw [if_pos hl] at hf
      refine ⟨.inr ⟨D'.numFreeCircles, by omega⟩, fun B' => ?_⟩
      simp only [mapPoint, kinkPoint, Sum.elim_inr]
      rw [dif_neg (lt_irrefl _)]
      rfl
    · obtain ⟨x, hx⟩ := h.exists_map_eq hP
      exact ⟨.inl x, fun B' => (markedCircle_inl_eq_iff B').2 (.rel _ _ (Or.inl hx.symm))⟩
  rcases q with ⟨c, u⟩ | i
  · by_cases hc : c = a
    · subst hc
      rcases slot_cases s u with rfl | rfl | rfl | rfl
      · exact .inr fun _ => rfl
      · exact .inr fun B' => h.circleThrough_loop'
      · exact .inl strand
      · obtain ⟨p, hp⟩ := strand
        exact .inl ⟨p, fun B' => (h.circleThrough_arc' :
          D'.circleThrough B' (c, s + 3) = _).trans (hp B')⟩
    · obtain ⟨x, hx⟩ := h.exists_map_eq (z := (c, u)) hc
      exact .inl ⟨.inl x, fun B' => congrArg (fun z => markedCircle (.inl z) B') hx.symm⟩
  · have hlt : (i : ℕ) < D.numFreeCircles := by have := i.isLt; split_ifs at hf <;> omega
    refine .inl ⟨.inr ⟨i, hlt⟩, fun B' => ?_⟩
    simp only [mapPoint, kinkPoint, Sum.elim_inr]
    rw [dif_pos i.isLt]

variable {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

theorem markedCircle_mapPoint (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (p : MarkedPoint D) :
    markedCircle (mapPoint e (kinkPoint a s) p) B' = h.mapCircle B B' (markedCircle p B) := by
  rcases p with x | i
  · exact (h.mapCircle_through hB x).symm
  · refine Eq.trans ?_ (h.mapCircle_free (B := B) (B' := B') i).symm
    simp only [mapPoint, kinkPoint, Sum.elim_inr]
    split_ifs <;> rfl

theorem circlesAgree_mapPoint (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B') :
    CirclesAgree (mapPoint e (kinkPoint a s)) B B' := fun p q => by
  rw [h.markedCircle_mapPoint hB, h.markedCircle_mapPoint hB]
  exact (h.mapCircle_injective hB).eq_iff

theorem loop_ne_mapPoint (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B') (ha : a ∉ B')
    (p : MarkedPoint D) :
    markedCircle (mapPoint e (kinkPoint a s) p) B' ≠ markedCircle (.inl (a, s)) B' := by
  rw [h.markedCircle_mapPoint hB]
  exact h.mapCircle_ne_small hB ha _

theorem exists_loop_eq_mapPoint (h : D'.IsSplitKink D e a s) (hB : ∀ c, c ∈ B ↔ e c ∈ B')
    (ha : a ∈ B') :
    ∃ p, markedCircle (mapPoint e (kinkPoint a s) p) B' = markedCircle (.inl (a, s)) B' := by
  rcases h.mapCircle_cases hB (markedCircle (.inl (a, s)) B') with ⟨hn, -⟩ | ⟨C, hC⟩
  · exact absurd ha hn
  · obtain ⟨p, rfl⟩ := markedCircle_surjective B C
    exact ⟨p, (h.markedCircle_mapPoint hB p).trans hC⟩

end UnorientedDiagram.IsSplitKink

namespace LinkHomology.ReidemeisterOneData

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

/-- The point of `D'` at a point of `D`. -/
abbrev curlPoint : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  mapPoint M.old (kinkPoint M.crossing M.s)

/-- The point of the loop of the curl. -/
abbrev loopPoint : MarkedPoint D'.toUnorientedDiagram := .inl (M.crossing, M.s)

/-- The point of the strand across the loop of the curl. -/
abbrev strandPoint : MarkedPoint D'.toUnorientedDiagram := .inl (D'.opposite (M.crossing, M.s))

/-- A crossing of the diagram with the curl is the crossing of the curl or an old one. -/
theorem eq_crossing_or_exists_old (c : Fin D'.numCrossings) :
    c = M.crossing ∨ ∃ c₀, M.old c₀ = c :=
  or_iff_not_imp_left.2 fun hne => (M.isErasure.2.1 c).2 (by simpa [crossing] using hne)

/-- How the circles of a state of `D` lie in a state of `D'` with the same old smoothings, the loop
being cut off where `cut` says. -/
structure CurlCircles (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (cut : Prop) : Prop where
  cases : ∀ q, (∃ p, markedCircle q B' = markedCircle (M.curlPoint p) B') ∨
    markedCircle q B' = markedCircle M.loopPoint B'
  agree : CirclesAgree M.curlPoint B B'
  ne_loop : cut → ∀ p, markedCircle (M.curlPoint p) B' ≠ markedCircle M.loopPoint B'
  eq_loop : ¬cut → ∃ p, markedCircle (M.curlPoint p) B' = markedCircle M.loopPoint B'

theorem curlCircles_of_split {s : Fin 4}
    (h : D'.IsSplitKink D.toUnorientedDiagram M.old M.crossing s) (hs : s = M.s)
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : ∀ c, c ∈ B ↔ M.old c ∈ B') : M.CurlCircles B B' (M.crossing ∉ B') := by
  subst hs
  exact ⟨fun q => (h.point_cases q).imp (Exists.imp fun _ hp => hp B') fun hq => hq B',
    h.circlesAgree_mapPoint hB, h.loop_ne_mapPoint hB,
    fun ha => h.exists_loop_eq_mapPoint hB (not_not.1 ha)⟩

theorem markedCircle_mirrorPoint_iff (E : LinkDiagram) (C : Finset (Fin E.numCrossings))
    (p q : MarkedPoint E.mirror.toUnorientedDiagram) :
    markedCircle (mirrorPoint E p) C = markedCircle (mirrorPoint E q) C ↔
      markedCircle p (Cᶜ : Finset (Fin E.numCrossings)) =
        markedCircle q (Cᶜ : Finset (Fin E.numCrossings)) := by
  obtain ⟨⟨S, l⟩, rfl, -⟩ := exists_generator (D := E.mirror.toUnorientedDiagram)
    (Cᶜ : Finset (Fin E.numCrossings)) (fun _ => KhovanovLabel.one) fun _ _ _ => rfl
  have hC := (mirrorGenerator_state (D := E) ⟨_, l⟩).trans (compl_compl C)
  exact (Iff.of_eq (congrArg (fun S => markedCircle (mirrorPoint E p) S =
    markedCircle (mirrorPoint E q) S) hC)).symm.trans
      ((SlotMatch.ofMirror E).circleOf_point_iff _ p q)

theorem mirrorPoint_loopPoint : mirrorPoint D' M.mirror.loopPoint = M.loopPoint :=
  congrArg Sum.inl (Prod.ext rfl
    ((by decide : ∀ u k : Fin 4, u - k + k = u) M.s (D'.mirrorShift M.crossing)))

/-- A point lies, in all states, with one of the old points or with the loop. -/
theorem point_cases (q : MarkedPoint D'.toUnorientedDiagram) :
    (∃ p, ∀ B', markedCircle q B' = markedCircle (M.curlPoint p) B') ∨
      ∀ B', markedCircle q B' = markedCircle M.loopPoint B' := by
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  · exact (M.isSplitKink hs).point_cases q
  obtain ⟨q, rfl⟩ := mirrorPoint_surjective D' q
  rcases (M.mirror.isSplitKink (M.mirror_s_even hs)).point_cases q with ⟨p, hp⟩ | hq
  · refine .inl ⟨mirrorPoint D p, fun B' => ?_⟩
    rw [curlPoint, ← M.mirrorPoint_mapPoint]
    exact (markedCircle_mirrorPoint_iff D' _ _ _).2 (hp _)
  · exact .inr fun B' => M.mirrorPoint_loopPoint ▸
      (markedCircle_mirrorPoint_iff D' _ _ _).2 (hq _)

/-- The strand of the curl goes, in every state, along one old circle. -/
theorem exists_strand (hs : (M.s : ℕ) % 2 = 0) : ∃ p, ∀ B'' : Finset (Fin D'.numCrossings),
    markedCircle (.inl (D'.opposite (M.crossing, M.s))) B'' = markedCircle (M.curlPoint p) B'' := by
  classical
  set h := M.isSplitKink hs
  refine (h.point_cases (.inl (D'.opposite (M.crossing, M.s)))).resolve_right fun hq => ?_
  have hB : ∀ c, c ∈ (∅ : Finset (Fin D.numCrossings)) ↔
      M.old c ∈ (∅ : Finset (Fin D'.numCrossings)) := fun c => by simp
  exact h.small_ne_arc hB (Finset.notMem_empty _) (hq ∅).symm

/-- Both curls: the loop is cut off by the `0`-smoothing when `s` is even and by the
`1`-smoothing otherwise. -/
theorem curlCircles {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : ∀ c, c ∈ B ↔ M.old c ∈ B') :
    M.CurlCircles B B' (M.crossing ∈ B' ↔ (M.s : ℕ) % 2 = 1) := by
  classical
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  · rw [show (M.crossing ∈ B' ↔ (M.s : ℕ) % 2 = 1) = (M.crossing ∉ B') from
      propext (by simp [hs])]
    exact M.curlCircles_of_split (M.isSplitKink hs) rfl hB
  · rw [show (M.crossing ∈ B' ↔ (M.s : ℕ) % 2 = 1) = (M.crossing ∈ B') from propext (by simp [hs])]
    have H := M.mirror.curlCircles_of_split (M.mirror.isSplitKink (M.mirror_s_even hs)) rfl
      (B := (Bᶜ : Finset (Fin D.numCrossings))) (B' := (B'ᶜ : Finset (Fin D'.numCrossings)))
      fun c => (Finset.mem_compl.trans (not_congr (hB c))).trans Finset.mem_compl.symm
    refine ⟨fun q => (M.point_cases q).imp (Exists.imp fun _ hp => hp B') fun hq => hq B',
      fun p q => ?_, fun ha p => ?_, fun ha => ?_⟩
    · obtain ⟨p, rfl⟩ := mirrorPoint_surjective D p
      obtain ⟨q, rfl⟩ := mirrorPoint_surjective D q
      rw [curlPoint, ← M.mirrorPoint_mapPoint, ← M.mirrorPoint_mapPoint,
        markedCircle_mirrorPoint_iff, markedCircle_mirrorPoint_iff]
      exact H.agree p q
    · obtain ⟨p, rfl⟩ := mirrorPoint_surjective D p
      rw [curlPoint, ← M.mirrorPoint_mapPoint, ← M.mirrorPoint_loopPoint, Ne,
        markedCircle_mirrorPoint_iff]
      exact H.ne_loop (Finset.mem_compl.not.2 (not_not.2 ha)) p
    · obtain ⟨p, hp⟩ := H.eq_loop fun h => h (Finset.mem_compl.2 ha)
      refine ⟨mirrorPoint D p, ?_⟩
      rw [curlPoint, ← M.mirrorPoint_mapPoint, ← M.mirrorPoint_loopPoint]
      exact (markedCircle_mirrorPoint_iff D' _ _ _).2 hp

end LinkHomology.ReidemeisterOneData

end Canon
