/-
The node of an end ball is a cap over its chain.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Branches
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.EndFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.LakeArcs
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.SideFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PartCap

/-!
# The node of an end ball is a cap

With the quads unglued the lakes of the node have the faces of a plate: the chain, the lakes under
the ball, the lower copy, and the old lakes at the open sides. Each face of an old lake comes to the
band, and below a lake side of the ball it is led to an open side. So the node is a cap with no
side in lakes when the chain is closed, and otherwise with one more than the marks crossed inside.

## Main results

* `IsEndBall.faceSetoid_side`: each lake side of the ball is at an open side.
* `IsEndBall.exists_isCap`: **the node is a cap over the chain.**
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} (h : P.IsEndBall s K b U)
include h

omit h in
/-- A frontier side makes its point of the surface one of the rim. -/
theorem isRim_of_circle_frontier {p q : Point P.count} (hq : P.IsFrontier U q)
    (hpq : circleSetoid P.flipPoint P.gluePoint p q) : P.IsRim U p :=
  ⟨⟨q, hpq, hq.1⟩, _, Setoid.trans' _ hpq (circleSetoid_right _ _ q), hq.2⟩

/-- The far side of a quad is the new lake below the ball. -/
theorem boundaryMate_next_next {e : Fin C.size} (he : P.IsExit K U e)
    (a : 0 < P.count (C.rot e)) :
    h.opened.boundaryMate (h.opened.next (h.opened.next (cutEquiv P (.seg ⟨C.flip e, 0⟩)))) =
      cutEquiv P (.beside ⟨C.rot e, ⟨0, a⟩⟩) := by
  obtain ⟨q₁, q₂, -, -⟩ := h.cutNext_quad he.1 a
  rw [h.unglue_next, q₁, h.unglue_next, q₂]
  have hW : cutEquiv P (.along ⟨C.rot e, ⟨0, a⟩⟩) ∈ P.frontierRegions K U :=
    mem_frontierRegions.2 (Or.inl ⟨e, he, a, Or.inr (Or.inr (Or.inl rfl))⟩)
  have hf : h.opened.flip (cutEquiv P (.along ⟨C.rot e, ⟨0, a⟩⟩)) =
      cutEquiv P (.beside ⟨C.rot e, ⟨0, a⟩⟩) := cut_flip P _
  rw [← hf]
  refine boundaryMate_eq_flip (by rw [kind_unglue_of_mem _ hW]; decide) ?_
  rw [hf, h.kind_opened_beside]
  decide

variable (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
  {out : List (Fin (C.cut P).size)} {closed : Bool}
  (hch : h.opened.IsOuterChain out closed)
  (hout : ∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩))
include hG hs hch hout

/-- **The lake point at the open side of the first quad**, seen from the lakes below it. -/
theorem exists_tail_rim {a : Fin (C.cut P).size} (ha : a ∈ out.head?) (hcl : closed = false) :
    ∃ q, U q ∧ C.kind q.1 = .lake ∧ P.IsRim U q ∧ ¬ s q = b ∧
      h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next a))
        (cutEquiv P (.along (P.arc q))) := by
  obtain ⟨e, he, rfl⟩ := (hout a).1 (List.mem_of_mem_head? ha)
  have ht : P.IsTailEnd K U e := (h.isTailEnd_iff hG hch hout e).2 ⟨hcl, ha⟩
  obtain ⟨-, -, a', hp⟩ := id he
  set p : Point P.count := ⟨C.rot e, ⟨0, a'⟩⟩ with hpdef
  have hk : C.kind (P.flipPoint p).1 = .lake := by rw [fst_flipPoint]; exact ht.2
  refine ⟨P.flipPoint p, (h.flip p).2 hp.1, hk,
    isRim_of_circle_frontier hp (Setoid.symm' _ (circleSetoid_left _ _ p)), ?_, ?_⟩
  · rw [hs.flip, (h.isLowerPoint_endPoint he.1 a').2]
    cases b <;> simp
  · rw [h.unglue_next, (h.cutNext_quad he.1 a').1, h.boundaryMate_tailEnd ht a', ← hpdef]
    have hnx : h.opened.next (cutEquiv P (.along (P.arc (P.flipPoint p)))) =
        cutEquiv P (.seg (P.flipPoint p).place) :=
      (h.unglue_next _).trans (congrArg (fun z => cutEquiv P (CutDart.seg (Point.place z)))
        (P.arc_arc _))
    have hk₁ : h.opened.kind (cutEquiv P (.seg (P.flipPoint p).place)) = .lake := by
      have hk' : (C.cut P).kind (cutEquiv P (.seg (P.flipPoint p).place)) = .lake :=
        (cut_kind P _).trans hk
      rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem (by rw [hk']; decide))]
      exact hk'
    refine Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨?_, hk₁, Or.inl hnx.symm⟩)
    exact (h.opened.kind_next _).symm.trans ((congrArg h.opened.kind hnx).trans hk₁)

omit hs in
/-- **The lake point at the open side of the last quad**, below the ball. -/
theorem exists_head_rim {z : Fin (C.cut P).size} (hz : z ∈ out.getLast?) (hcl : closed = false) :
    ∃ p, P.IsLowerPoint s b U p ∧ C.kind p.1 = .lake ∧ P.IsRim U p ∧
      h.opened.faceSetoid
        (h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z))))
        (cutEquiv P (.along p)) := by
  obtain ⟨e, he, rfl⟩ := (hout z).1 (List.mem_of_mem_getLast? hz)
  have ht : P.IsHeadEnd K U e := (h.isHeadEnd_iff hG hch hout e).2 ⟨hcl, hz⟩
  obtain ⟨a', hp⟩ := (h.isLowerPoint_of_exit he).2
  obtain ⟨q, hq, hpq⟩ := h.exists_frontier_rot_next he a'
  refine ⟨_, hp, ht.2, isRim_of_circle_frontier hq hpq, ?_⟩
  have a₀ := h.count_rot_pos he.1
  obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a₀
  rw [h.unglue_next, q₁, h.unglue_next, q₂, h.unglue_next, q₃, h.boundaryMate_headEnd ht a₀]
  have hnx : h.opened.next (cutEquiv P (.seg ⟨C.rot (C.next e), 0⟩)) =
      cutEquiv P (.along ⟨C.rot (C.next e), ⟨0, a'⟩⟩) :=
    (h.unglue_next _).trans (congrArg _ (P.cutNext_seg_eq_along rfl rfl))
  have hk₁ : h.opened.kind (cutEquiv P (.seg ⟨C.rot (C.next e), 0⟩)) = .lake := by
    have hk' : (C.cut P).kind (cutEquiv P (.seg ⟨C.rot (C.next e), 0⟩)) = .lake :=
      (cut_kind P _).trans ht.2
    rw [kind_unglue_of_not_mem _ (h.isUngluable_frontierRegions.not_mem (by rw [hk']; decide))]
    exact hk'
  exact Relation.EqvGen.rel _ _ ⟨hk₁, (congrArg h.opened.kind hnx).symm.trans
    ((h.opened.kind_next _).trans hk₁), Or.inl hnx.symm⟩

variable (hclosed : closed = false ↔ 2 ≤ P.lakeEnds U)
include hclosed

/-- **Each lake side of the ball is at an open side.** -/
theorem faceSetoid_side {p : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hk : C.kind p.1 = .lake) {a z : Fin (C.cut P).size} (ha : a ∈ out.head?)
    (hz : z ∈ out.getLast?) :
    closed = false ∧
      (h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next a)) (cutEquiv P (.along p)) ∨
        h.opened.faceSetoid
          (h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z))))
          (cutEquiv P (.along p))) := by
  have hcl : closed = false := hclosed.2 (not_lt.1 fun hlt =>
    kind_ne_lake_of_lakeEnds_lt h.arc h.flip h.connected h.exists_frontier h.openEuler_eq
      h.crossings_le hlt hp.1 hk)
  refine ⟨hcl, ?_⟩
  obtain ⟨r, hr, hkr, hrim, hsteps⟩ := exists_rim_of_lake h.arc h.flip h.connected
    h.exists_frontier h.openEuler_eq h.crossings_le hp.1 hk
  have hface := h.faceSetoid_along_of_lakeSteps hG.steady hG.separateCaps hs hsteps
  rw [lowerRep, lowerRep, if_pos hp.2] at hface
  obtain ⟨q, hq, hkq, hqrim, hqs, hqf⟩ := h.exists_tail_rim hG hs hch hout ha hcl
  obtain ⟨p', hp', hkp', hprim', hpf⟩ := h.exists_head_rim hG hch hout hz hcl
  have htwo : Nat.card {x // U x ∧ C.kind x.1 = .lake ∧ P.IsRim U x} = 2 :=
    (lakeEnds_eq_zero_or_two h.arc h.crossings_le).resolve_left
      fun e => by have := hclosed.1 hcl; omega
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' ⟨q, hq, hkq, hqrim⟩).1 htwo
  by_cases hrq : r = q
  · subst hrq
    rw [if_neg hqs] at hface
    exact Or.inl (Setoid.trans' _ hqf (Setoid.symm' _ hface))
  · have hne : p' ≠ q := by
      rintro rfl
      exact hqs hp'.2
    obtain rfl : r = p' := congrArg Subtype.val
      ((huniq ⟨r, hr, hkr, hrim⟩ fun e => hrq (congrArg Subtype.val e)).trans
        (huniq ⟨p', hp'.1, hkp', hprim'⟩ fun e => hne (congrArg Subtype.val e)).symm)
    rw [if_pos hp'.2] at hface
    exact Or.inr (Setoid.trans' _ hpf (Setoid.symm' _ hface))

omit hclosed in
/-- Without marks crossed inside the two open sides are one face. -/
theorem faceSetoid_open_sides (hcl : closed = false) (hzero : P.innerMarks U = 0)
    {a z : Fin (C.cut P).size} (ha : a ∈ out.head?) (hz : z ∈ out.getLast?) :
    h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next a))
      (h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z)))) := by
  obtain ⟨q, hq, hkq, hqrim, hqs, hqf⟩ := h.exists_tail_rim hG hs hch hout ha hcl
  obtain ⟨p, hp, hkp, hprim, hpf⟩ := h.exists_head_rim hG hch hout hz hcl
  have hface := h.faceSetoid_along_of_lakeSteps hG.steady hG.separateCaps hs
    (eqvGen_lakeStep_of_innerMarks_eq_zero h.arc h.crossings_le hzero hq hkq hqrim hp.1 hkp hprim)
  rw [lowerRep, lowerRep, if_neg hqs, if_pos hp.2] at hface
  exact Setoid.trans' _ hqf (Setoid.trans' _ hface (Setoid.symm' _ hpf))

omit hclosed in
/-- What is joined to an open side is joined to a face of the cap. -/
private theorem exists_capFaces_of_open_side (hcl : closed = false) {lakes : Fin 3}
    (hlakes : lakes = if P.innerMarks U = 0 then 1 else 2) {a z x : Fin (C.cut P).size}
    (ha : a ∈ out.head?) (hz : z ∈ out.getLast?)
    (hx : h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next a)) x ∨
      h.opened.faceSetoid
        (h.opened.boundaryMate (h.opened.next (h.opened.next (h.opened.next z)))) x) :
    ∃ w ∈ h.opened.capFaces a z lakes, h.opened.faceSetoid w x := by
  subst hlakes
  by_cases hzero : P.innerMarks U = 0
  · refine ⟨h.opened.boundaryMate (h.opened.next a), by simp [hzero, capFaces],
      hx.elim id fun e => ?_⟩
    exact Setoid.trans' _ (h.faceSetoid_open_sides hG hs hch hout hcl hzero ha hz) e
  · rcases hx with hx | hx <;> refine ⟨_, ?_, hx⟩ <;> simp [hzero, capFaces]

omit hch hclosed in
/-- The lakes below the ball are joined to the far side of each quad. -/
private theorem faceSetoid_next_next_out {o : Fin (C.cut P).size} {p : Point P.count}
    (ho : o ∈ out) (hp : P.IsLowerPoint s b U p) :
    h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next (h.opened.next o)))
      (cutEquiv P (.beside p)) := by
  obtain ⟨e, he, rfl⟩ := (hout o).1 ho
  rw [h.boundaryMate_next_next he (h.count_rot_pos he.1)]
  exact h.faceSetoid_beside hG.steady hs (h.isLowerPoint_endPoint he.1 _) hp

/-- **The node of an end ball is a cap over its chain.** -/
theorem exists_isCap {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N) :
    ∃ lakes : Fin 3, ∀ (X : PatternedComplex) (f : Fin X.size → Fin h.opened.size),
      IsPartMap f → (∀ d, d ∈ N ↔ ∃ x, f x = d) → ∀ out', out'.map f = out →
        X.IsCap out' lakes := by
  classical
  let lakes : Fin 3 := if closed then 0 else if P.innerMarks U = 0 then 1 else 2
  refine ⟨lakes, fun X f hf hfN out' hmap => ?_⟩
  have hL : decide (lakes = 0) = closed := by
    simp only [lakes]
    cases closed <;> simp
    split_ifs <;> simp
  have hside : ∀ {a z x : Fin (C.cut P).size}, a ∈ out.head? → z ∈ out.getLast? →
      closed = false → _ → ∃ w ∈ h.opened.capFaces a z lakes, h.opened.faceSetoid w x :=
    fun ha hz hcl =>
      h.exists_capFaces_of_open_side hG hs hch hout hcl (by simp [lakes, hcl]) ha hz
  have hbesides : ∀ {o p}, o ∈ out → P.IsLowerPoint s b U p →
      h.opened.faceSetoid (h.opened.boundaryMate (h.opened.next (h.opened.next o)))
        (cutEquiv P (.beside p)) := fun ho hp => h.faceSetoid_next_next_out hG hs hout ho hp
  subst hmap
  refine hf.isCap_of_covered (h.hasSeparateCaps_opened hG hs) (h.hasRegularVertices_opened hG)
    (hL ▸ hch) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha o ho
    have ha' := List.mem_of_mem_head? ha
    obtain ⟨e, he, rfl⟩ := (hout a).1 ha'
    obtain ⟨e', he', rfl⟩ := (hout o).1 ho
    refine ⟨?_, ?_⟩
    · rw [h.boundaryMate_out hch hout he, h.boundaryMate_out hch hout he']
      exact h.faceSetoid_endLakes hG he.1 he'.1
    · rw [h.boundaryMate_next_next he' (h.count_rot_pos he'.1)]
      exact hbesides ha' (h.isLowerPoint_endPoint he'.1 _)
  · intro a ha z hz d hd hk
    have hdN : d ∈ N := (hfN d).2 hd
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    by_cases hW : cutEquiv P u ∈ P.frontierRegions K U
    · exact ⟨a, by simp [capFaces], h.faceSetoid_chain hch hout ha ((hN.quad_mem u hW).1 hdN)⟩
    rw [kind_unglue_of_not_mem _ hW] at hk
    by_cases hold : P.IsOldLakeDart (cutEquiv P u)
    · obtain ⟨v, hvN, hvold, hvb, hface⟩ :=
        h.exists_band_faceSetoid hG hs hN
          (fun x hx y hy hxm hym ht hxy => h.eq_of_mark_exit hG hs hN hx hy hxm hym ht hxy) hdN hold
      rcases h.capBand_oldLake_cases hG hch hout hvold hvb with
        ⟨x, hx, rfl⟩ | ⟨hcl, hv⟩ | ⟨p, hp, hkp, rfl⟩
      · obtain ⟨e, he, rfl⟩ := (hout a).1 (List.mem_of_mem_head? ha)
        refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        rw [h.boundaryMate_out hch hout he]
        exact Setoid.trans' _ (h.faceSetoid_endLakes hG he.1 hx) (Setoid.symm' _ hface)
      · refine hside ha hz hcl ?_
        rcases hv with ⟨a', ha', rfl⟩ | ⟨z', hz', rfl⟩
        · exact Or.inl (Option.mem_unique ha' ha ▸ Setoid.symm' _ hface)
        · exact Or.inr (Option.mem_unique hz' hz ▸ Setoid.symm' _ hface)
      · obtain ⟨hcl, hp'⟩ := h.faceSetoid_side hG hs hch hout hclosed hp hkp ha hz
        exact hside ha hz hcl (hp'.imp (fun e => Setoid.trans' _ e (Setoid.symm' _ hface))
          fun e => Setoid.trans' _ e (Setoid.symm' _ hface))
    · obtain ⟨p, hp⟩ : ∃ p, cutEquiv P u = cutEquiv P (.beside p) := by
        by_contra hn
        exact hold ⟨hk, fun p e => hn ⟨p, e⟩⟩
      obtain rfl := (cutEquiv P).injective hp
      exact ⟨_, List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        hbesides (List.mem_of_mem_head? ha) ((hN.beside_mem p).1 hdN)⟩
  · intro hone a ha z hz
    have hcl : closed = false := by
      cases hc : closed
      · rfl
      · simp [lakes, hc] at hone
    have hzero : P.innerMarks U = 0 := by
      by_contra hn
      simp [lakes, hcl, hn] at hone
    exact h.faceSetoid_open_sides hG hs hch hout hcl hzero ha hz
  · intro a ha z hz d hm hfar
    obtain ⟨e, he, rfl⟩ := (hout a).1 (List.mem_of_mem_head? ha)
    rw [h.boundaryMate_next_next he (h.count_rot_pos he.1)] at hfar
    obtain ⟨p, hp, rfl⟩ := h.exists_lower_of_faceSetoid_beside hG.steady hs
      (h.isLowerPoint_endPoint he.1 (h.count_rot_pos he.1)) hfar
    obtain ⟨hmate, hW | hkp⟩ := h.of_mark_beside hG.steady hm
    · refine Or.inl ?_
      rw [hmate]
      exact h.faceSetoid_chain hch hout ha
        ((hN.quad_mem _ hW).1 ((h.mem_along_iff hN p).2 hp))
    · obtain ⟨hcl, hp'⟩ := h.faceSetoid_side hG hs hch hout hclosed hp hkp ha hz
      refine Or.inr ⟨?_, hmate.symm ▸ hp'⟩
      simp only [lakes, hcl, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp
  · exact h.lakeEuler_eq_two hG.steady hG.separateCaps hs hN hf hfN
      (hf.hasSeparateCaps (h.hasSeparateCaps_opened hG hs))
      (hf.hasRegularVertices (h.hasRegularVertices_opened hG))
  · exact fun d hd _ => h.markDegree_mem hG hs hN ((hfN d).2 hd)
  · refine (congrArg Set.ncard (Set.ext fun d => and_congr_left fun _ => (hfN d).symm :
      _ = {d : Fin (C.cut P).size | d ∈ N ∧ h.opened.kind d = .lake ∧
        h.opened.mark d = true ∧ h.opened.markDegree d = 3})).trans
      ((h.ncard_branches hG hs hN hch hout hclosed).trans ?_)
    cases closed <;> simp [lakes]
    split_ifs <;> simp

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
