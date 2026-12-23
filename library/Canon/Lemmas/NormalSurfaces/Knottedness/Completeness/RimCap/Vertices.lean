/-
The vertices on both sides of the quads over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Chain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Opened

/-!
# The vertices at the segments rising from a band disc

With the quads unglued the segments that rise from a point of a band disc keep together: the
vertices at their lower and upper ends hold the cell corners of one corner of the disc cut out
along its frontier. Such a corner has no end or two, crossed oppositely, and at its ends the upper
copy of the disc and the lower copy of the sheet above leave along marks.

## Main definitions

* `PatternedComplex.Pattern.riseDart`: the segment rising from a point.

## Main results

* `IsBallRim.vertexSetoid_along_iff`, `IsBallRim.vertexSetoid_riseDart_riseDart_iff`,
  `IsBallRim.not_vertexSetoid_riseDart_along`: the vertices.
* `IsBallRim.markDegree_along_eq_zero`, `IsBallRim.markDegree_along`,
  `IsBallRim.markDegree_riseDart_of_isRim`: the marks at them.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Pattern

/-- The segment on the upper side of a point, in the cut complex. -/
noncomputable def riseDart (P : C.Pattern) (s : Point P.count → Bool) (x : Point P.count) :
    Fin (C.cut P).size :=
  cutEquiv P (.seg (P.upperGap s x))

variable {P : C.Pattern} {s : Point P.count → Bool} {A : Point P.count → Prop}

/-- One step round the tail of a segment is the dart after the segment from the other side. -/
theorem rot_riseDart (hs : P.IsCoorientation s) (x : Point P.count) :
    (C.cut P).rot (P.riseDart s x) =
      cutEquiv P (P.cutNext (.seg (P.upperGap s (P.flipPoint x)))) := by
  rw [riseDart, cut_rot]
  refine congrArg (fun v => cutEquiv P (P.cutNext v)) ?_
  rw [upperGap_flipPoint hs]
  rfl

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- The other side of a segment is the segment rising from the other side of its point. -/
theorem flip_riseDart (x : Point P.count) :
    (C.cut P).flip (P.riseDart s x) = P.riseDart s (P.flipPoint x) := by
  rw [riseDart, cut_flip]
  refine congrArg (cutEquiv P) ?_
  rw [upperGap_flipPoint h.coorient]
  rfl

/-- Across a glued region a segment rises from the glued point. -/
theorem glue_riseDart {x : Point P.count} (hk : C.kind x.1 = .glued) :
    (C.cut P).glue (P.riseDart s x) = P.riseDart s (P.gluePoint x) := by
  rw [riseDart, cut_glue, cutGlue, if_pos (by rw [kind_upperGap, hk])]
  refine congrArg (cutEquiv P) ?_
  rw [upperGap_gluePoint h.coorient hk]
  rfl

omit h in
/-- A segment is of the kind of its point. -/
theorem kind_riseDart (x : Point P.count) : (C.cut P).kind (P.riseDart s x) = C.kind x.1 := by
  rw [riseDart, cut_kind]
  exact kind_upperGap x

/-- The dart round the tail of a segment runs along a sheet. -/
theorem exists_along {x : Point P.count} (hx : s x = true ∨ P.IsRim A x) :
    ∃ q, (C.cut P).rot (P.riseDart s x) = cutEquiv P (.along q) ∧
      s q = s (P.flipPoint x) ∧ (s x = true → q = P.flipPoint x) := by
  cases hy : s (P.flipPoint x)
  · refine ⟨P.flipPoint x, (rot_riseDart h.coorient x).trans (congrArg (cutEquiv P) ?_),
      hy, fun _ => rfl⟩
    rw [upperGap_of_down hy]
    exact P.cutNext_seg_eq_along rfl rfl
  · have hsx : s x = false := by
      rw [h.coorient.flip] at hy
      simpa using hy
    have hr : P.IsRim A (P.flipPoint x) :=
      (isRim_congr (circleSetoid_left _ _ x)).1 (hx.resolve_left (by simp [hsx]))
    obtain ⟨q, hq, hg, -⟩ := h.exists_above_up hr hy
    refine ⟨q, (rot_riseDart h.coorient x).trans (congrArg (cutEquiv P) ?_), hq,
      fun e => absurd (hsx.symm.trans e) (by simp)⟩
    obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hg
    rw [upperGap_of_up hy]
    exact P.cutNext_seg_eq_along e₁ e₂

/-- The third dart at the tail of a segment lies in a new lake. -/
theorem exists_beside {x : Point P.count} (hx : s x = true ∨ P.IsRim A x) :
    ∃ q, (C.cut P).rot ((C.cut P).rot (P.riseDart s x)) = cutEquiv P (.beside q) := by
  obtain ⟨q, hq, -⟩ := h.exists_along hx
  exact ⟨_, by rw [hq, cut_rot]; rfl⟩

/-- A segment is unglued exactly over the frontier. -/
theorem riseDart_mem_iff {x : Point P.count} (hx : A x) :
    P.riseDart s x ∈ P.rimRegions s A ↔ P.IsFrontier A x :=
  h.seg_upperGap_mem_rimRegions_iff hx

/-- A segment is in the boundary exactly at the ends of corners. -/
theorem unglueKind_riseDart {x : Point P.count} (hx : A x) :
    ((C.cut P).unglueKind (P.rimRegions s A) (P.riseDart s x) = .glued ↔
      ¬ P.IsCornerEnd A x) ∧
    ((C.cut P).unglueKind (P.rimRegions s A) (P.riseDart s x) = .lake ↔
      P.IsCornerEnd A x) := by
  rw [unglueKind, kind_riseDart]
  by_cases hf : P.IsFrontier A x
  · rw [if_pos ((h.riseDart_mem_iff hx).2 hf)]
    exact ⟨iff_of_false (by decide) (not_not.2 ⟨hx, .inr hf⟩),
      iff_of_true rfl ⟨hx, .inr hf⟩⟩
  · rw [if_neg fun e => hf ((h.riseDart_mem_iff hx).1 e)]
    have hce : P.IsCornerEnd A x ↔ C.kind x.1 = .lake :=
      ⟨fun e => e.2.resolve_right hf, fun e => ⟨hx, .inl e⟩⟩
    refine ⟨?_, hce.symm⟩
    rw [hce]
    cases hk : C.kind x.1
    · simp
    · simp
    · have := x.2.2
      have := P.count_eq_zero_of_cap x.1 hk
      omega

/-- The rotated segment is in the boundary exactly as the segment from the other side is. -/
theorem unglueKind_rot_riseDart (x : Point P.count) :
    (C.cut P).unglueKind (P.rimRegions s A) ((C.cut P).rot (P.riseDart s x)) =
      (C.cut P).unglueKind (P.rimRegions s A) (P.riseDart s (P.flipPoint x)) := by
  simp only [unglueKind, ← h.isUngluable_rimRegions.flip_mem_iff_rot_mem, PatternedComplex.kind_rot,
    h.flip_riseDart]

/-- Across a glued segment one goes on to the corner of the glued point. -/
theorem vertexSetoid_step {x : Point P.count} (hx : A x) (hk : C.kind x.1 = .glued)
    (hg : A (P.gluePoint x)) :
    h.opened.vertexSetoid (P.riseDart s x)
      (P.riseDart s (P.flipPoint (P.gluePoint x))) := by
  have hW : P.riseDart s x ∉ P.rimRegions s A := fun e =>
    ((h.riseDart_mem_iff hx).1 e).2 hg
  refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr
    ⟨(kind_unglue_of_not_mem _ hW).trans ((kind_riseDart x).trans hk), rfl⟩))
    (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl ?_)))
  show h.opened.next _ = _
  rw [next_apply]
  change (C.cut P).rot ((C.cut P).flip (((C.cut P).unglue _).glue (P.riseDart s x))) = _
  rw [glue_unglue, if_neg hW, h.glue_riseDart hk, h.flip_riseDart]
  rfl

/-- The tails of one corner crossed alike lie at one vertex. -/
private theorem vertexSetoid_riseDart_of_corner {x y : Point P.count}
    (hxy : P.rimCornerSetoid A x y) (hsy : s y = s x) {d : Fin (C.cut P).size}
    (hcyc : (C.cut P).rot.SameCycle (P.riseDart s y) d) :
    h.opened.vertexSetoid (P.riseDart s x) d := by
  let low : Point P.count → Point P.count := fun z => if s z = s x then z else P.flipPoint z
  let R : Point P.count → Prop := fun z =>
    h.opened.vertexSetoid (P.riseDart s x) (P.riseDart s (low z))
  have hflip : ∀ z, low (P.flipPoint z) = low z := fun z => by
    cases hz : s z <;> cases hx' : s x <;> simp [low, h.coorient.flip, hz, hx']
  have hglue : ∀ z, A z → A (P.gluePoint z) → C.kind z.1 = .glued →
      h.opened.vertexSetoid (P.riseDart s (low z)) (P.riseDart s (low (P.gluePoint z))) := by
    intro z hz hg hk
    by_cases e : s z = s x
    · have e' : s (P.gluePoint z) ≠ s x := by rw [h.coorient.glue z hk, e]; simp
      simp only [low, if_pos e, if_neg e']
      exact h.vertexSetoid_step hz hk hg
    · have e' : s (P.gluePoint z) = s x := by
        rw [h.coorient.glue z hk]
        revert e
        cases s z <;> cases s x <;> simp
      simp only [low, if_neg e, if_pos e']
      have := h.vertexSetoid_step hg (by rw [fst_gluePoint, C.kind_glue, hk])
        (by rwa [P.gluePoint_gluePoint])
      rw [P.gluePoint_gluePoint] at this
      exact Setoid.symm' _ this
  have key : P.rimCornerSetoid A ≤ Setoid.ker R := by
    refine Setoid.eqvGen_le fun u v huv => ?_
    rcases huv with rfl | rfl
    · exact propext (by simp only [R, hflip])
    · rw [pieceGlue]
      split_ifs with hI
      · by_cases hk : C.kind u.1 = .glued
        · exact propext ⟨fun e => Setoid.trans' _ e (hglue u hI.1 hI.2 hk),
            fun e => Setoid.trans' _ e (Setoid.symm' _ (hglue u hI.1 hI.2 hk))⟩
        · rw [P.gluePoint_eq_self hk]
      · rfl
  have hxx : R x := Eq.subst
    (motive := fun z => h.opened.vertexSetoid (P.riseDart s x) (P.riseDart s z))
    (if_pos rfl : low x = x).symm (Setoid.refl' _ _)
  have hy' : R y := (key hxy : R x = R y).mp hxx
  have hy : h.opened.vertexSetoid (P.riseDart s x) (P.riseDart s y) := Eq.subst
    (motive := fun z => h.opened.vertexSetoid (P.riseDart s x) (P.riseDart s z))
    (if_pos hsy : low y = y) hy'
  refine Setoid.trans' _ hy ?_
  obtain ⟨n, rfl⟩ := hcyc.exists_nat_pow_eq
  clear hy hy' hxx
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    refine Setoid.trans' _ (ih ⟨n, by simp⟩) (Relation.EqvGen.rel _ _ (Or.inl ?_))
    rw [pow_succ']
    rfl

/-- **The vertex at the tail of a segment holds the tails of one corner of the disc.** -/
theorem vertexSetoid_riseDart_iff {x : Point P.count} (hA : A x) (hx : s x = true ∨ P.IsRim A x)
    {d : Fin (C.cut P).size} :
    h.opened.vertexSetoid (P.riseDart s x) d ↔
      ∃ y, P.rimCornerSetoid A x y ∧ s y = s x ∧ (C.cut P).rot.SameCycle (P.riseDart s y) d := by
  set X := h.opened
  constructor
  · intro hd
    let S : Fin (C.cut P).size → Prop := fun d => ∃ y, P.rimCornerSetoid A x y ∧ s y = s x ∧
      (C.cut P).rot.SameCycle (P.riseDart s y) d
    have step : ∀ d : Fin (C.cut P).size, X.kind d = .glued → S d → S (X.next (X.glue d)) := by
      intro d hk ⟨y, hxy, hsy, hcyc⟩
      obtain ⟨hcirc, hAy'⟩ := of_rimCornerSetoid h.disc.flip hxy
      have hy : s y = true ∨ P.IsRim A y :=
        hx.imp (fun e => hsy.trans e) (isRim_congr hcirc).1
      have hyA : A y := hAy'.1 hA
      have hfA : A (P.flipPoint y) := (h.disc.flip y).2 hyA
      change (C.cut P).unglueKind (P.rimRegions s A) d = .glued at hk
      have hdW : d ∉ P.rimRegions s A := fun e => by simp [unglueKind, e] at hk
      have hnext : X.next (X.glue d) = (C.cut P).rot ((C.cut P).flip ((C.cut P).glue d)) := by
        rw [next_apply]
        change (C.cut P).rot ((C.cut P).flip (X.glue d)) = _
        rw [glue_unglue, if_neg hdW]
      have corner : ∀ z : Point P.count, A z → ¬ P.IsCornerEnd A z →
          C.kind z.1 = .glued ∧ P.rimCornerSetoid A z (P.gluePoint z) ∧
            s (P.gluePoint z) = !s z := by
        intro z hz hne
        have hne' := mt (pieceGlue_eq_self_iff hz).1 hne
        have hI : A z ∧ A (P.gluePoint z) := by_contra fun e => hne' (if_neg e)
        have hkz : C.kind z.1 = .glued := by
          by_contra e
          exact hne' ((if_pos hI).trans (P.gluePoint_eq_self e))
        exact ⟨hkz, Relation.EqvGen.rel _ _ (Or.inr (if_pos hI).symm), h.coorient.glue z hkz⟩
      rcases sameCycle_rot_iff.1 hcyc with rfl | rfl | rfl
      · obtain ⟨hky, hyg, hsg⟩ := corner y hyA ((h.unglueKind_riseDart hyA).1.1 hk)
        refine ⟨P.flipPoint (P.gluePoint y), Setoid.trans' _ hxy (Setoid.trans' _ hyg
          (circleSetoid_left _ _ _)), by rw [h.coorient.flip, hsg, hsy, Bool.not_not], ?_⟩
        rw [hnext, h.glue_riseDart hky, h.flip_riseDart]
        exact sameCycle_rot_iff.2 (.inr (.inl rfl))
      · obtain ⟨hky, hyg, hsg⟩ := corner (P.flipPoint y) hfA
          ((h.unglueKind_riseDart hfA).1.1 ((h.unglueKind_rot_riseDart y).symm.trans hk))
        refine ⟨P.gluePoint (P.flipPoint y), Setoid.trans' _ hxy (Setoid.trans' _
          (circleSetoid_left _ _ _) hyg), by rw [hsg, h.coorient.flip, hsy, Bool.not_not], ?_⟩
        rw [hnext]
        have e : (C.cut P).rot (P.riseDart s y) =
            (C.cut P).next (P.riseDart s (P.flipPoint y)) := by
          rw [next_apply, h.flip_riseDart, flipPoint_flipPoint]
        rw [e, ← next_apply]
        rw [show (C.cut P).next ((C.cut P).glue ((C.cut P).next (P.riseDart s (P.flipPoint y)))) =
          (C.cut P).glue (P.riseDart s (P.flipPoint y)) from
            (C.cut P).next_glue_next _ ((kind_riseDart _).trans hky), h.glue_riseDart hky]
      · obtain ⟨q, hq⟩ := h.exists_beside hy
        rw [hq] at hk hdW
        exfalso
        simp [unglueKind, hdW, cutKind] at hk
    have key : X.vertexSetoid ≤ Setoid.ker S := by
      refine Setoid.eqvGen_le fun u v huv => ?_
      rcases huv with rfl | ⟨hu, rfl⟩
      · exact propext (exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
          Perm.sameCycle_apply_right.symm)
      · refine propext ⟨step u hu, fun e => ?_⟩
        have := step _ (kind_next_glue hu) e
        rwa [next_glue_next_glue hu] at this
    exact (key hd : S (P.riseDart s x) = S d).mp
      ⟨x, Setoid.refl' _ _, rfl, Perm.SameCycle.refl _ _⟩
  · rintro ⟨y, hxy, hsy, hcyc⟩
    exact h.vertexSetoid_riseDart_of_corner hxy hsy hcyc

/-- A segment at the upper copy is followed round its tail by the arc there. -/
theorem rot_riseDart_flipPoint {u : Point P.count} (hu : s u = false) :
    (C.cut P).rot (P.riseDart s (P.flipPoint u)) = cutEquiv P (.along u) := by
  obtain ⟨q, hq, -, hq'⟩ := h.exists_along (x := P.flipPoint u)
    (Or.inl (by rw [h.coorient.flip, hu]; rfl))
  rw [hq, hq' (by rw [h.coorient.flip, hu]; rfl), flipPoint_flipPoint]

/-- **The corners of the upper copy.** -/
theorem vertexSetoid_along_iff {u v : Point P.count} (hu : A u) (hud : s u = false)
    (hvd : s v = false) :
    h.opened.vertexSetoid (cutEquiv P (.along u))
      (cutEquiv P (.along v)) ↔ P.rimCornerSetoid A u v := by
  have hs : s (P.flipPoint u) = true := by rw [h.coorient.flip, hud]; rfl
  have hiff : h.opened.vertexSetoid (cutEquiv P (.along u))
      (cutEquiv P (.along v)) ↔ h.opened.vertexSetoid
        (P.riseDart s (P.flipPoint u)) (cutEquiv P (.along v)) := by
    have e : h.opened.vertexSetoid (P.riseDart s (P.flipPoint u))
        (cutEquiv P (.along u)) :=
      Relation.EqvGen.rel _ _ (Or.inl (h.rot_riseDart_flipPoint hud).symm)
    exact ⟨Setoid.trans' _ e, Setoid.trans' _ (Setoid.symm' _ e)⟩
  rw [hiff, h.vertexSetoid_riseDart_iff ((h.disc.flip u).2 hu) (Or.inl hs)]
  refine ⟨fun ⟨y, huy, hy, hcyc⟩ => ?_, fun huv => ⟨P.flipPoint v, ?_, ?_, ?_⟩⟩
  · have hy' : s y = true := hy.trans hs
    rcases sameCycle_rot_iff.1 hcyc with e | e | e
    · cases (cutEquiv P).injective e
    · obtain ⟨q, hq, -, hq'⟩ := h.exists_along (x := y) (Or.inl hy')
      rw [hq] at e
      rw [CutDart.along.inj ((cutEquiv P).injective e), hq' hy']
      exact Setoid.trans' _ (circleSetoid_left _ _ u)
        (Setoid.trans' _ huy (circleSetoid_left _ _ y))
    · obtain ⟨q, hq⟩ := h.exists_beside (x := y) (Or.inl hy')
      rw [hq] at e
      cases (cutEquiv P).injective e
  · exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ u))
      (Setoid.trans' _ huv (circleSetoid_left _ _ v))
  · rw [h.coorient.flip, h.coorient.flip, hud, hvd]
  · exact sameCycle_rot_iff.2 (.inr (.inl (h.rot_riseDart_flipPoint hvd).symm))

/-- **The corners of the sheet above.** -/
theorem vertexSetoid_riseDart_riseDart_iff {u v : Point P.count} (hu : A u) (hur : P.IsRim A u)
    (hud : s u = false) (hv : A v) (hvd : s v = false) :
    h.opened.vertexSetoid (P.riseDart s u) (P.riseDart s v) ↔ P.rimCornerSetoid A u v := by
  rw [h.vertexSetoid_riseDart_iff hu (Or.inr hur)]
  refine ⟨fun ⟨y, huy, hy, hcyc⟩ => ?_,
    fun huv => ⟨v, huv, hvd.trans hud.symm, Perm.SameCycle.refl _ _⟩⟩
  obtain ⟨hcirc, -⟩ := of_rimCornerSetoid h.disc.flip huy
  have hyr := (isRim_congr hcirc).1 hur
  rcases sameCycle_rot_iff.1 hcyc with e | e | e
  · have e' := CutDart.seg.inj ((cutEquiv P).injective e)
    rwa [h.disc.apart y v hyr hv e'.symm]
  · obtain ⟨q, hq, -⟩ := h.exists_along (x := y) (Or.inr hyr)
    rw [hq] at e
    cases (cutEquiv P).injective e
  · obtain ⟨q, hq⟩ := h.exists_beside (x := y) (Or.inr hyr)
    rw [hq] at e
    cases (cutEquiv P).injective e

/-- **The upper copy and the sheet above have no vertex in common.** -/
theorem not_vertexSetoid_riseDart_along {u v : Point P.count} (hu : A u) (hur : P.IsRim A u)
    (hud : s u = false) (hvd : s v = false) :
    ¬ h.opened.vertexSetoid (P.riseDart s u) (cutEquiv P (.along v)) := by
  intro g
  obtain ⟨y, huy, hy, hcyc⟩ := (h.vertexSetoid_riseDart_iff hu (Or.inr hur)).1 g
  have hyr := (h.isRim_iff_of_corner huy).1 hur
  rcases sameCycle_rot_iff.1 hcyc with e | e | e
  · cases (cutEquiv P).injective e
  · obtain ⟨q, hq, hsq, -⟩ := h.exists_along (x := y) (Or.inr hyr)
    rw [hq] at e
    rw [← CutDart.along.inj ((cutEquiv P).injective e), hvd, h.coorient.flip, hy, hud] at hsq
    cases hsq
  · obtain ⟨q, hq⟩ := h.exists_beside (x := y) (Or.inr hyr)
    rw [hq] at e
    cases (cutEquiv P).injective e

/-- The edge rising from one corner has one mark. -/
theorem mark_riseDart_congr {x y : Point P.count}
    (hxy : P.rimCornerSetoid A x y) :
    h.opened.mark (P.riseDart s x) =
      h.opened.mark (P.riseDart s y) := by
  set X := h.opened
  induction hxy with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · rw [← h.flip_riseDart]
      exact (X.mark_flip _).symm
    · rw [pieceGlue]
      split_ifs with hI
      · by_cases hk : C.kind a.1 = .glued
        · have hW : P.riseDart s a ∉ P.rimRegions s A := fun e =>
            ((h.riseDart_mem_iff hI.1).1 e).2 hI.2
          have e : X.glue (P.riseDart s a) = P.riseDart s (P.gluePoint a) :=
            ((glue_unglue _ _).trans (if_neg hW)).trans (h.glue_riseDart hk)
          rw [← e]
          exact (X.mark_glue _).symm
        · rw [P.gluePoint_eq_self hk]
      · rfl
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

variable (hG : C.IsGoodStage)
include hG

/-- The marks at one tail: at the ends of its corner, and the segment when it is one. -/
theorem mark_at_corner {y : Point P.count} (hyA : A y) (hy : s y = true ∨ P.IsRim A y) :
    let X := h.opened
    let r := (C.cut P).rot (P.riseDart s y)
    ((X.kind r = .lake ∧ X.mark r = true) ↔ P.IsCornerEnd A (P.flipPoint y)) ∧
      ((X.kind ((C.cut P).rot r) = .lake ∧ X.mark ((C.cut P).rot r) = true) ↔
        P.IsCornerEnd A y) := by
  intro X r
  have hW := h.isUngluable_rimRegions
  have hfA : A (P.flipPoint y) := (h.disc.flip y).2 hyA
  obtain ⟨q, hq, -, -⟩ := h.exists_along hy
  change (C.cut P).rot (P.riseDart s y) = _ at hq
  have hkind : C.kind q.1 = C.kind (P.flipPoint y).1 := by
    have := congrArg (C.cut P).kind hq
    rw [PatternedComplex.kind_rot, h.flip_riseDart, kind_riseDart, cut_kind] at this
    exact this.symm
  have hmem : cutEquiv P (.along q) ∈ P.rimRegions s A ↔ P.IsFrontier A (P.flipPoint y) := by
    rw [← hq, ← hW.flip_mem_iff_rot_mem, h.flip_riseDart, h.riseDart_mem_iff hfA]
  have hbes : cutEquiv P (.beside q) ∉ P.rimRegions s A :=
    hW.not_mem (by simp [cutKind])
  have hbeside : cutEquiv P (.beside q) = (C.cut P).flip (cutEquiv P (.along q)) :=
    (cut_flip P (.along q)).symm
  refine ⟨⟨fun e => (h.unglueKind_riseDart hfA).2.1 ?_, fun e => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [← h.unglueKind_rot_riseDart]
    exact e.1
  · exact (h.unglueKind_rot_riseDart y).trans ((h.unglueKind_riseDart hfA).2.2 e)
  · show X.mark ((C.cut P).rot (P.riseDart s y)) = true
    rw [hq, mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P)]
    rcases e.2 with hl | hf
    · exact Or.inl ((cut_mark P _).trans (decide_eq_true (hkind.trans hl)))
    · exact Or.inr (Or.inl ⟨hmem.2 hf, by rw [← hbeside, cut_kind]; rfl⟩)
  · set b := (C.cut P).rot r
    have hkb : (C.cut P).kind ((C.cut P).flip b) = C.kind y.1 := by
      rw [← PatternedComplex.kind_rot, PatternedComplex.rot_rot_rot, kind_riseDart]
    have hmb : (C.cut P).flip b ∈ P.rimRegions s A ↔ P.IsFrontier A y := by
      rw [hW.flip_mem_iff_rot_mem, PatternedComplex.rot_rot_rot, h.riseDart_mem_iff hyA]
    obtain ⟨q', hq'⟩ := h.exists_beside hy
    change b = _ at hq'
    have hbk : (C.cut P).kind b = .lake := by rw [hq', cut_kind]; rfl
    have hbW : b ∉ P.rimRegions s A := hW.not_mem (by simp [hbk])
    refine ⟨fun e => ⟨hyA, ?_⟩, fun e => ⟨(kind_unglue_of_not_mem _ hbW).trans hbk, ?_⟩⟩
    · rcases (hW.isUnglueMarked_iff (hG.steady.cut P)).1 ((mark_unglue hW b).1 e.2) with
        hm | hm | hm
      · rw [hq', cut_mark] at hm
        refine Or.inl (hkb.symm.trans ?_)
        rw [hq', cut_flip, cut_kind]
        exact of_decide_eq_true hm
      · exact absurd hm.1 hbW
      · exact Or.inr (hmb.1 hm.1)
    · rw [mark_unglue, hW.isUnglueMarked_iff (hG.steady.cut P)]
      rcases e.2 with hl | hf
      · refine Or.inl ?_
        rw [hq', cut_flip, cut_kind] at hkb
        rw [hq', cut_mark]
        exact decide_eq_true (hkb.trans hl)
      · exact Or.inr (Or.inr ⟨hmb.2 hf, hbk⟩)

/-- The marks at the tail of a segment, by the corners. -/
theorem exists_of_mark {x : Point P.count} (hA : A x) (hx : s x = true ∨ P.IsRim A x)
    {d : Fin (C.cut P).size}
    (hd : h.opened.vertexSetoid (P.riseDart s x) d)
    (hk : h.opened.kind d = .lake)
    (hm : h.opened.mark d = true) :
    ∃ y, P.rimCornerSetoid A x y ∧ s y = s x ∧
      ((P.IsCornerEnd A y ∧ d = P.riseDart s y) ∨
        (P.IsCornerEnd A (P.flipPoint y) ∧ d = (C.cut P).rot (P.riseDart s y)) ∨
        (P.IsCornerEnd A y ∧ d = (C.cut P).rot ((C.cut P).rot (P.riseDart s y)))) := by
  obtain ⟨y, hxy, hsy, hcyc⟩ := (h.vertexSetoid_riseDart_iff hA hx).1 hd
  obtain ⟨hcirc, hAy⟩ := of_rimCornerSetoid h.disc.flip hxy
  have hy : s y = true ∨ P.IsRim A y := hx.imp (fun e => hsy.trans e) (isRim_congr hcirc).1
  have hmk := h.mark_at_corner hG (hAy.1 hA) hy
  refine ⟨y, hxy, hsy, ?_⟩
  rcases sameCycle_rot_iff.1 hcyc with rfl | rfl | rfl
  · exact Or.inl ⟨(h.unglueKind_riseDart (hAy.1 hA)).2.1 hk, rfl⟩
  · exact Or.inr (Or.inl ⟨hmk.1.1 ⟨hk, hm⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨hmk.2.1 ⟨hk, hm⟩, rfl⟩)

/-- **The marks at the tail of a segment at the end of a corner.** -/
theorem markDegree_riseDart {x : Point P.count} (hx : P.IsCornerEnd A x)
    (hxr : s x = true ∨ P.IsRim A x) :
    h.opened.markDegree (P.riseDart s x) =
      if h.opened.mark (P.riseDart s x) then 3 else 2 := by
  classical
  set X := h.opened
  obtain ⟨x', hx', -, hxx', hsx', -, huniq⟩ := h.exists_cornerMate hx
  have hfl : ∀ y, P.rimCornerSetoid A x y → P.rimCornerSetoid A x (P.flipPoint y) := fun y hy =>
    Setoid.trans' _ hy (circleSetoid_left _ _ y)
  set d₁ := (C.cut P).rot ((C.cut P).rot (P.riseDart s x)) with hd₁
  set d₂ := (C.cut P).rot (P.riseDart s (P.flipPoint x')) with hd₂
  have hsf : s (P.flipPoint x') = s x := by rw [h.coorient.flip, hsx', Bool.not_not]
  have hxr' : s (P.flipPoint x') = true ∨ P.IsRim A (P.flipPoint x') :=
    hxr.imp (fun e => hsf.trans e)
      (h.isRim_iff_of_corner (hfl _ hxx')).1
  have hA' : A (P.flipPoint x') := (h.disc.flip x').2 hx'.1
  have hv : ∀ d, (∃ y, P.rimCornerSetoid A x y ∧ s y = s x ∧
      (C.cut P).rot.SameCycle (P.riseDart s y) d) → X.vertexSetoid (P.riseDart s x) d :=
    fun d => (h.vertexSetoid_riseDart_iff hx.1 hxr).2
  have h₁ : X.kind d₁ = .lake ∧ X.mark d₁ = true ∧ X.vertexSetoid (P.riseDart s x) d₁ := by
    obtain ⟨ha, hb⟩ := (h.mark_at_corner hG hx.1 hxr).2.2 hx
    exact ⟨ha, hb, hv _ ⟨x, Setoid.refl' _ _, rfl, sameCycle_rot_iff.2 (.inr (.inr rfl))⟩⟩
  have h₂ : X.kind d₂ = .lake ∧ X.mark d₂ = true ∧ X.vertexSetoid (P.riseDart s x) d₂ := by
    obtain ⟨ha, hb⟩ := (h.mark_at_corner hG hA' hxr').1.2 (by rwa [flipPoint_flipPoint])
    exact ⟨ha, hb, hv _ ⟨_, hfl _ hxx', hsf, sameCycle_rot_iff.2 (.inr (.inl rfl))⟩⟩
  have hset : {e | X.kind e = .lake ∧ X.mark e = true ∧ X.vertexSetoid (P.riseDart s x) e} =
      {d₁, d₂} ∪ (if X.mark (P.riseDart s x) = true then {P.riseDart s x} else ∅) := by
    ext d
    constructor
    · rintro ⟨hk, hm, hd⟩
      obtain ⟨y, hxy, hsy, ⟨hy, e⟩ | ⟨hy, e⟩ | ⟨hy, e⟩⟩ := h.exists_of_mark hG hx.1 hxr hd hk hm
      · have hyx : y = x := (huniq y hy hxy).resolve_right fun e' => by
          rw [e', hsx'] at hsy
          simp at hsy
        rw [e, hyx] at hm
        exact Or.inr (by rw [if_pos hm, e, hyx]; rfl)
      · have hyx : P.flipPoint y = x' := (huniq _ hy (hfl y hxy)).resolve_left fun e' => by
          have := congrArg s e'
          rw [h.coorient.flip, hsy] at this
          simp at this
        exact Or.inl (Or.inr (by rw [e, hd₂, ← hyx, flipPoint_flipPoint]; rfl))
      · have hyx : y = x := (huniq y hy hxy).resolve_right fun e' => by
          rw [e', hsx'] at hsy
          simp at hsy
        exact Or.inl (Or.inl (by rw [e, hyx]))
    · rintro ((rfl | rfl) | hd)
      · exact h₁
      · exact h₂
      · split_ifs at hd with hm
        · obtain rfl : d = P.riseDart s x := hd
          exact ⟨(h.unglueKind_riseDart hx.1).2.2 hx, hm, Setoid.refl' _ _⟩
        · cases hd
  obtain ⟨q₁, hq₁⟩ := h.exists_beside hxr
  obtain ⟨q₂, hq₂, -⟩ := h.exists_along hxr'
  have n₁₂ : d₁ ≠ d₂ := by
    rw [hd₁, hd₂, hq₁, hq₂]
    exact fun e => by cases (cutEquiv P).injective e
  have n₁ : d₁ ≠ P.riseDart s x := by
    rw [hd₁, hq₁]
    exact fun e => by cases (cutEquiv P).injective e
  have n₂ : d₂ ≠ P.riseDart s x := by
    rw [hd₂, hq₂]
    exact fun e => by cases (cutEquiv P).injective e
  refine (congrArg Set.ncard hset).trans ?_
  split_ifs with hm
  · refine (congrArg Set.ncard (Set.union_singleton ..)).trans ?_
    exact (Set.ncard_insert_of_notMem (fun e => e.elim (fun e => n₁ e.symm) fun e => n₂ e.symm)
      (Set.toFinite _)).trans (congrArg (· + 1) (Set.ncard_pair n₁₂))
  · exact (congrArg Set.ncard (Set.union_empty _)).trans (Set.ncard_pair n₁₂)

/-- At a corner of the upper copy without ends no marks meet. -/
theorem markDegree_along_eq_zero {u : Point P.count} (hu : A u) (hud : s u = false)
    (hno : ∀ x, P.rimCornerSetoid A u x → ¬ P.IsCornerEnd A x) :
    h.opened.markDegree (cutEquiv P (.along u)) = 0 := by
  refine (Set.ncard_eq_zero (Set.toFinite _)).2 ?_
  refine Set.eq_empty_iff_forall_notMem.2 fun d ⟨hk, hm, hd⟩ => ?_
  obtain ⟨y, huy, -, ⟨hy, -⟩ | ⟨hy, -⟩ | ⟨hy, -⟩⟩ :=
    h.exists_of_mark hG ((h.disc.flip u).2 hu) (Or.inl (by rw [h.coorient.flip, hud]; rfl))
      (Setoid.trans' _ (Relation.EqvGen.rel _ _
        (Or.inl (h.rot_riseDart_flipPoint hud).symm)) hd) hk hm
  · exact hno y (Setoid.trans' _ (circleSetoid_left _ _ u) huy) hy
  · exact hno _ (Setoid.trans' _ (circleSetoid_left _ _ u)
      (Setoid.trans' _ huy (circleSetoid_left _ _ y))) hy
  · exact hno y (Setoid.trans' _ (circleSetoid_left _ _ u) huy) hy

/-- **The marks at a corner of the upper copy with ends.** -/
theorem markDegree_along {u x : Point P.count} (hu : A u) (hud : s u = false)
    (hx : P.IsCornerEnd A x) (hxu : s x = true) (hux : P.rimCornerSetoid A u x) :
    h.opened.markDegree (cutEquiv P (.along u)) =
      if h.opened.mark
        (cutEquiv P (.seg (P.upperGap s x))) then 3 else 2 := by
  have hs : s (P.flipPoint u) = true := by rw [h.coorient.flip, hud]; rfl
  refine (markDegree_eq_of_vertexSetoid ?_).trans (h.markDegree_riseDart hG hx (Or.inl hxu))
  refine Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel _ _
    (Or.inl (h.rot_riseDart_flipPoint hud).symm))) ?_
  exact (h.vertexSetoid_riseDart_iff ((h.disc.flip u).2 hu) (Or.inl hs)).2
    ⟨x, Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ u)) hux, hxu.trans hs.symm,
      Perm.SameCycle.refl _ _⟩

/-- **The marks at a corner of the sheet above.** -/
theorem markDegree_riseDart_of_isRim {u x : Point P.count} (hu : A u) (hur : P.IsRim A u)
    (hud : s u = false) (hx : P.IsCornerEnd A x) (hxu : s x = true)
    (hux : P.rimCornerSetoid A u x) :
    h.opened.markDegree (P.riseDart s u) =
      if h.opened.mark (P.riseDart s x) then 3 else 2 := by
  obtain ⟨y, hy, -, hxy, hsy, -, -⟩ := h.exists_cornerMate hx
  have huy : P.rimCornerSetoid A u y := Setoid.trans' _ hux hxy
  have hyr : P.IsRim A y := (h.isRim_iff_of_corner huy).1 hur
  have hsy' : s y = false := by rw [hsy, hxu]; rfl
  refine (markDegree_eq_of_vertexSetoid ?_).trans
    ((h.markDegree_riseDart hG hy (Or.inr hyr)).trans ?_)
  · exact (h.vertexSetoid_riseDart_iff hu (Or.inr hur)).2
      ⟨y, huy, hsy'.trans hud.symm, Perm.SameCycle.refl _ _⟩
  · rw [← h.mark_riseDart_congr hxy]

end IsBallRim

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
