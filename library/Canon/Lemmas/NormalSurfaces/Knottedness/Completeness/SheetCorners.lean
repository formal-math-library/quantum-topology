/-
The corners and edges of the new lakes of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation

/-!
# Corners and edges of the new lakes

Along a two-sided surface the new lakes of the cut have one vertex on each side of every point of
the surface, and their edges lie across the glued regions from one another, or are marked seams
against the old lakes.

## Main results

* `PatternedComplex.vertexSetoid_beside_iff`: the vertices.
* `PatternedComplex.boundaryMate_beside`: the edges.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Pattern

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- The other boundary dart at the edge of a new lake: across the glued region, or the old lake
along the arc. -/
theorem boundaryMate_beside (p : Point P.count) :
    (C.cut P).boundaryMate (cutEquiv P (.beside p)) =
      if C.kind p.1 = .glued then cutEquiv P (.beside (P.gluePoint (P.arc p)))
      else cutEquiv P (.along p) := by
  have h1 : (C.cut P).kind (cutEquiv P (.beside p)) ≠ .glued := by
    rw [cut_kind]
    simp [cutKind]
  have hflip : circleSetoid (C.cut P).flip (C.cut P).glue (cutEquiv P (.beside p))
      (cutEquiv P (.along p)) := by
    have := circleSetoid_left (C.cut P).flip (C.cut P).glue (cutEquiv P (.beside p))
    rwa [cut_flip] at this
  split_ifs with hk
  · have hglue := circleSetoid_right (C.cut P).flip (C.cut P).glue (cutEquiv P (.along p))
    rw [cut_glue, cutGlue, if_pos hk] at hglue
    have hflip' := circleSetoid_left (C.cut P).flip (C.cut P).glue
      (cutEquiv P (.along (P.gluePoint (P.arc p))))
    rw [cut_flip] at hflip'
    refine ((eq_or_eq_boundaryMate h1 ?_
      (Setoid.trans' _ hflip (Setoid.trans' _ hglue hflip'))).resolve_left fun e => ?_).symm
    · rw [cut_kind]
      simp [cutFlip, cutKind]
    · have e' : P.gluePoint (P.arc p) = p := CutDart.beside.inj ((cutEquiv P).injective e)
      have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
      have hg : (P.arc p).1 = C.glue p.1 := by
        conv_rhs => rw [← e', fst_gluePoint, C.glue_glue]
      have hs' : C.SameRegion p.1 (C.glue p.1) := hg ▸ P.sameRegion_arc p
      exact C.glue_not_sameCycle p.1 hk hs'
  · refine ((eq_or_eq_boundaryMate h1 ?_ hflip).resolve_left fun e => ?_).symm
    · rw [cut_kind]
      exact hk
    · cases (cutEquiv P).injective e

/-- Beyond the end before a point the corner turns to the dart along the point at the other end. -/
theorem cutNext_cutFlip_seg_place (r : Point P.count) :
    P.cutNext (P.cutFlip (.seg r.place)) = .along (P.flipPoint r) := by
  refine P.cutNext_seg_eq_along ?_ ?_
  · simp [Point.place]
  · have := r.2.2
    simp only [Point.place, Fin.val_succ, val_flipPoint]
    omega

/-- In a glued region the corner turns to the dart along the point seen from across. -/
theorem cutNext_cutGlue_seg_place {r : Point P.count} (hk : C.kind r.1 = .glued) :
    P.cutNext (P.cutGlue (.seg r.place)) = .along (P.gluePoint r) := by
  rw [cutGlue, if_pos (show C.kind r.place.1 = .glued from hk)]
  refine P.cutNext_seg_eq_along ?_ ?_
  · simp [Point.place]
  · have := r.2.2
    simp only [Point.place, Fin.val_succ, P.val_gluePoint hk]
    omega

/-- The darts beside two points on one side of one circle are at one vertex of the cut. -/
theorem vertexSetoid_beside_of_circle (hs : P.IsCoorientation s) {p p' : Point P.count}
    (h : circleSetoid P.flipPoint P.gluePoint (P.arc p) (P.arc p')) (hsp : s p = s p') :
    (C.cut P).vertexSetoid (cutEquiv P (.beside p)) (cutEquiv P (.beside p')) := by
  classical
  let e : Point P.count → Fin (C.cut P).size := fun r =>
    if s r = s (P.arc p) then cutEquiv P (.seg r.place) else cutEquiv P (.along r)
  have hcorner : ∀ r : Point P.count, (C.cut P).vertexSetoid (cutEquiv P (.seg r.place))
      (cutEquiv P (.along (P.flipPoint r))) := fun r =>
    Relation.EqvGen.rel _ _ (Or.inl (by rw [cut_rot, cutNext_cutFlip_seg_place]))
  have hacross : ∀ r : Point P.count, C.kind r.1 = .glued →
      (C.cut P).vertexSetoid (cutEquiv P (.seg r.place))
        (cutEquiv P (.along (P.gluePoint r))) := fun r hk =>
    Relation.EqvGen.rel _ _ (Or.inr ⟨(cut_kind P _).trans hk, by
      rw [cut_glue, cut_next, cutNext_cutGlue_seg_place hk]⟩)
  have key : ∀ u v, circleSetoid P.flipPoint P.gluePoint u v →
      (C.cut P).vertexSetoid (e u) (e v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · by_cases hu : s u = s (P.arc p)
        · simp only [e, if_pos hu, hs.flip, hu, Bool.not_eq_self, if_false]
          exact hcorner u
        · simp only [e, if_neg hu]
          rw [if_pos (show s (P.flipPoint u) = s (P.arc p) by
            rw [hs.flip]; revert hu; cases s u <;> cases s (P.arc p) <;> simp)]
          refine Setoid.symm' _ ?_
          simpa only [P.flipPoint_flipPoint] using hcorner (P.flipPoint u)
      · by_cases hk : C.kind u.1 = .glued
        · by_cases hu : s u = s (P.arc p)
          · simp only [e, if_pos hu, hs.glue u hk, hu, Bool.not_eq_self, if_false]
            exact hacross u hk
          · simp only [e, if_neg hu]
            rw [if_pos (show s (P.gluePoint u) = s (P.arc p) by
              rw [hs.glue u hk]; revert hu; cases s u <;> cases s (P.arc p) <;> simp)]
            refine Setoid.symm' _ ?_
            simpa only [P.gluePoint_gluePoint] using
              hacross (P.gluePoint u) (by rw [fst_gluePoint, C.kind_glue, hk])
        · rw [P.gluePoint_eq_self hk]
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  have hbeside : ∀ r, s r = s p → (C.cut P).vertexSetoid (cutEquiv P (.beside r))
      (e (P.arc r)) := fun r hr => by
    simp only [e, hs.arc, hr, if_true]
    exact Relation.EqvGen.rel _ _ (Or.inl (by rw [cut_rot]; rfl))
  exact Setoid.trans' _ (hbeside p rfl)
    (Setoid.trans' _ (key _ _ h) (Setoid.symm' _ (hbeside p' hsp.symm)))

/-- **A side of a point of the surface is one vertex of the cut**, and different ones differ. -/
theorem vertexSetoid_beside_iff (hs : P.IsCoorientation s) {p p' : Point P.count} :
    (C.cut P).vertexSetoid (cutEquiv P (.beside p)) (cutEquiv P (.beside p')) ↔
      circleSetoid P.flipPoint P.gluePoint (P.arc p) (P.arc p') ∧ s p = s p' := by
  classical
  constructor
  · let cls : Point P.count → Quotient (circleSetoid P.flipPoint P.gluePoint) := Quotient.mk _
    let τ : P.CutDart → Option (Quotient (circleSetoid P.flipPoint P.gluePoint) × Bool) :=
      fun u => match u with
      | .seg x => if h : x.2.1 = 0 then none else
          some (cls ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, s ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩)
      | .along r => some (cls r, !s r)
      | .beside r => some (cls (P.arc r), !s r)
    have hplace : ∀ r : Point P.count, τ (.seg r.place) = some (cls r, s r) := fun r => by
      have h : (⟨r.1, ⟨r.place.2.1 - 1, by simp [Point.place]⟩⟩ : Point P.count) = r :=
        Point.ext_val rfl (by simp [Point.place])
      simp only [τ, Point.place, Fin.val_succ, Nat.succ_ne_zero, dite_false]
      simp only [Point.place, Fin.val_succ] at h
      rw [h]
    have hfc : ∀ r, cls (P.flipPoint r) = cls r := fun r =>
      Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ r))
    have hgc : ∀ r, cls (P.gluePoint r) = cls r := fun r =>
      Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ r))
    have hzero : ∀ x : Place P.count, x.2.1 = 0 → ∀ f : Perm (Fin C.size),
        ∀ hc : P.count (f x.1) = P.count x.1,
        τ (P.cutNext (.seg ⟨f x.1, ⟨P.count x.1 - x.2.1, by omega⟩⟩)) = none := by
      intro x hx f hc
      rw [cutNext, dif_neg (show ¬ P.count x.1 - x.2.1 < P.count (f x.1) by omega)]
      exact dif_pos rfl
    have key : ∀ u v, (C.cut P).vertexSetoid u v →
        τ ((cutEquiv P).symm u) = τ ((cutEquiv P).symm v) := by
      intro u v h
      induction h with
      | rel a b hab =>
        obtain ⟨w, rfl⟩ := (cutEquiv P).surjective a
        rcases hab with rfl | ⟨hk, rfl⟩
        · rw [cut_rot, symm_apply_apply, symm_apply_apply]
          rcases w with x | r | r
          · by_cases hx : x.2.1 = 0
            · rw [show P.cutNext (P.cutFlip (.seg x)) = _ from rfl, cutFlip,
                hzero x hx C.flip (P.count_flip _)]
              exact dif_pos hx
            · obtain ⟨r, rfl⟩ : ∃ r : Point P.count, r.place = x :=
                ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (by simp [Point.place]; omega)⟩
              rw [cutNext_cutFlip_seg_place, hplace]
              simp only [τ, hfc, hs.flip, Bool.not_not]
          · simp only [cutFlip, cutNext, τ, P.arc_arc, hfc, hs.arc, hs.flip, Bool.not_not]
          · simp only [cutFlip, cutNext]
            rw [hplace]
            simp only [τ, hs.arc]
        · rw [cut_kind] at hk
          rw [cut_glue, cut_next, symm_apply_apply, symm_apply_apply]
          rcases w with x | r | r
          · replace hk : C.kind x.1 = .glued := hk
            by_cases hx : x.2.1 = 0
            · rw [cutGlue, if_pos hk, hzero x hx C.glue (P.count_glue _)]
              exact dif_pos hx
            · obtain ⟨r, rfl⟩ : ∃ r : Point P.count, r.place = x :=
                ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl (by simp [Point.place]; omega)⟩
              rw [cutNext_cutGlue_seg_place hk, hplace]
              simp only [τ, hgc, hs.glue r hk, Bool.not_not]
          · replace hk : C.kind r.1 = .glued := hk
            simp only [cutGlue, if_pos hk, cutNext]
            rw [hplace, show P.arc (P.gluePoint (P.arc r)) = P.gluePoint r by
              rw [P.arc_gluePoint, P.arc_arc]]
            simp only [τ, hgc, hs.glue r hk]
          · cases hk
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    intro h
    have h' := key _ _ h
    simp only [symm_apply_apply, τ, Option.some.injEq, Prod.mk.injEq] at h'
    exact ⟨Quotient.exact h'.1, Bool.not_inj h'.2⟩
  · exact fun h => vertexSetoid_beside_of_circle hs h.1 h.2

end NormalSurfaces.Knottedness.PatternedComplex
