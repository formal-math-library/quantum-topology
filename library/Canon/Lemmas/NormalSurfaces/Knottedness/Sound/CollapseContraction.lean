/-
The contraction of parts with the shape of plates to these plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapsePotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Contraction

/-!
# Contracting parts to plates

A complex with parts of the shape of plates contracts to the complex with plates in their places:
a region of a part goes to the face of the plate it is in, an edge at the chain to its edge
outside, a marked edge inside to the edge of its line, and the others shrink.

## Main definitions

* `PatternedComplex.CollapseSetting.contraction`.

## Main results

* `PatternedComplex.CollapseSetting.isPiUseful`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}

open scoped Classical in
/-- The dart to which a dart of a kept edge goes. -/
noncomputable def image (d : Fin C.size) : Fin (C.plated D).size :=
  if S.IsVisible d then S.outside d
  else S.byPart S.old
    (fun k x => S.lineDart k (S.face k x) (S.face k ((S.part k).boundaryMate x))) d

/-- A dart of the region to which the region of a dart goes. -/
noncomputable def place : Fin C.size → Fin (C.plated D).size :=
  S.byPart S.old fun k x => S.faceDart k (S.face k x)

open scoped Classical in
/-- Whether the edge of a dart goes to an edge. -/
noncomputable def keep (d : Fin C.size) : Bool :=
  decide (S.IsVisible d) || C.mark d

/-- A kept edge is seen from outside or marked. -/
theorem keep_eq_true {d : Fin C.size} : S.keep d = true ↔ S.IsVisible d ∨ C.mark d = true := by
  simp [keep]

/-- An edge that shrinks is inner and has no mark. -/
theorem of_keep_eq_false {d : Fin C.size} (hk : C.kind d = .lake) (h : S.keep d = false) :
    S.IsInner d ∧ C.mark d = false := by
  simp only [keep, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact ⟨(S.isVisible_or_isInner hk).resolve_left h.1, h.2⟩

/-- The region of a dart goes into that of any dart over which it lies. -/
theorem sameRegion_faceDart {x : Fin (S.part k).size} {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) (h : S.liftDart e = S.emb k x) :
    (C.plated D).SameRegion (S.faceDart k (S.face k x)) e := by
  rcases S.liftDart_spec he with ⟨d, hd, rfl⟩ | ⟨-, l, y, z, hy, -, -, hr, -⟩
  · rw [S.liftDart_old hd] at h
    exact absurd (h ▸ hd) (S.emb_notMem k x)
  · rw [h] at hy
    obtain rfl := S.eq_of_emb_eq k l x y hy
    rwa [S.emb_injective k hy]

/-- The image of an inner marked dart. -/
theorem image_of_isInner {x : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x)
    (hm : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x)) :
    S.image (S.emb k x) =
      S.lineDart k (S.face k x) (S.face k ((S.part k).boundaryMate x)) := by
  rw [image, if_neg (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩), byPart_emb]

/-- An inner marked dart lies on a line. -/
theorem isPlateLine_face {x : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x)
    (hm : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate x))
    (hu : C.mark (S.emb k x) = true) :
    IsPlateLine (S.lakes k) (S.face k x) (S.face k ((S.part k).boundaryMate x)) ∧
      Relation.EqvGen ((S.part k).IsLineStep (S.out k)) x
        (S.seg k (S.face k x) (S.face k ((S.part k).boundaryMate x))) :=
  (S.shape k).mark_line x hx hm ((S.mark_emb k x hx hm).trans hu)

/-- The other side of a kept edge is kept and goes to the other side of the image. -/
private theorem keep_image_boundaryMate {d : Fin C.size} (hk : C.kind d = .lake)
    (h : S.keep d = true) :
    S.keep (C.boundaryMate d) = true ∧
      S.image (C.boundaryMate d) = (C.plated D).boundaryMate (S.image d) := by
  rcases S.isVisible_or_isInner hk with hv | ⟨k, x, hx, hm, rfl⟩
  · obtain ⟨hv', ho⟩ := S.boundaryMate_outside hv
    exact ⟨S.keep_eq_true.2 (.inl hv'), by rw [image, if_pos hv', image, if_pos hv, ho]⟩
  · have hu := (S.keep_eq_true.1 h).resolve_left
      (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩)
    refine ⟨S.keep_eq_true.2 (.inr ((C.mark_boundaryMate _).trans hu)), ?_⟩
    rw [S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2,
      S.image_of_isInner hm (by rwa [boundaryMate_boundaryMate]), boundaryMate_boundaryMate,
      S.image_of_isInner hx hm,
      S.boundaryMate_lineDart k (S.isPlateLine_face hx hm hu).1]

/-- **The contraction to the plates.** -/
noncomputable def contraction : C.Contraction (C.plated D) where
  keep := S.keep
  image := S.image
  place := S.place
  lift := S.liftDart
  potential := S.potential
  back := S.backCochain
  cochain := S.pullCochain (C.plated D).piCochain
  place_next d hk := by
    by_cases hd : d ∈ D.kept
    · rw [place, S.byPart_of_mem _ _ hd, S.byPart_of_mem _ _ (D.next_mem hd), ← S.next_old hd]
      exact ⟨1, by simp⟩
    obtain ⟨k, x, rfl⟩ := S.exists_emb hd
    have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
      rw [(S.chain_dart k hq).1] at hk
      exact RegionKind.noConfusion hk
    rw [place, ← S.emb_next, byPart_emb, byPart_emb,
      (S.shape k).face_next x ⟨(S.kind_emb k x hq).trans hk, hq⟩]
    exact Perm.SameCycle.refl _ _
  place_mate d hk h := by
    obtain ⟨⟨k, x, hx, hm, rfl⟩, hu⟩ := S.of_keep_eq_false hk h
    rw [place, S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2, byPart_emb, byPart_emb,
      ((S.shape k).face_mate x hx ((S.mark_emb k x hx hm).trans hu)).2]
    exact Perm.SameCycle.refl _ _
  place_image d hk h := by
    rcases S.isVisible_or_isInner hk with hv | ⟨k, x, hx, hm, rfl⟩
    · rw [image, if_pos hv]
      rcases hv with ⟨hk', hd | ⟨k, x, hx, rfl⟩⟩
      · rw [place, S.byPart_of_mem _ _ hd, S.outside_of_mem hd]
        exact Perm.SameCycle.refl _ _
      · rw [place, byPart_emb, outside_emb]
        exact S.sameRegion_faceDart (by rw [(S.exitImage_spec k hx).1]; exact nofun)
          (S.liftDart_exitImage hx)
    · have hu := (S.keep_eq_true.1 h).resolve_left
        (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩)
      obtain ⟨hl, -⟩ := S.isPlateLine_face hx hm hu
      rw [S.image_of_isInner hx hm, place, byPart_emb]
      have := S.sameRegion_faceDart (by rw [(S.lineDart_spec k hl).1]; exact nofun)
        (S.liftDart_lineDart hl)
      rwa [((S.shape k).seg_spec _ _ hl).2.1.2] at this
  kind_image d hk h := by
    rcases S.isVisible_or_isInner hk with hv | ⟨k, x, hx, hm, rfl⟩
    · rw [image, if_pos hv, S.kind_outside hv, hk]
    · have hu := (S.keep_eq_true.1 h).resolve_left
        (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩)
      rw [S.image_of_isInner hx hm, (S.lineDart_spec k (S.isPlateLine_face hx hm hu).1).1]
  image_mate d hk h := S.keep_image_boundaryMate hk h
  mark_image d hk h := by
    rcases S.isVisible_or_isInner hk with hv | ⟨k, x, hx, hm, rfl⟩
    · rw [image, if_pos hv, S.mark_outside hv]
    · have hu := (S.keep_eq_true.1 h).resolve_left
        (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩)
      rw [S.image_of_isInner hx hm, hu, (S.lineDart_spec k (S.isPlateLine_face hx hm hu).1).2.1]
  mark_eq_false d hk h := (S.of_keep_eq_false hk h).2
  crossing_cochain d hk := by
    rcases S.isVisible_or_isInner hk with hv | hi
    · rw [show S.keep d = true from S.keep_eq_true.2 (.inl hv), cond_true, image, if_pos hv]
      exact S.crossing_pullCorner _ hv
    · refine (S.crossing_pullCorner_eq_one _ (S.not_isVisible_of_isInner hi)).trans ?_
      cases h : S.keep d
      · rfl
      obtain ⟨k, x, hx, hm, rfl⟩ := hi
      have hu := (S.keep_eq_true.1 h).resolve_left
        (S.not_isVisible_of_isInner ⟨k, x, hx, hm, rfl⟩)
      rw [cond_true, S.image_of_isInner hx hm,
        S.crossing_lineDart _ (S.isPlateLine_face hx hm hu).1]
  potential_next d hk := S.potential_next (.inr hk)
  crossing_back d hk hu := by
    rcases S.isVisible_or_isInner hk with hv | hi
    · rw [show S.keep d = true from S.keep_eq_true.2 (.inl hv), cond_true, image, if_pos hv,
        S.crossing_backCochain hv]
    · rw [S.crossing_of_isInner hi hu, show S.keep d = false from
        Bool.eq_false_iff.2 fun h => (S.keep_eq_true.1 h).elim (S.not_isVisible_of_isInner hi)
          (by simp [hu]), cond_false]
  lift_spec e hu hk := by
    have he : (C.plated D).kind e ≠ .glued := by rw [hk]; exact nofun
    have hu' := (S.mark_liftDart he).trans hu
    refine ⟨(S.kind_liftDart he).trans hk, S.keep_eq_true.2 (.inr hu'), ?_⟩
    rcases S.liftDart_cases he with ⟨hv, ho⟩ | ⟨k, A, B, hl, el, e'⟩
    · rw [image, if_pos hv, ho]
    · obtain ⟨-, ⟨hs, hA⟩, hs', hB⟩ := (S.shape k).seg_spec _ _ hl
      rw [e', S.image_of_isInner hs hs', hA, hB, el]
  slide_lift d hk hu := by
    rcases S.isVisible_or_isInner hk with hv | ⟨k, x, hx, hm, rfl⟩
    · simpa [image, if_pos hv, S.liftDart_outside hv] using Slide.refl (C := C) d
    · obtain ⟨hl, hline⟩ := S.isPlateLine_face hx hm hu
      obtain ⟨-, ⟨hs, -⟩, hs', -⟩ := (S.shape k).seg_spec _ _ hl
      rw [S.image_of_isInner hx hm, S.liftDart_lineDart hl,
        S.boundaryMate_emb hs.2 (by rw [hs.1]; exact nofun) hs'.2,
        S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2]
      simpa [potential, byPart_emb] using S.slide_emb hline
  sector_lift e f hk h := S.sector_liftDart (by rw [hk]; exact nofun) h
  corner_lift e _ hk := by
    have he : (C.plated D).kind e ≠ .glued := by rw [hk]; exact nofun
    refine ⟨(S.backCochain_corner he).symm, ?_⟩
    rw [S.backCochain_corner ((kind_turn_ne_iff e).2 he), S.cornerValue_liftDart_turn he]
    rfl

include S in
/-- **Parts with the shape of plates may be replaced by these.** -/
theorem isPiUseful (h : (C.plated D).IsPiUseful) : C.IsPiUseful :=
  S.contraction.isPiUseful h

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
