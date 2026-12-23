/-
Trivial walks of a thickened complex seen in the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenRetract.Potentials

/-!
# Forgetting the bands

A face cochain of the thickened complex in the universal group of the complex gives the old corners
their potentials and the corners at the sides of a band potentials by which a crossing of the old
edge and the far one of the side is crossing the edge.  A marked upright is a piece of the line of
marks that leaves the corner it is glued at, so slides and vertices of three marks come back, and
a trivial walk that follows a walk comes from a trivial walk.

## Main definitions

* `PatternedComplex.IsThickenable.lineDart`: the old crossing of the marks for a new one.

## Main results

* `PatternedComplex.IsThickenable.isTrivialWalk_of_thickWalk`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

namespace IsThickenable

variable (h : C.IsThickenable W) (hc : C.IsVertexCapped) (hs : C.HasSteadyBridges)

/-- The old crossing of the marks for a dart of the thickened complex: for an upright that of the
mark at the corner where it is glued. -/
def lineDart : C.ThickDart W → Fin C.size
  | .old d => d
  | .post x => C.rot (C.glue x.1)
  | .band x | .quad x => x.1
  | .hub x | .hubPost x | .cover x => x.1

variable (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)

/-- A marked edge is in lakes on both sides and turns in its cell. -/
theorem marked_facts (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (h : C.IsThickenable W) {d : Fin C.size} (hm : C.mark d = true) :
    C.kind d ≠ .glued ∧ C.kind (C.flip d) ≠ .glued ∧ C.flip d ∉ W ∧ C.kind (C.rot d) = .lake ∧
      C.turn d = C.rot d ∧ C.boundaryMate d = C.flip d := by
  obtain ⟨hk, hkf⟩ := hseam d hm
  have hd : C.kind d ≠ .glued := by rw [hk]; exact RegionKind.noConfusion
  have hf : C.kind (C.flip d) ≠ .glued := by rw [hkf]; exact RegionKind.noConfusion
  exact ⟨hd, hf, h.isUngluable.not_mem hf, (kind_rot d).trans hkf,
    turn_eq_rot_of_ne_glued hd hf, boundaryMate_eq_flip hd hf⟩

include hseam in
/-- A marked dart of the thickened complex is old or an upright off the bridges. -/
theorem exists_of_thickMark {u : C.ThickDart W} (hu : h.thickMark u = true) :
    (∃ d, u = .old d ∧ C.mark d = true) ∨ ∃ x : {d // d ∈ W}, u = .post x ∧
      C.mark (C.rot (C.next x.1)) = true ∧ ¬ C.IsPinchDart W x.1 ∧
      ¬ C.IsPinchDart W (C.next x.1) := by
  rcases u with d | x | x | x | x | x | x
  · exact Or.inl ⟨d, rfl, hu⟩
  · cases hu
  · cases hu
  · refine Or.inr ⟨x, rfl, hu, fun e => ?_, fun e => ?_⟩
    · rw [show h.thickMark (.post x) = C.mark (C.rot (C.next x.1)) from rfl,
        h.mark_pinch _ e] at hu
      cases hu
    · have := (hseam _ hu).1
      rw [kind_rot, e.2] at this
      cases this
  · cases hu
  · cases hu
  · cases hu

include hs hseam in
/-- **Where a mark runs into the set** it goes on from the glued corner. -/
theorem sector_of_rot_mem (h : C.IsThickenable W) {d : Fin C.size} (hm : C.mark d = true)
    (hz : C.flip (C.rot d) ∈ W) : C.Sector d (C.rot (C.glue (C.flip (C.rot d)))) := by
  obtain ⟨-, -, -, hr, ht, -⟩ := marked_facts hseam h hm
  refine sector_of_turn_turn hm ?_ ?_ ?_
  · rw [← h.mark_corner _ hz, next_flip, C.rot_rot_rot, hm]
  · rw [ht, ← C.mark_flip]
    exact h.mark_eq _ hz
  · rw [ht, hs.turn_eq_rot_glue (by rw [hr]; exact RegionKind.noConfusion)
      (h.isUngluable.kind _ hz)]

include hs hseam in
/-- The sector from a mark that runs into the set ends at the upright there. -/
theorem eq_post_of_sector {d : Fin C.size} (hm : C.mark d = true)
    (hz : C.flip (C.rot d) ∈ W) {v : C.ThickDart W}
    (hv : (C.thicken h).Sector (thickEquiv h (.old d)) (thickEquiv h v)) :
    v = .post ⟨C.flip (C.rot d), hz⟩ := by
  obtain ⟨hd, hf, hW, hr, ht, -⟩ := marked_facts hseam h hm
  have hr' : C.kind (C.rot d) ≠ .glued := by rw [hr]; exact RegionKind.noConfusion
  refine (thickEquiv h).injective (hv.unique (sector_of_turn_turn ?_ ?_ ?_ ?_))
  · rw [thicken_mark]; exact hm
  · rw [thicken_mark]
    show C.mark (C.rot (C.next (C.flip (C.rot d)))) = true
    rw [next_flip, C.rot_rot_rot, hm]
  · rw [h.turn_thicken_old hs hd hW, thicken_mark, ht]
    show C.mark (C.rot d) = false
    rw [← C.mark_flip]
    exact h.mark_eq _ hz
  · rw [h.turn_thicken_old hs hd hW, ht, h.turn_thicken_old_mem hr' hz]

/-- The sector from an upright ends at the old corner of its side. -/
theorem eq_old_of_sector {x : {d // d ∈ W}} (hm : C.mark (C.rot (C.next x.1)) = true)
    (hx : ¬ C.IsPinchDart W x.1) (hn : ¬ C.IsPinchDart W (C.next x.1)) {v : C.ThickDart W}
    (hv : (C.thicken h).Sector (thickEquiv h (.post x)) (thickEquiv h v)) :
    v = .old (C.rot (C.next x.1)) := by
  refine (thickEquiv h).injective (hv.unique (sector_of_turn_turn ?_ ?_ ?_ ?_))
  · rw [thicken_mark]; exact hm
  · rw [thicken_mark]; exact hm
  · rw [h.turn_thicken_post hx hn, thicken_mark]
    rfl
  · rw [h.turn_thicken_post hx hn,
      h.turn_thicken_quad (show ¬ C.IsPinchDart W (h.after x).1 from hn)]
    rfl

include hs hseam in
/-- **Elsewhere** the corners round the tail of a mark are those of the complex. -/
theorem turn_pow_thicken_old {d : Fin C.size} (hm : C.mark d = true)
    (hz : C.flip (C.rot d) ∉ W) (n : ℕ) :
    ((C.thicken h).turn ^ n) (thickEquiv h (.old d)) = thickEquiv h (.old ((C.turn ^ n) d)) := by
  obtain ⟨hd, hf, hW, hr, ht, -⟩ := marked_facts hseam h hm
  obtain ⟨hkd, hkf⟩ := hseam d hm
  have hr' : C.kind (C.rot d) ≠ .glued := by rw [hr]; exact RegionKind.noConfusion
  have key : ∃ O : Set (Fin C.size), d ∈ O ∧
      ∀ e ∈ O, C.kind e ≠ .glued ∧ C.flip e ∉ W ∧ C.turn e ∈ O := by
    by_cases hg : C.kind (C.flip (C.rot d)) = .glued
    · set g := C.glue (C.flip (C.rot d)) with hgdef
      set a := C.next (C.flip (C.rot d)) with hadef
      have ha : C.rot a = d := by rw [hadef, next_flip, C.rot_rot_rot]
      have hak : C.kind a = .glued := by rw [hadef, next_apply, C.kind_next, hg]
      have hback : C.flip (C.rot (C.rot g)) = C.glue a := flip_rot_rot_glue hg
      have hkg : C.kind (C.rot g) = .lake := by
        rw [kind_rot, hgdef, hs _ hg, C.flip_flip, hr]
      have hkg₂ : C.kind (C.rot (C.rot g)) = .lake := by
        rw [← C.flip_flip (C.rot (C.rot g)), hback, hs _ hak, ← kind_rot, ha, hkd]
      have hfg : C.kind (C.flip (C.rot g)) ≠ .glued := by
        rw [← kind_rot, hkg₂]; exact RegionKind.noConfusion
      refine ⟨{d, C.rot d, C.rot g, C.rot (C.rot g)}, by simp, ?_⟩
      rintro e (rfl | rfl | rfl | rfl)
      · exact ⟨hd, hW, by simp [ht]⟩
      · exact ⟨hr', hz, by simp [hs.turn_eq_rot_glue hr' hg, hgdef]⟩
      · have hne : C.kind (C.rot g) ≠ .glued := by rw [hkg]; exact RegionKind.noConfusion
        exact ⟨hne, h.isUngluable.not_mem hfg, by simp [turn_eq_rot_of_ne_glued hne hfg]⟩
      · have hne : C.kind (C.rot (C.rot g)) ≠ .glued := by
          rw [hkg₂]; exact RegionKind.noConfusion
        refine ⟨hne, ?_, ?_⟩
        · rw [hback, h.isUngluable.glue_mem_iff]
          exact fun e => hz ((h.isUngluable.next_mem_iff _).1 e)
        · rw [hs.turn_eq_rot_glue hne (by rw [hback, C.kind_glue, hak]), hback, C.glue_glue, ha]
          simp
    · have hk₂ : C.kind (C.rot (C.rot d)) ≠ .glued := (kind_rot _).trans_ne hg
      have hf₂ : C.kind (C.flip (C.rot (C.rot d))) ≠ .glued := (kind_flip_rot_rot d).trans_ne hd
      refine ⟨{d, C.rot d, C.rot (C.rot d)}, by simp, ?_⟩
      rintro e (rfl | rfl | rfl)
      · exact ⟨hd, hW, by simp [ht]⟩
      · exact ⟨hr', hz, by simp [turn_eq_rot_of_ne_glued hr' hg]⟩
      · exact ⟨hk₂, h.isUngluable.not_mem hf₂,
          by simp [turn_eq_rot_of_ne_glued hk₂ hf₂, C.rot_rot_rot]⟩
  obtain ⟨O, hdO, hO⟩ := key
  have hmem : ∀ m, (C.turn ^ m) d ∈ O := fun m => by
    induction m with
    | zero => exact hdO
    | succ m ih => rw [pow_succ', Perm.mul_apply]; exact (hO _ ih).2.2
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, h.turn_thicken_old hs (hO _ (hmem n)).1 (hO _ (hmem n)).2.1,
      pow_succ', Perm.mul_apply]

include hs hseam in
/-- Elsewhere the sectors from a mark are those of the complex. -/
theorem exists_old_of_sector {d : Fin C.size} (hm : C.mark d = true)
    (hz : C.flip (C.rot d) ∉ W) {v : C.ThickDart W}
    (hv : (C.thicken h).Sector (thickEquiv h (.old d)) (thickEquiv h v)) :
    ∃ e, v = .old e ∧ C.Sector d e := by
  obtain ⟨-, h₂, n, hn, he, hgap⟩ := hv
  rw [h.turn_pow_thicken_old hs hseam hm hz] at he
  rw [← he, thicken_mark] at h₂
  refine ⟨(C.turn ^ n) d, ((thickEquiv h).injective he).symm, hm, h₂, n, hn, rfl,
    fun i hi hin => ?_⟩
  have := hgap i hi hin
  rwa [h.turn_pow_thicken_old hs hseam hm hz, thicken_mark] at this

include hs hseam in
/-- **Sectors of the thickened complex are sectors** of the old crossings. -/
theorem sector_lineDart {u v : C.ThickDart W}
    (hv : (C.thicken h).Sector (thickEquiv h u) (thickEquiv h v)) :
    C.Sector (lineDart u) (lineDart v) := by
  rcases h.exists_of_thickMark hseam ((thicken_mark h u).symm.trans hv.1) with
    ⟨d, rfl, hm⟩ | ⟨x, rfl, hm, hx, hn⟩
  · by_cases hz : C.flip (C.rot d) ∈ W
    · obtain rfl := h.eq_post_of_sector hs hseam hm hz hv
      exact sector_of_rot_mem hs hseam h hm hz
    · obtain ⟨e, rfl, he⟩ := h.exists_old_of_sector hs hseam hm hz hv
      exact he
  · obtain rfl := h.eq_old_of_sector hm hx hn hv
    have hg := h.isUngluable.kind _ x.2
    have hm' : C.mark (C.rot (C.glue x.1)) = true := (h.mark_corner _ x.2).symm.trans hm
    have := sector_of_rot_mem hs hseam h hm' (by
      rw [flip_rot_rot_glue hg]
      exact h.isUngluable.glue_mem _ (h.isUngluable.next_mem _ x.2))
    rwa [flip_rot_rot_glue hg, C.glue_glue] at this

include hs hseam in
/-- The retraction of a marked dart and of the other dart of its edge. -/
theorem slide_boundaryMate_lineDart {D : Fin (C.thicken h).size}
    (hD : (C.thicken h).mark D = true) :
    C.Slide (C.boundaryMate (lineDart ((thickEquiv h).symm D)))
      (C.faceCorner (C.turn (lineDart ((thickEquiv h).symm D))) *
        (h.thickCorner ((thickEquiv h).symm ((C.thicken h).turn D)))⁻¹ *
        h.thickCorner ((thickEquiv h).symm ((C.thicken h).boundaryMate D)) *
        (C.faceCorner (lineDart ((thickEquiv h).symm ((C.thicken h).boundaryMate D))))⁻¹)
      (lineDart ((thickEquiv h).symm ((C.thicken h).boundaryMate D)))
      (C.faceCorner (C.turn (lineDart ((thickEquiv h).symm ((C.thicken h).boundaryMate D)))) *
        (h.thickCorner ((thickEquiv h).symm
          ((C.thicken h).turn ((C.thicken h).boundaryMate D))))⁻¹ *
        h.thickCorner ((thickEquiv h).symm D) *
        (C.faceCorner (lineDart ((thickEquiv h).symm D)))⁻¹) := by
  obtain ⟨u, rfl⟩ := (thickEquiv h).surjective D
  rw [thicken_mark] at hD
  rcases h.exists_of_thickMark hseam hD with ⟨d, rfl, hm⟩ | ⟨x, rfl, hm, hx, hn⟩
  · obtain ⟨hd, hf, hW, -, ht, hb⟩ := marked_facts hseam h hm
    obtain ⟨hd₂, -, hW₂, -, ht₂, -⟩ := marked_facts hseam h ((C.mark_flip d).trans hm)
    rw [h.turn_thicken_old hs hd hW, h.boundaryMate_thicken_old hs hd hW, hb,
      h.turn_thicken_old hs hd₂ hW₂]
    simp only [symm_apply_apply, lineDart, thickCorner, ht, ht₂]
    convert Slide.refl (C := C) (C.flip d) using 1 <;> group
  · have hg := h.isUngluable.kind _ x.2
    have hm' : C.mark (C.rot (C.glue x.1)) = true := (h.mark_corner _ x.2).symm.trans hm
    have hz : C.flip (C.rot (C.rot (C.glue x.1))) = C.glue (C.next x.1) := flip_rot_rot_glue hg
    have hz' : C.flip (C.rot (C.rot (C.next x.1))) = x.1 := flip_rot_rot_next _
    obtain ⟨-, -, -, -, -, hb⟩ := marked_facts hseam h hm'
    have s₁ : C.Sector (C.rot (C.glue x.1)) (C.rot (C.next x.1)) := by
      have := sector_of_rot_mem hs hseam h hm' (hz ▸ h.isUngluable.glue_mem _
        (h.isUngluable.next_mem _ x.2))
      rwa [hz, C.glue_glue] at this
    have s₂ : C.Sector (C.rot (C.next x.1)) (C.rot (C.glue x.1)) := by
      have := sector_of_rot_mem hs hseam h hm (hz'.symm ▸ x.2)
      rwa [hz'] at this
    have hne : C.rot (C.next x.1) ≠ C.rot (C.glue x.1) := fun e =>
      C.glue_not_sameCycle x.1 hg
        (C.rot.injective e ▸ (Perm.SameCycle.refl C.next x.1).apply_right)
    have hn' : ¬ C.IsPinchDart W (C.next (h.glued (h.after x)).1) := by
      rw [← h.coe_after, h.after_glued_after]
      exact h.not_pinch_glue hx
    rw [h.turn_thicken_post hx hn, h.boundaryMate_thicken_post hx hn,
      h.turn_thicken_post (h.not_pinch_glue hn) hn']
    simp only [symm_apply_apply, thickCorner, h.glued_glued, h.after_glued_after,
      lineDart, coe_glued, coe_after, C.glue_glue]
    convert (Slide.vertex s₂ s₁ hne).symm using 1 <;> group

include hc hs hseam in
/-- **Sliding** in the thickened complex is sliding the old crossings. -/
theorem slide_of_thicken {D D' : Fin (C.thicken h).size} {a b : (C.thicken h).FacePi}
    (hsl : (C.thicken h).Slide D a D' b) :
    (C.thicken h).mark D' = (C.thicken h).mark D ∧ ((C.thicken h).mark D = true →
      C.Slide (lineDart ((thickEquiv h).symm D))
        (C.faceCorner (lineDart ((thickEquiv h).symm D)) *
          (h.thickCorner ((thickEquiv h).symm D))⁻¹ * (h.thickRetract hc hs).hom a *
          h.thickCorner ((thickEquiv h).symm D') *
          (C.faceCorner (lineDart ((thickEquiv h).symm D')))⁻¹)
        (lineDart ((thickEquiv h).symm D'))
        (C.faceCorner (C.turn (lineDart ((thickEquiv h).symm D'))) *
          (h.thickCorner ((thickEquiv h).symm ((C.thicken h).turn D')))⁻¹ *
          (h.thickRetract hc hs).hom b *
          h.thickCorner ((thickEquiv h).symm ((C.thicken h).turn D)) *
          (C.faceCorner (C.turn (lineDart ((thickEquiv h).symm D))))⁻¹)) := by
  induction hsl with
  | refl d =>
    refine ⟨rfl, fun _ => ?_⟩
    rw [map_one]
    convert Slide.refl (C := C) (lineDart ((thickEquiv h).symm d)) using 1 <;> group
  | @vertex D x hDx hxD hne =>
    refine ⟨by rw [mark_boundaryMate, hDx.1, hDx.2.1], fun _ => ?_⟩
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective D
    obtain ⟨v, rfl⟩ := (thickEquiv h).surjective x
    have hu := (thicken_mark h u).symm.trans hDx.1
    have hCs := h.sector_lineDart hs hseam hDx
    have hCs' := h.sector_lineDart hs hseam hxD
    rw [map_mul, map_mul, map_inv, map_inv]
    simp only [h.thickRetract_hom, symm_apply_apply]
    rcases h.exists_of_thickMark hseam ((thicken_mark h v).symm.trans hDx.2.1) with
      ⟨e, rfl, he⟩ | ⟨z, rfl, hz, hzx, hzn⟩
    · obtain ⟨hd, -, hW, -, ht, hb⟩ := marked_facts hseam h he
      obtain ⟨hd₂, -, hW₂, -, ht₂, -⟩ := marked_facts hseam h ((C.mark_flip e).trans he)
      have hne' : lineDart u ≠ e := by
        intro e'
        rcases h.exists_of_thickMark hseam hu with ⟨d, rfl, -⟩ | ⟨y, rfl, hy, hyx, hyn⟩
        · exact hne (by rw [show d = e from e'])
        · have := ThickDart.old.inj (h.eq_old_of_sector hy hyx hyn hDx)
          exact C.glue_not_sameCycle y.1 (h.isUngluable.kind _ y.2)
            (C.rot.injective (this.symm.trans e'.symm) ▸
              (Perm.SameCycle.refl C.next y.1).apply_right)
      rw [h.turn_thicken_old hs hd hW, h.boundaryMate_thicken_old hs hd hW, hb,
        h.turn_thicken_old hs hd₂ hW₂]
      simp only [symm_apply_apply, thickCorner, ht₂, lineDart]
      convert Slide.vertex hCs hCs' hne' using 1 <;>
        simp only [lineDart, hb, ht] <;> group
    · obtain rfl := h.eq_old_of_sector hz hzx hzn hxD
      obtain ⟨hd, -, hW, -, ht, -⟩ := marked_facts hseam h hz
      have hn' : ¬ C.IsPinchDart W (C.next (h.glued (h.after z)).1) := by
        rw [← h.coe_after, h.after_glued_after]
        exact h.not_pinch_glue hzx
      rw [h.turn_thicken_old hs hd hW, h.boundaryMate_thicken_post hzx hzn,
        h.turn_thicken_post hzx hzn, h.turn_thicken_post (h.not_pinch_glue hzn) hn']
      simp only [symm_apply_apply, thickCorner, h.glued_glued, h.after_glued_after,
        lineDart, coe_glued, coe_after, C.glue_glue, ht]
      convert Slide.refl (C := C) (C.rot (C.next z.1)) using 1 <;> group
  | @reverse d d' a b _ ih =>
    refine ⟨by rw [mark_boundaryMate, mark_boundaryMate, ih.1], fun hm => ?_⟩
    rw [mark_boundaryMate] at hm
    have hrev := ((h.slide_boundaryMate_lineDart hs hseam hm).symm.trans (ih.2 hm).reverse).trans
      (h.slide_boundaryMate_lineDart hs hseam (ih.1.trans hm))
    rw [map_inv, map_inv]
    convert hrev using 1 <;> group
  | @symm d d' a b _ ih =>
    refine ⟨ih.1.symm, fun hm => ?_⟩
    have hsym := (ih.2 (ih.1 ▸ hm)).symm
    rw [map_inv, map_inv]
    convert hsym using 1 <;> group
  | @trans d d' d'' a b a' b' _ _ ih ih' =>
    refine ⟨ih'.1.trans ih.1, fun hm => ?_⟩
    have ht := (ih.2 hm).trans (ih'.2 (ih.1.trans hm))
    rw [map_mul, map_mul]
    convert ht using 1 <;> group

include hc hs hseam in
/-- Sliding from an old crossing to an old one. -/
theorem slide_old {d e : Fin C.size} {a b : (C.thicken h).FacePi}
    (hsl : (C.thicken h).Slide (thickEquiv h (.old d)) a (thickEquiv h (.old e)) b)
    (hm : C.mark d = true) :
    C.Slide d ((h.thickRetract hc hs).hom a) e ((h.thickRetract hc hs).hom b) := by
  obtain ⟨hmark, hslide⟩ := h.slide_of_thicken hc hs hseam hsl
  have hme : C.mark e = true := by
    rw [thicken_mark, thicken_mark] at hmark
    exact hmark.trans hm
  have := hslide ((thicken_mark h _).trans hm)
  obtain ⟨hd, -, hW, -, ht, -⟩ := marked_facts hseam h hm
  obtain ⟨hd₂, -, hW₂, -, ht₂, -⟩ := marked_facts hseam h hme
  rw [h.turn_thicken_old hs hd hW, h.turn_thicken_old hs hd₂ hW₂] at this
  simp only [symm_apply_apply, thickCorner, lineDart] at this
  convert this using 1 <;> group

/-- **The marks crossed by a walk that follows** are crossings that it follows. -/
theorem exists_split_thickWalk
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    {l : List (Fin C.size)} {S T : List (Fin (C.thicken h).size)}
    {D : Fin (C.thicken h).size} (he : h.thickWalk l = S ++ D :: T)
    (hD : (C.thicken h).mark D = true) :
    ∃ s d t, l = s ++ d :: t ∧ S = h.thickWalk s ∧ D = thickEquiv h (.old d) ∧
      C.mark d = true ∧ T = h.thickWalk t := by
  induction l generalizing S with
  | nil => simp at he
  | cons a l ih =>
    rw [thickWalk_cons, thickCrossing, List.cons_append] at he
    rcases S with _ | ⟨x, S⟩
    · obtain ⟨rfl, hT⟩ := List.cons_eq_cons.1 he
      rw [thicken_mark] at hD
      rw [dif_neg (h.isUngluable.not_mem (by rw [(hseam a hD).2]; exact RegionKind.noConfusion)),
        List.nil_append] at hT
      exact ⟨[], a, l, rfl, rfl, rfl, hD, hT.symm⟩
    · obtain ⟨rfl, hT⟩ := List.cons_eq_cons.1 he
      by_cases hW : C.flip a ∈ W
      · rw [dif_pos hW, List.singleton_append] at hT
        change _ = S ++ D :: T at hT
        rcases S with _ | ⟨y, S⟩
        · obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hT
          rw [thicken_mark] at hD
          cases hD
        · rw [List.cons_append, List.cons_eq_cons] at hT
          obtain ⟨rfl, hT⟩ := hT
          obtain ⟨s, d, t, rfl, rfl, hd, hm, ht⟩ := ih hT
          exact ⟨a :: s, d, t, rfl, by simp [thickCrossing, hW], hd, hm, ht⟩
      · rw [dif_neg hW, List.nil_append] at hT
        obtain ⟨s, d, t, rfl, rfl, hd, hm, ht⟩ := ih hT
        exact ⟨a :: s, d, t, rfl, by simp [thickCrossing, hW], hd, hm, ht⟩

/-- Two walks one after the other. -/
theorem thickWalk_append (l m : List (Fin C.size)) :
    h.thickWalk (l ++ m) = h.thickWalk l ++ h.thickWalk m :=
  List.flatMap_append

/-- A walk begun at a mark follows the walk begun there. -/
theorem exists_rotate_thickWalk
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    {l : List (Fin C.size)} {n : ℕ} {D : Fin (C.thicken h).size}
    {R : List (Fin (C.thicken h).size)} (he : (h.thickWalk l).rotate n = D :: R)
    (hD : (C.thicken h).mark D = true) :
    ∃ m d r, l.rotate m = d :: r ∧ D = thickEquiv h (.old d) ∧ C.mark d = true ∧
      R = h.thickWalk r := by
  obtain ⟨L₁, L₂, hL, rfl⟩ := exists_of_rotate he
  obtain ⟨s, d, t, rfl, rfl, rfl, hm, rfl⟩ := h.exists_split_thickWalk hseam hL hD
  exact ⟨s.length, d, t ++ s, by simp [List.rotate_append_length_eq], rfl, hm,
    (h.thickWalk_append t s).symm⟩

/-- Without marks after, without marks before. -/
theorem mark_eq_false_of_thickWalk {l : List (Fin C.size)}
    (hl : ∀ u ∈ h.thickWalk l, (C.thicken h).mark u = false) : ∀ d ∈ l, C.mark d = false :=
  fun d hd => (thicken_mark h (.old d)).symm.trans
    (hl _ (List.mem_flatMap.2 ⟨d, hd, List.mem_cons_self⟩))

include hs hseam in
/-- Three marks that follow one another round a vertex are old. -/
theorem exists_old_of_sectors {x : Fin 3 → Fin (C.thicken h).size} (hx : Function.Injective x)
    {σ : Fin 3 → Fin 3} (hσ : ∀ i, σ (σ i) ≠ i)
    (hsec : ∀ i, (C.thicken h).Sector (x i) (x (σ i))) :
    ∃ f : Fin 3 → Fin C.size, (∀ i, x i = thickEquiv h (.old (f i))) ∧
      Function.Injective f ∧ (∀ i, C.mark (f i) = true) ∧ ∀ i, C.Sector (f i) (f (σ i)) := by
  have key : ∀ i, ∃ e, x i = thickEquiv h (.old e) := fun i => by
    obtain ⟨u, hu⟩ := (thickEquiv h).surjective (x i)
    obtain ⟨v, hv⟩ := (thickEquiv h).surjective (x (σ i))
    obtain ⟨w, hw⟩ := (thickEquiv h).surjective (x (σ (σ i)))
    have h₁ := hsec i
    have h₂ := hsec (σ i)
    rw [← hu, ← hv] at h₁
    rw [← hv, ← hw] at h₂
    rcases h.exists_of_thickMark hseam ((thicken_mark h u).symm.trans h₁.1) with
      ⟨d, rfl, -⟩ | ⟨z, rfl, hz, hzx, hzn⟩
    · exact ⟨d, hu.symm⟩
    · obtain rfl := h.eq_old_of_sector hz hzx hzn h₁
      have hz' := flip_rot_rot_next z.1
      obtain rfl := h.eq_post_of_sector hs hseam hz (hz'.symm ▸ z.2) h₂
      refine absurd (hx ?_) (hσ i)
      rw [← hw, ← hu]
      exact congrArg (fun y => thickEquiv h (.post y)) (Subtype.ext hz')
  choose f hf using key
  refine ⟨f, hf, fun i j e => hx (by rw [hf, hf, e]), fun i => ?_, fun i => ?_⟩
  · have := (hsec i).1
    rwa [hf, thicken_mark] at this
  · have := hsec i
    rw [hf, hf] at this
    exact h.sector_lineDart hs hseam this

include hc hs hseam in
/-- **A trivial walk that follows a walk comes from a trivial walk.** -/
theorem isTrivialWalk_of_thickWalk {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d = .lake)
    (ht : (C.thicken h).IsTrivialWalk (h.thickWalk l)) : C.IsTrivialWalk l := by
  cases ht with
  | null hm hv =>
    exact .null (h.mark_eq_false_of_thickWalk hm)
      (by rw [← h.hom_faceValue_thickWalk hc hs hl, hv, map_one])
  | @line n D x S T a b he hD hx hst hsl hb ha =>
    obtain ⟨m, d, r, hr, rfl, hdm, hR⟩ := h.exists_rotate_thickWalk hseam he hD
    obtain ⟨s, f, t, rfl, rfl, hfx, hfm, rfl⟩ :=
      h.exists_split_thickWalk hseam hR.symm (by rw [mark_boundaryMate]; exact hx)
    rw [List.forall_mem_append] at hst
    have hmem : ∀ e ∈ s ++ t, C.kind e = .lake := fun e he' =>
      hl e ((List.mem_rotate (n := m)).1 (by
      rw [hr]; simp only [List.mem_cons, List.mem_append] at he' ⊢; tauto))
    rw [List.forall_mem_append] at hmem
    obtain ⟨hk, -, hW, -, -, hb'⟩ := marked_facts hseam h hfm
    have hxe : x = thickEquiv h (.old (C.flip f)) := by
      rw [← boundaryMate_boundaryMate x, hfx, h.boundaryMate_thicken_old hs hk hW, hb']
    subst hxe
    refine .line m (x := C.flip f) (s := s) (t := t) ?_ hdm ((C.mark_flip f).trans hfm)
      (List.forall_mem_append.2
        ⟨h.mark_eq_false_of_thickWalk hst.1, h.mark_eq_false_of_thickWalk hst.2⟩)
      (h.slide_old hc hs hseam hsl hdm) ?_ ?_
    · rw [hr, ← hb', boundaryMate_boundaryMate]
      rfl
    · rw [← h.hom_faceValue_thickWalk hc hs hmem.1, ← map_mul, hb, map_one]
    · rw [← h.hom_faceValue_thickWalk hc hs hmem.2, ← map_mul, ha, map_one]
  | tripod n D x S a b he hD hS hinj hsec =>
    simp only [List.cons_append, List.append_assoc] at he
    obtain ⟨m, d₀, r, hr, h₀, hm₀, hR⟩ := h.exists_rotate_thickWalk hseam he (hD 0)
    obtain ⟨s₀, d₁, r', rfl, hS₀, h₁, hm₁, hR'⟩ :=
      h.exists_split_thickWalk hseam hR.symm (hD 1)
    obtain ⟨s₁, d₂, s₂, rfl, hS₁, h₂, hm₂, hS₂⟩ :=
      h.exists_split_thickWalk hseam hR'.symm (hD 2)
    let e : Fin 3 → Fin C.size := ![d₀, d₁, d₂]
    let s : Fin 3 → List (Fin C.size) := ![s₀, s₁, s₂]
    have hDe : ∀ i, D i = thickEquiv h (.old (e i)) := fun i => by
      fin_cases i <;> assumption
    have hSs : ∀ i, S i = h.thickWalk (s i) := fun i => by fin_cases i <;> assumption
    have hem : ∀ i, C.mark (e i) = true := fun i => by fin_cases i <;> assumption
    have hsk : ∀ i, ∀ u ∈ s i, C.kind u = .lake := by
      intro i
      fin_cases i <;> intro u hu <;> refine hl u ((List.mem_rotate (n := m)).1 (hr.symm ▸ ?_)) <;>
        simp [s] at hu <;> simp [hu]
    have hrot : l.rotate m = e 0 :: s 0 ++ e 1 :: s 1 ++ e 2 :: s 2 := by
      rw [hr]
      simp [e, s]
    have hsm : ∀ i, ∀ u ∈ s i, C.mark u = false := fun i =>
      h.mark_eq_false_of_thickWalk (hSs i ▸ hS i)
    have hval : ∀ i (u v : C.ThickDart W),
        b i * (C.thicken h).faceValue (S i) * a (i + 1) =
          (C.thicken h).faceCorner (thickEquiv h u) *
            ((C.thicken h).faceCorner (thickEquiv h v))⁻¹ →
        (h.thickRetract hc hs).hom (b i) * C.faceValue (s i) *
            (h.thickRetract hc hs).hom (a (i + 1)) =
          h.thickCorner u * (h.thickCorner v)⁻¹ := fun i u v e' => by
      rw [← h.hom_faceValue_thickWalk hc hs (hsk i), ← hSs i, ← map_mul, ← map_mul, e', map_mul,
        map_inv, h.thickRetract_hom, h.thickRetract_hom, symm_apply_apply, symm_apply_apply]
    rcases hsec with hsec | hsec
    · obtain ⟨f, hf, hfi, hfm, hfs⟩ := h.exists_old_of_sectors hs hseam hinj (σ := fun i => i + 1)
        (fun i => by fin_cases i <;> decide) fun i => (hsec i).1
      refine .tripod m e f s (fun i => (h.thickRetract hc hs).hom (a i))
        (fun i => (h.thickRetract hc hs).hom (b i)) hrot hem hsm hfi
        (Or.inl fun i => ⟨hfs i, ?_, ?_⟩)
      · exact h.slide_old hc hs hseam (hDe i ▸ hf i ▸ (hsec i).2.1) (hem i)
      · obtain ⟨hd, -, hW, -, -, -⟩ := marked_facts hseam h (hfm i)
        have := (hsec i).2.2
        rw [hf i, hf (i + 1), h.turn_thicken_old hs hd hW] at this
        exact hval i _ _ this
    · obtain ⟨f, hf, hfi, hfm, hfs⟩ := h.exists_old_of_sectors hs hseam hinj (σ := fun i => i - 1)
        (fun i => by fin_cases i <;> decide) fun i => by simpa using (hsec (i - 1)).1
      refine .tripod m e f s (fun i => (h.thickRetract hc hs).hom (a i))
        (fun i => (h.thickRetract hc hs).hom (b i)) hrot hem hsm hfi
        (Or.inr fun i => ⟨by simpa using hfs (i + 1), ?_, ?_⟩)
      · obtain ⟨hd, -, hW, -, -, hb'⟩ := marked_facts hseam h (hfm i)
        have := (hsec i).2.1
        rw [hDe i, hf i, h.boundaryMate_thicken_old hs hd hW] at this
        exact h.slide_old hc hs hseam this (hem i)
      · obtain ⟨hd, -, hW, -, -, -⟩ := marked_facts hseam h (hfm (i + 1))
        have := (hsec i).2.2
        rw [hf i, hf (i + 1), h.turn_thicken_old hs hd hW] at this
        exact hval i _ _ this

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex
