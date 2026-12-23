/-
Contractions of parts of a complex and useful complexes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Forms

/-!
# Contractions

A contraction of a complex to another one takes the edges of lakes either to such edges or to
points, the latter unmarked and null in the other complex, and it has a lift of the marked edges
that keeps the sectors, with a potential by which the values in the faces come back.  A walk then
goes to a walk with equally many marks and the corresponding value, and if that one is trivial, so
was the first.

## Main definitions

* `PatternedComplex.Contraction`.

## Main results

* `PatternedComplex.Contraction.isPiUseful`: a complex that contracts to a useful one is useful.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C C' : PatternedComplex)

/-- A map of the lakes of `C` to those of `C'` that shrinks some unmarked edges to points. -/
structure Contraction where
  /-- Whether the edge of a dart goes to an edge. -/
  keep : Fin C.size → Bool
  /-- The dart to which a kept dart goes. -/
  image : Fin C.size → Fin C'.size
  /-- A dart of the region to which the region of a dart goes. -/
  place : Fin C.size → Fin C'.size
  /-- A dart over a marked dart, with the same vertex at its tail. -/
  lift : Fin C'.size → Fin C.size
  /-- The potential of a region. -/
  potential : Fin C.size → C.FacePi
  /-- The values of the faces back. -/
  back : C'.FaceCochain C.FacePi
  /-- The values of the complex. -/
  cochain : C.Cochain C'.Pi
  /-- A region goes into one region. -/
  place_next : ∀ d, C.kind d = .lake → C'.SameRegion (place d) (place (C.next d))
  /-- Across an edge that shrinks one stays in a region. -/
  place_mate : ∀ d, C.kind d = .lake → keep d = false →
    C'.SameRegion (place d) (place (C.boundaryMate d))
  /-- A kept dart goes into the region of its own. -/
  place_image : ∀ d, C.kind d = .lake → keep d = true → C'.SameRegion (place d) (image d)
  /-- Kept darts go to lakes. -/
  kind_image : ∀ d, C.kind d = .lake → keep d = true → C'.kind (image d) = .lake
  /-- The other dart of a kept edge goes to the other dart. -/
  image_mate : ∀ d, C.kind d = .lake → keep d = true →
    keep (C.boundaryMate d) = true ∧ image (C.boundaryMate d) = C'.boundaryMate (image d)
  /-- Marks are kept. -/
  mark_image : ∀ d, C.kind d = .lake → keep d = true → C'.mark (image d) = C.mark d
  /-- Marked edges do not shrink. -/
  mark_eq_false : ∀ d, C.kind d = .lake → keep d = false → C.mark d = false
  /-- The values of crossings agree. -/
  crossing_cochain : ∀ d, C.kind d = .lake → C.crossing cochain.corner d =
    bif keep d then C'.crossing C'.piCochain.corner (image d) else 1
  /-- A region has one potential. -/
  potential_next : ∀ d, C.kind d = .lake → potential (C.next d) = potential d
  /-- The values of unmarked crossings come back. -/
  crossing_back : ∀ d, C.kind d = .lake → C.mark d = false →
    potential d * C.crossing C.faceCorner d * (potential (C.boundaryMate d))⁻¹ =
      bif keep d then C'.crossing back.corner (image d) else 1
  /-- The lifts of marked darts. -/
  lift_spec : ∀ e, C'.mark e = true → C'.kind e = .lake →
    C.kind (lift e) = .lake ∧ keep (lift e) = true ∧ image (lift e) = e
  /-- Along its line a marked dart slides to the lift. -/
  slide_lift : ∀ d, C.kind d = .lake → C.mark d = true → C.Slide d
    ((potential d)⁻¹ * potential (lift (image d))) (lift (image d))
    ((potential (C.boundaryMate (lift (image d))))⁻¹ * potential (C.boundaryMate d))
  /-- Sectors lift. -/
  sector_lift : ∀ e f, C'.kind e = .lake → C'.Sector e f → C.Sector (lift e) (lift f)
  /-- The potentials at a lift come back. -/
  corner_lift : ∀ e, C'.mark e = true → C'.kind e = .lake →
    potential (lift e) * C.faceCorner (lift e) = back.corner e ∧
      potential (C.turn (lift e)) * C.faceCorner (C.turn (lift e)) = back.corner (C'.turn e)

variable {C C'}

/-- The other dart of a marked lake is a lake. -/
theorem kind_boundaryMate_of_mark {d : Fin C.size} (hm : C.mark d = true)
    (hk : C.kind d = .lake) : C.kind (C.boundaryMate d) = .lake := by
  have h₁ := kind_boundaryMate_ne (d := d) (by rw [hk]; exact RegionKind.noConfusion)
  have h₂ := C.kind_ne_cap_of_mark _ ((C.mark_boundaryMate d).trans hm)
  cases h : C.kind (C.boundaryMate d) with
  | glued => exact absurd h h₁
  | cap => exact absurd h h₂
  | lake => rfl

/-- Being a marked lake passes to the other dart of an edge, and back. -/
theorem mark_lake_boundaryMate_iff (d : Fin C.size) :
    (C.mark (C.boundaryMate d) = true ∧ C.kind (C.boundaryMate d) = .lake) ↔
      (C.mark d = true ∧ C.kind d = .lake) := by
  have key : ∀ x, C.mark x = true ∧ C.kind x = .lake →
      C.mark (C.boundaryMate x) = true ∧ C.kind (C.boundaryMate x) = .lake := fun x hx =>
    ⟨(C.mark_boundaryMate x).trans hx.1, kind_boundaryMate_of_mark hx.1 hx.2⟩
  refine ⟨fun h => ?_, key d⟩
  have := key _ h
  rwa [boundaryMate_boundaryMate] at this

/-- A sector from a marked lake ends at one. -/
theorem Sector.mark_lake {d x : Fin C.size} (h : C.Sector d x) (hk : C.kind d = .lake) :
    C.mark x = true ∧ C.kind x = .lake := by
  refine ⟨h.2.1, ?_⟩
  have h₁ := h.kind_ne_iff.2 (by rw [hk]; exact RegionKind.noConfusion)
  have h₂ := C.kind_ne_cap_of_mark x h.2.1
  cases h' : C.kind x with
  | glued => exact absurd h' h₁
  | cap => exact absurd h' h₂
  | lake => rfl

namespace Contraction

variable (K : C.Contraction C')

/-- The walk of the kept crossings. -/
def mapWalk (l : List (Fin C.size)) : List (Fin C'.size) :=
  (l.filter K.keep).map K.image

/-- Walks are mapped piece by piece. -/
theorem mapWalk_append (l m : List (Fin C.size)) :
    K.mapWalk (l ++ m) = K.mapWalk l ++ K.mapWalk m := by
  simp [mapWalk]

/-- A mark in the image is the image of a mark. -/
theorem exists_of_mapWalk {l : List (Fin C.size)} {A B : List (Fin C'.size)} {e : Fin C'.size}
    (h : K.mapWalk l = A ++ e :: B) :
    ∃ p d q, l = p ++ d :: q ∧ K.keep d = true ∧ K.image d = e ∧ K.mapWalk p = A ∧
      K.mapWalk q = B := by
  obtain ⟨u, v, huv, hu, hv⟩ := List.map_eq_append_iff.1 h
  obtain ⟨d, v, rfl, hd, hv⟩ := List.map_eq_cons_iff.1 hv
  obtain ⟨p, r, rfl, hp, hr⟩ := List.filter_eq_append_iff.1 huv
  obtain ⟨p₂, q, rfl, hp₂, hkd, hq⟩ := List.filter_eq_cons_iff.1 hr
  refine ⟨p ++ p₂, d, q, by simp, hkd, hd, ?_, ?_⟩
  · have : p₂.filter K.keep = [] := List.filter_eq_nil_iff.2 hp₂
    rw [mapWalk, List.filter_append, hp, this, List.append_nil, hu]
  · rw [mapWalk, hq, hv]

/-- A rotation of the image is the image of a rotation. -/
theorem exists_rotate_of_mapWalk {l : List (Fin C.size)} {n : ℕ} {e : Fin C'.size}
    {R : List (Fin C'.size)} (h : (K.mapWalk l).rotate n = e :: R) :
    ∃ m d r, l.rotate m = d :: r ∧ K.keep d = true ∧ K.image d = e ∧ K.mapWalk r = R := by
  obtain ⟨A, B, hl, hR⟩ := exists_of_rotate h
  obtain ⟨p, d, q, rfl, hkd, hd, hp, hq⟩ := K.exists_of_mapWalk hl
  exact ⟨p.length, d, q ++ p, by rw [List.rotate_append_length_eq]; rfl, hkd, hd,
    by rw [mapWalk_append, hp, hq, hR]⟩

/-- A region of lakes goes into one region. -/
theorem place_sameRegion {x y : Fin C.size} (hx : C.kind x = .lake) (h : C.SameRegion x y) :
    C'.SameRegion (K.place x) (K.place y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih ⟨n, by simp⟩).trans
      (K.place_next _ ((C.kind_eq_of_sameRegion ⟨n, by simp⟩).trans hx))

/-- A region of lakes has one potential. -/
theorem potential_sameRegion {x y : Fin C.size} (hx : C.kind x = .lake) (h : C.SameRegion x y) :
    K.potential x = K.potential y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih ⟨n, by simp⟩]
    exact (K.potential_next _ ((C.kind_eq_of_sameRegion ⟨n, by simp⟩).trans hx)).symm

/-- A path in lakes to a lake begins in a lake. -/
theorem kind_of_isPath {x y : Fin C.size} {l : List (Fin C.size)} (h : C.IsPath x l y)
    (hl : ∀ d ∈ l, C.kind d = .lake) (hy : C.kind y = .lake) : C.kind x = .lake := by
  cases l with
  | nil => exact (C.kind_eq_of_sameRegion h).symm.trans hy
  | cons d l => exact (C.kind_eq_of_sameRegion h.1).symm.trans (hl d List.mem_cons_self)

/-- Paths go to paths. -/
theorem isPath_mapWalk {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : ∀ d ∈ l, C.kind d = .lake) (hy : C.kind y = .lake) (h : C.IsPath x l y) :
    C'.IsPath (K.place x) (K.mapWalk l) (K.place y) := by
  induction l generalizing x with
  | nil => exact K.place_sameRegion ((C.kind_eq_of_sameRegion h).symm.trans hy) h
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have hx : C.kind x = .lake := (C.kind_eq_of_sameRegion h.1).symm.trans hl.1
    have hm := kind_of_isPath h.2 hl.2 hy
    have ih := ih hl.2 h.2
    have hd := K.place_sameRegion hx h.1
    cases hk : K.keep d
    · simp only [mapWalk, List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
      exact IsPath.congr_left (hd.trans (K.place_mate d hl.1 hk)) ih
    · simp only [mapWalk, List.filter_cons, hk, ↓reduceIte, List.map_cons]
      refine ⟨hd.trans (K.place_image d hl.1 hk), IsPath.congr_left ?_ ih⟩
      obtain ⟨hk', he⟩ := K.image_mate d hl.1 hk
      exact he ▸ (K.place_image _ hm hk').symm

/-- Walks go to walks. -/
theorem isWalk_mapWalk {l : List (Fin C.size)} (hl : C.IsWalk l) : C'.IsWalk (K.mapWalk l) := by
  obtain ⟨hk, h⟩ := isWalk_iff.1 hl
  refine isWalk_iff.2 ⟨fun e he => ?_, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    obtain ⟨hd, hkd⟩ := List.mem_filter.1 hd
    exact K.kind_image d (hk d hd) hkd
  · rcases h with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    cases l with
    | nil => exact Or.inl rfl
    | cons d l =>
      exact Or.inr ⟨_, K.isPath_mapWalk hk
        ((C.kind_eq_of_sameRegion hx.1).symm.trans (hk d List.mem_cons_self)) hx⟩

/-- The image crosses as many marks. -/
theorem countP_mapWalk {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d = .lake) :
    (K.mapWalk l).countP C'.mark = l.countP C.mark := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    cases hk : K.keep d
    · simp [mapWalk, hk, K.mark_eq_false d hl.1 hk, ← ih hl.2]
    · simp [mapWalk, hk, List.countP_cons, K.mark_image d hl.1 hk, ← ih hl.2]

/-- The image of an unmarked segment is unmarked, and conversely. -/
theorem forall_mark_iff {s : List (Fin C.size)} (hs : ∀ d ∈ s, C.kind d = .lake) :
    (∀ e ∈ K.mapWalk s, C'.mark e = false) ↔ ∀ d ∈ s, C.mark d = false := by
  have h := K.countP_mapWalk hs
  have h₁ : (K.mapWalk s).countP C'.mark = 0 ↔ ∀ e ∈ K.mapWalk s, C'.mark e = false := by
    simp [List.countP_eq_zero]
  have h₂ : s.countP C.mark = 0 ↔ ∀ d ∈ s, C.mark d = false := by simp [List.countP_eq_zero]
  rw [← h₁, ← h₂, h]

/-- The value of the image is the image of the value. -/
theorem piValue_mapWalk {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d = .lake) :
    C'.piValue (K.mapWalk l) = K.cochain.hom (C.piValue l) := by
  rw [piValue, piValue, Cochain.hom_walkValue]
  induction l with
  | nil => simp [mapWalk]
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [walkValue_cons, K.crossing_cochain d hl.1, ← ih hl.2]
    cases hk : K.keep d <;> simp [mapWalk, hk]

/-- The value in the faces of an unmarked segment comes back from that of its image. -/
theorem faceValue_segment {x y : Fin C.size} {s : List (Fin C.size)}
    (hs : ∀ d ∈ s, C.kind d = .lake) (hy : C.kind y = .lake) (hm : ∀ d ∈ s, C.mark d = false)
    (h : C.IsPath x s y) :
    C.faceValue s =
      (K.potential x)⁻¹ * K.back.hom (C'.faceValue (K.mapWalk s)) * K.potential y := by
  induction s generalizing x with
  | nil =>
    simp [mapWalk, K.potential_sameRegion ((C.kind_eq_of_sameRegion h).symm.trans hy) h]
  | cons d s ih =>
    rw [List.forall_mem_cons] at hs hm
    have hd := K.crossing_back d hs.1 hm.1
    have hx : K.potential x = K.potential d :=
      K.potential_sameRegion ((C.kind_eq_of_sameRegion h.1).symm.trans hs.1) h.1
    rw [faceValue_cons, ih hs.2 hm.2 h.2, hx]
    have hc : C.faceValue [d] = C.crossing C.faceCorner d := by
      rw [faceValue, walkValue_cons, walkValue_nil, mul_one]; rfl
    rw [hc]
    cases hk : K.keep d <;> rw [hk] at hd <;> simp only [cond_false, cond_true] at hd
    · have hc : C.crossing C.faceCorner d =
          (K.potential d)⁻¹ * K.potential (C.boundaryMate d) := by
        rw [← eq_of_mul_inv_eq_one hd]
        group
      simp only [mapWalk, List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
      rw [hc]
      group
    · simp only [mapWalk, List.filter_cons, hk, ↓reduceIte, List.map_cons, faceValue,
        walkValue_cons, map_mul, map_crossing, FaceCochain.hom_corner, ← hd]
      group

/-- Slides lift. -/
theorem slide_of_slide {d x : Fin C'.size} {a b : C'.FacePi} (h : C'.Slide d a x b) :
    ((C'.mark d = true ∧ C'.kind d = .lake) ↔ (C'.mark x = true ∧ C'.kind x = .lake)) ∧
      (C'.mark d = true → C'.kind d = .lake → C.Slide (K.lift d)
        ((K.potential (K.lift d))⁻¹ * K.back.hom a * K.potential (K.lift x)) (K.lift x)
        ((K.potential (C.boundaryMate (K.lift x)))⁻¹ * K.back.hom b *
          K.potential (C.boundaryMate (K.lift d)))) := by
  have hmate : ∀ e, C'.mark e = true → C'.kind e = .lake →
      C.Slide (C.boundaryMate (K.lift e))
        ((K.potential (C.boundaryMate (K.lift e)))⁻¹ * K.potential (K.lift (C'.boundaryMate e)))
        (K.lift (C'.boundaryMate e))
        ((K.potential (C.boundaryMate (K.lift (C'.boundaryMate e))))⁻¹ *
          K.potential (K.lift e)) := by
    intro e hm hk
    obtain ⟨hlk, hkeep, him⟩ := K.lift_spec e hm hk
    have hlm : C.mark (K.lift e) = true := by rw [← K.mark_image _ hlk hkeep, him, hm]
    obtain ⟨-, he⟩ := K.image_mate _ hlk hkeep
    have := K.slide_lift _ (kind_boundaryMate_of_mark hlm hlk)
      ((C.mark_boundaryMate _).trans hlm)
    rwa [he, him, boundaryMate_boundaryMate] at this
  induction h with
  | refl d => exact ⟨Iff.rfl, fun _ _ => by simpa using Slide.refl (K.lift d)⟩
  | @vertex d x hdx hxd hne =>
    refine ⟨⟨fun hd => (mark_lake_boundaryMate_iff x).2 (hdx.mark_lake hd.2), fun hx =>
      hxd.mark_lake ((mark_lake_boundaryMate_iff x).1 hx).2⟩, fun hm hk => ?_⟩
    obtain ⟨hxm, hxk⟩ := hdx.mark_lake hk
    obtain ⟨-, -, hid⟩ := K.lift_spec d hm hk
    obtain ⟨hkx, hkeepx, hix⟩ := K.lift_spec x hxm hxk
    have hlne : K.lift d ≠ K.lift x := fun e => hne (by rw [← hid, e, hix])
    have hlmx : C.mark (K.lift x) = true := by rw [← K.mark_image _ hkx hkeepx, hix, hxm]
    obtain ⟨hkd, hkeepd, -⟩ := K.lift_spec d hm hk
    have hlmd : C.mark (K.lift d) = true := by rw [← K.mark_image _ hkd hkeepd, hid, hm]
    have hs := (Slide.vertex (K.sector_lift d x hk hdx) (K.sector_lift x d hxk hxd) hlne).trans
      (hmate x hxm hxk)
    have ht : ∀ z, C.mark z = true → C.kind z = .lake →
        K.potential (C.turn z) = K.potential (C.boundaryMate z) := fun z hz hz' =>
      K.potential_next _ (kind_boundaryMate_of_mark hz hz')
    have hd₁ := (K.corner_lift d hm hk).1
    have hd₂ := (K.corner_lift d hm hk).2
    have hx₁ := (K.corner_lift x hxm hxk).1
    have hx₂ := (K.corner_lift x hxm hxk).2
    rw [ht _ hlmd hkd] at hd₂
    rw [ht _ hlmx hkx] at hx₂
    have hc : ∀ z, K.back.hom (C'.faceCorner z) = K.back.corner z := fun z =>
      FaceCochain.hom_corner _ z
    convert hs using 1 <;>
      simp only [map_mul, map_inv, hc, ← hd₁, ← hd₂, ← hx₁, ← hx₂] <;> group
  | @reverse d x a b _ ih =>
    refine ⟨by rw [mark_lake_boundaryMate_iff, mark_lake_boundaryMate_iff, ih.1],
      fun hm hk => ?_⟩
    obtain ⟨hm, hk⟩ := (mark_lake_boundaryMate_iff d).1 ⟨hm, hk⟩
    obtain ⟨hxm, hxk⟩ := ih.1.1 ⟨hm, hk⟩
    have hs := ((hmate d hm hk).symm.trans (ih.2 hm hk).reverse).trans (hmate x hxm hxk)
    convert hs using 1 <;> simp only [map_inv] <;> group
  | @symm d x a b _ ih =>
    refine ⟨ih.1.symm, fun hm hk => ?_⟩
    obtain ⟨hm, hk⟩ := ih.1.2 ⟨hm, hk⟩
    convert (ih.2 hm hk).symm using 1 <;> simp only [map_inv] <;> group
  | @trans d x y a b a' b' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hm hk => ?_⟩
    obtain ⟨hxm, hxk⟩ := ih.1.1 ⟨hm, hk⟩
    convert (ih.2 hm hk).trans (ih'.2 hxm hxk) using 1 <;> simp only [map_mul] <;> group

/-- A crossing slides to the lift of the image of its slide. -/
theorem slide_to_lift {d : Fin C.size} {e : Fin C'.size} {a b : C'.FacePi}
    (hk : C.kind d = .lake) (hkeep : K.keep d = true) (hm : C.mark d = true)
    (h : C'.Slide (K.image d) a e b) :
    C.Slide d ((K.potential d)⁻¹ * K.back.hom a * K.potential (K.lift e)) (K.lift e)
      ((K.potential (C.boundaryMate (K.lift e)))⁻¹ * K.back.hom b *
        K.potential (C.boundaryMate d)) := by
  have hs := (K.slide_lift d hk hm).trans ((K.slide_of_slide h).2
    ((K.mark_image d hk hkeep).trans hm) (K.kind_image d hk hkeep))
  convert hs using 1 <;> group

/-- A walk whose image is one line there and back is trivial. -/
private theorem isTrivialWalk_of_line {l : List (Fin C.size)} (hl : C.IsWalk l) {n : ℕ}
    {d' x' : Fin C'.size} {s' t' : List (Fin C'.size)} {a b : C'.FacePi}
    (he : (K.mapWalk l).rotate n = d' :: s' ++ C'.boundaryMate x' :: t')
    (hd : C'.mark d' = true) (hx : C'.mark x' = true) (hst : ∀ e ∈ s' ++ t', C'.mark e = false)
    (hsl : C'.Slide d' a x' b) (hb : b * C'.faceValue s' = 1) (ha : C'.faceValue t' * a = 1) :
    C.IsTrivialWalk l := by
  obtain ⟨hlk, hpath⟩ := isWalk_iff.1 hl
  have hmk : ∀ {d}, d ∈ l → K.keep d = true → C'.mark (K.image d) = true → C.mark d = true :=
    fun {d} hd hk hm => by rwa [← K.mark_image d (hlk d hd) hk]
  obtain ⟨m, d, r, hm, hkd, rfl, hr⟩ := K.exists_rotate_of_mapWalk he
  obtain ⟨s, e, t, rfl, hke, hie, rfl, rfl⟩ := K.exists_of_mapWalk hr
  have hmem : ∀ z ∈ d :: s ++ e :: t, z ∈ l := fun z hz =>
    List.mem_rotate.1 (by rw [hm]; simpa using hz)
  have hd' : d ∈ l := hmem d (by simp)
  have he' : e ∈ l := hmem e (by simp)
  have hdm := hmk hd' hkd hd
  have hem := hmk he' hke (by rw [hie, C'.mark_boundaryMate]; exact hx)
  obtain ⟨hkem, hiem⟩ := K.image_mate e (hlk e he') hke
  rw [hie, boundaryMate_boundaryMate] at hiem
  have hs : ∀ z ∈ s, C.kind z = .lake := fun z hz => hlk z (hmem z (by simp [hz]))
  have ht : ∀ z ∈ t, C.kind z = .lake := fun z hz => hlk z (hmem z (by simp [hz]))
  have hsm := (K.forall_mark_iff hs).1 fun z hz => hst z (List.mem_append_left _ hz)
  have htm := (K.forall_mark_iff ht).1 fun z hz => hst z (List.mem_append_right _ hz)
  obtain ⟨-, hp⟩ := isWalk_iff.1 (hl.rotate m)
  obtain ⟨x, hxd, hp⟩ := hm ▸ hp.resolve_left (by rw [hm]; exact List.cons_ne_nil _ _)
  obtain ⟨z, hps, hze, hpt⟩ := isPath_append.1 hp
  have hps := hps.congr_right hze
  have hpt := hpt.congr_right hxd
  have hmek := kind_boundaryMate_of_mark hem (hlk e he')
  have hsl' := (K.slide_to_lift (hlk d hd') hkd hdm hsl).trans
    (hiem ▸ (K.slide_lift (C.boundaryMate e) hmek ((C.mark_boundaryMate e).trans hem)).symm)
  rw [boundaryMate_boundaryMate] at hsl'
  refine .line m (x := C.boundaryMate e) (s := s) (t := t)
    (a := (K.potential d)⁻¹ * K.back.hom a * K.potential (C.boundaryMate e))
    (b := (K.potential e)⁻¹ * K.back.hom b * K.potential (C.boundaryMate d)) ?_ hdm
    ((C.mark_boundaryMate e).trans hem) ?_ ?_ ?_ ?_
  · rw [boundaryMate_boundaryMate]
    exact hm
  · simpa [or_imp, forall_and] using ⟨hsm, htm⟩
  · convert hsl' using 1 <;> group
  · calc (K.potential e)⁻¹ * K.back.hom b * K.potential (C.boundaryMate d) * C.faceValue s
        = (K.potential e)⁻¹ * K.back.hom (b * C'.faceValue (K.mapWalk s)) * K.potential e := by
          rw [K.faceValue_segment hs (hlk e he') hsm hps, map_mul]
          group
      _ = 1 := by rw [hb, map_one]; group
  · calc C.faceValue t * ((K.potential d)⁻¹ * K.back.hom a * K.potential (C.boundaryMate e))
        = (K.potential (C.boundaryMate e))⁻¹ * K.back.hom (C'.faceValue (K.mapWalk t) * a) *
            K.potential (C.boundaryMate e) := by
          rw [K.faceValue_segment ht (hlk d hd') htm hpt, map_mul]
          group
      _ = 1 := by rw [ha, map_one]; group

/-- The lift of the other side of a mark slides to the other side of its lift. -/
private theorem slide_lift_flip {x : Fin C'.size} (hm : C'.mark x = true)
    (hk : C'.kind x = .lake) :
    C.Slide (K.lift (C'.boundaryMate x))
      ((K.potential (K.lift (C'.boundaryMate x)))⁻¹ * K.potential (C.boundaryMate (K.lift x)))
      (C.boundaryMate (K.lift x))
      ((K.potential (K.lift x))⁻¹ *
        K.potential (C.boundaryMate (K.lift (C'.boundaryMate x)))) := by
  obtain ⟨hlk', hkk, him⟩ := K.lift_spec _ hm hk
  have hlm : C.mark (K.lift x) = true := by rw [← K.mark_image _ hlk' hkk, him, hm]
  obtain ⟨-, he'⟩ := K.image_mate _ hlk' hkk
  have := (K.slide_lift _ (kind_boundaryMate_of_mark hlm hlk')
    ((C.mark_boundaryMate _).trans hlm)).symm
  rw [he', him, boundaryMate_boundaryMate] at this
  convert this using 1 <;> group

/-- A walk whose image crosses no mark and is null is trivial. -/
private theorem isTrivialWalk_of_null {l : List (Fin C.size)} (hl : C.IsWalk l)
    (hm : ∀ d ∈ K.mapWalk l, C'.mark d = false) (hv : C'.faceValue (K.mapWalk l) = 1) :
    C.IsTrivialWalk l := by
  obtain ⟨hlk, hpath⟩ := isWalk_iff.1 hl
  have hm' := (K.forall_mark_iff hlk).1 hm
  refine .null hm' ?_
  cases l with
  | nil => rfl
  | cons d l =>
    obtain ⟨x, hx⟩ := hpath.resolve_left (List.cons_ne_nil d l)
    rw [K.faceValue_segment hlk
      ((C.kind_eq_of_sameRegion hx.1).symm.trans (hlk d List.mem_cons_self)) hm' hx, hv, map_one,
      mul_one, inv_mul_cancel]

/-- **A walk with a trivial image is trivial.** -/
theorem isTrivialWalk_of_mapWalk {l : List (Fin C.size)} (hl : C.IsWalk l)
    (h : C'.IsTrivialWalk (K.mapWalk l)) : C.IsTrivialWalk l := by
  obtain ⟨hlk, -⟩ := isWalk_iff.1 hl
  have hmk : ∀ {d}, d ∈ l → K.keep d = true → C'.mark (K.image d) = true → C.mark d = true :=
    fun {d} hd hk hm => by rwa [← K.mark_image d (hlk d hd) hk]
  cases h with
  | null hm hv => exact K.isTrivialWalk_of_null hl hm hv
  | line n he hd hx hst hsl hb ha => exact K.isTrivialWalk_of_line hl he hd hx hst hsl hb ha
  | @tripod n d' x' s' a b he hd hst hx hsec =>
    obtain ⟨m, d₀, r, hm, hk₀, hi₀, hr⟩ := K.exists_rotate_of_mapWalk he
    obtain ⟨r₁, d₂, s₂, rfl, hk₂, hi₂, hr₁, hs₂⟩ := K.exists_of_mapWalk
      (A := s' 0 ++ d' 1 :: s' 1) (B := s' 2) (e := d' 2) (hr.trans (by simp))
    obtain ⟨s₀, d₁, s₁, rfl, hk₁, hi₁, hs₀, hs₁⟩ := K.exists_of_mapWalk hr₁
    let d : Fin 3 → Fin C.size := ![d₀, d₁, d₂]
    let s : Fin 3 → List (Fin C.size) := ![s₀, s₁, s₂]
    have hmem : ∀ z ∈ d₀ :: ((s₀ ++ d₁ :: s₁) ++ d₂ :: s₂), z ∈ l := fun z hz =>
      List.mem_rotate.1 (hm ▸ hz)
    have hdl : ∀ i, d i ∈ l := by intro i; fin_cases i <;> exact hmem _ (by simp [d])
    have hk : ∀ i, K.keep (d i) = true := by intro i; fin_cases i <;> assumption
    have hi : ∀ i, K.image (d i) = d' i := by intro i; fin_cases i <;> assumption
    have hdm : ∀ i, C.mark (d i) = true := fun i => hmk (hdl i) (hk i) ((hi i).symm ▸ hd i)
    have hsl : ∀ i, ∀ z ∈ s i, C.kind z = .lake := by
      intro i; fin_cases i <;> exact fun z hz => hlk z (hmem z (by simp [s] at hz; simp [hz]))
    have hsi : ∀ i, K.mapWalk (s i) = s' i := by intro i; fin_cases i <;> assumption
    have hsm : ∀ i, ∀ z ∈ s i, C.mark z = false := fun i =>
      (K.forall_mark_iff (hsl i)).1 ((hsi i).symm ▸ hst i)
    obtain ⟨-, hp⟩ := isWalk_iff.1 (hl.rotate m)
    obtain ⟨x, hxd, hp⟩ := hm ▸ hp.resolve_left (by rw [hm]; exact List.cons_ne_nil _ _)
    obtain ⟨z₂, hp₀₁, hz₂, hp₂⟩ := isPath_append.1 hp
    obtain ⟨z₁, hp₀, hz₁, hp₁⟩ := isPath_append.1 hp₀₁
    have hpi : ∀ i, C.IsPath (C.boundaryMate (d i)) (s i) (d (i + 1)) := by
      intro i
      fin_cases i
      exacts [hp₀.congr_right hz₁, hp₁.congr_right hz₂, hp₂.congr_right hxd]
    have hv : ∀ i, C.faceValue (s i) = (K.potential (C.boundaryMate (d i)))⁻¹ *
        K.back.hom (C'.faceValue (s' i)) * K.potential (d (i + 1)) := fun i => by
      rw [← hsi i]
      exact K.faceValue_segment (hsl i) (hlk _ (hdl _)) (hsm i) (hpi i)
    have hm' : l.rotate m = d 0 :: s 0 ++ d 1 :: s 1 ++ d 2 :: s 2 := by simp [hm, d, s]
    have hxlake : ∀ i, C'.mark (x' i) = true ∧ C'.kind (x' i) = .lake := fun i => by
      have hdi : C'.mark (d' i) = true ∧ C'.kind (d' i) = .lake :=
        ⟨hd i, hi i ▸ K.kind_image _ (hlk _ (hdl i)) (hk i)⟩
      rcases hsec with hsec | hsec
      · exact ((K.slide_of_slide (hsec i).2.1).1).1 hdi
      · exact (mark_lake_boundaryMate_iff _).1 (((K.slide_of_slide (hsec i).2.1).1).1 hdi)
    have hc : ∀ z, K.back.hom (C'.faceCorner z) = K.back.corner z := fun z =>
      FaceCochain.hom_corner _ z
    have hlift : ∀ i, C.kind (K.lift (x' i)) = .lake ∧ C.mark (K.lift (x' i)) = true ∧
        K.image (K.lift (x' i)) = x' i := fun i => by
      obtain ⟨h₁, h₂, h₃⟩ := K.lift_spec _ (hxlake i).1 (hxlake i).2
      exact ⟨h₁, by rw [← K.mark_image _ h₁ h₂, h₃, (hxlake i).1], h₃⟩
    have hturn : ∀ i, K.potential (C.turn (K.lift (x' i))) =
        K.potential (C.boundaryMate (K.lift (x' i))) := fun i =>
      K.potential_next _ (kind_boundaryMate_of_mark (hlift i).2.1 (hlift i).1)
    have hinj : Function.Injective fun i => K.lift (x' i) := fun i j e => hx <| by
      have := congrArg K.image e
      rwa [(hlift i).2.2, (hlift j).2.2] at this
    rcases hsec with hsec | hsec
    · refine .tripod m d (fun i => K.lift (x' i)) s
        (fun i => (K.potential (d i))⁻¹ * K.back.hom (a i) * K.potential (K.lift (x' i)))
        (fun i => (K.potential (C.boundaryMate (K.lift (x' i))))⁻¹ * K.back.hom (b i) *
          K.potential (C.boundaryMate (d i))) hm' hdm hsm hinj (Or.inl fun i => ⟨?_, ?_, ?_⟩)
      · exact K.sector_lift _ _ (hxlake i).2 (hsec i).1
      · exact K.slide_to_lift (hlk _ (hdl i)) (hk i) (hdm i) ((hi i).symm ▸ (hsec i).2.1)
      · have h₁ := (K.corner_lift _ (hxlake i).1 (hxlake i).2).2
        have h₂ := (K.corner_lift _ (hxlake (i + 1)).1 (hxlake (i + 1)).2).1
        rw [hturn] at h₁
        have key := congrArg K.back.hom (hsec i).2.2
        simp only [map_mul, map_inv, hc, ← h₁, ← h₂] at key
        rw [hv]
        calc _ = (K.potential (C.boundaryMate (K.lift (x' i))))⁻¹ *
              (K.back.hom (b i) * K.back.hom (C'.faceValue (s' i)) * K.back.hom (a (i + 1))) *
              K.potential (K.lift (x' (i + 1))) := by group
          _ = _ := by rw [key]; group
    · have hflip := fun i => K.slide_lift_flip (hxlake i).1 (hxlake i).2
      refine .tripod m d (fun i => K.lift (x' i)) s
        (fun i => (K.potential (d i))⁻¹ * K.back.hom (a i) *
          K.potential (C.boundaryMate (K.lift (x' i))))
        (fun i => (K.potential (K.lift (x' i)))⁻¹ * K.back.hom (b i) *
          K.potential (C.boundaryMate (d i))) hm' hdm hsm hinj (Or.inr fun i => ⟨?_, ?_, ?_⟩)
      · exact K.sector_lift _ _ (hxlake (i + 1)).2 (hsec i).1
      · have := (K.slide_to_lift (hlk _ (hdl i)) (hk i) (hdm i)
          ((hi i).symm ▸ (hsec i).2.1)).trans (hflip i)
        convert this using 1 <;> group
      · have h₁ := (K.corner_lift _ (hxlake i).1 (hxlake i).2).1
        have h₂ := (K.corner_lift _ (hxlake (i + 1)).1 (hxlake (i + 1)).2).2
        rw [hturn] at h₂
        have key := congrArg K.back.hom (hsec i).2.2
        simp only [map_mul, map_inv, hc, ← h₁, ← h₂] at key
        rw [hv]
        calc _ = (K.potential (K.lift (x' i)))⁻¹ *
              (K.back.hom (b i) * K.back.hom (C'.faceValue (s' i)) * K.back.hom (a (i + 1))) *
              K.potential (C.boundaryMate (K.lift (x' (i + 1)))) := by group
          _ = _ := by rw [key]; group

include K in
/-- **A complex that contracts to a useful one is useful.** -/
theorem isPiUseful (h : C'.IsPiUseful) : C.IsPiUseful := fun l hl h3 hv =>
  K.isTrivialWalk_of_mapWalk hl (h _ (K.isWalk_mapWalk hl)
    ((K.countP_mapWalk hl.1).trans_le h3) (by rw [K.piValue_mapWalk hl.1, hv, map_one]))

end Contraction

end NormalSurfaces.Knottedness.PatternedComplex
