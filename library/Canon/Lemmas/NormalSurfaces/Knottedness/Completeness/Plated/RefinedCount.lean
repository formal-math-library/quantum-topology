/-
The Euler number of a colour in a refined region.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.FaceCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedFaces

/-!
# Counting a colour in a refinement

A colour of the faces of a pattern on a cell is read in a refinement through the gaps for which
its gaps stand. In each region the faces of the refinement, less the segments inside plus the
vertices inside, are as many as the faces of the cell: above depth zero each segment inside has its
own fall on either side, and depth zero is one disc.

## Main results

* `PatternedComplex.IsRefinement.two_mul_card_faces`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsRefinement

open Equiv Function

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}
  {P : X.Pattern} {hP g : Place P.count → ℤ} {Q : Y.Pattern} {H G : Place Q.count → ℤ}
  (h : IsRefinement cell path face)
include h

/-- The darts of the lake of a lake are lakes of one region of the cell. -/
theorem lake_sameRegion_face {e e' : Fin Y.size} (hk : Y.kind e = .lake)
    (he : Y.SameRegion e e') : Y.kind e' = .lake ∧ X.SameRegion (face e) (face e') :=
  ⟨(Y.kind_eq_of_sameRegion he).trans hk, h.sameRegion_face hk he⟩

/-- A dart of a path lies in the region of its owner. -/
theorem sameRegion_owner {e : Fin Y.size} (he : Y.IsRim cell path e) :
    cell (owner cell path face e) ∧ e ∈ path (owner cell path face e) ∧
      X.SameRegion (face e) (owner cell path face e) := by
  obtain ⟨a, ha, hmem⟩ := he
  rw [h.owner_eq ha hmem]
  exact ⟨ha, hmem, (h.face_path a ha e hmem).symm⟩

variable (hd : P.IsDepth hP) (hQ : IsPushed cell path face P hP g Q H G)
include hd hQ

/-- The height at a gap inside a face falls to zero and rises again. -/
theorem apply_inner {x : Place Q.count} (hk : Y.kind x.1 = .lake)
    (hr : ¬ Y.IsRim cell path x.1) :
    H x = |(depth P hP cell path face x.1 : ℤ) - x.2.1| := by
  have hlt : x.2.1 < Q.count x.1 + 1 := x.2.2
  have hc := hQ.count_lake _ hk
  rw [refCount, if_neg hr] at hc
  rw [hQ.apply_lake x hk]
  simp only [refGap, if_neg hr]
  have ht := coe_depth hd (cell := cell) (path := path) (face := face) x.1
  split
  · next hle =>
    rw [(levelGap_spec hd _ (by omega)).1, abs_of_nonneg (by omega)]
    omega
  · next hle =>
    have hn := h.depth_next (P := P) (hP := hP) hk hr
    have ht' := coe_depth hd (cell := cell) (path := path) (face := face) (Y.next x.1)
    rw [(levelGap_spec hd _ (by omega)).1, abs_of_nonpos (by omega)]
    omega

/-- Every lake has a gap at depth zero. -/
theorem exists_zero_lake {e : Fin Y.size} (hk : Y.kind e = .lake) :
    ∃ x : Place Q.count, Y.SameRegion e x.1 ∧ H x = 0 := by
  by_cases hex : ∃ e', Y.SameRegion e e' ∧ ¬ Y.IsRim cell path e'
  · obtain ⟨e', he', hr⟩ := hex
    have hk' := (h.lake_sameRegion_face hk he').1
    refine ⟨⟨e', ⟨depth P hP cell path face e', ?_⟩⟩, he', ?_⟩
    · rw [hQ.count_lake _ hk', refCount, if_neg hr]
      omega
    · rw [h.apply_inner hd hQ hk' hr]
      simp
  -- else the lake is the whole region and has the zero of the cell
  push Not at hex
  obtain ⟨y, hy, hy0⟩ := hd.exists_zero (face e)
  obtain ⟨d, hseg, hd'⟩ := h.exists_segDart (h.cell_of_sameRegion (h.face_cell e hk) hy)
  have hall : ∀ u v, Relation.EqvGen (fun x y => Y.kind x = .lake ∧
      (y = Y.next x ∨ (¬ Y.IsRim cell path x ∧ y = Y.boundaryMate x))) u v →
      (Y.SameRegion e u ↔ Y.SameRegion e v) := fun u v r => by
    induction r with
    | rel u v huv =>
      have hnext : Y.SameRegion u (Y.next u) := ⟨1, by simp⟩
      rcases huv.2 with rfl | ⟨hr, rfl⟩
      · exact ⟨fun hu => hu.trans hnext, fun hv => hv.trans hnext.symm⟩
      · refine iff_of_false (fun hu => hr (hex u hu)) fun hv => hr ?_
        exact h.isRim_boundaryMate_iff.1 (hex _ hv)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hkd := h.kind_path _ (h.cell_of_sameRegion (h.face_cell e hk) hy) d hd'
  have hed : Y.SameRegion e d := (hall e d (h.face_connected e d hk hkd
    (hy.trans (h.face_path _ (h.cell_of_sameRegion (h.face_cell e hk) hy) d hd')))).1
      (Perm.SameCycle.refl _ _)
  have hc := h.refCount_rim (P := P) (hP := hP) (h.cell_of_sameRegion (h.face_cell e hk) hy) hd'
  rw [if_pos hseg] at hc
  refine ⟨⟨d, ⟨y.2.1, by rw [hQ.count_lake _ hkd, hc]; exact y.2.2⟩⟩, hed, ?_⟩
  rw [hQ.apply_lake _ hkd]
  refine (congrArg hP ?_).trans hy0
  rw [h.refGap_rim (h.cell_of_sameRegion (h.face_cell e hk) hy) hd', if_pos hseg]
  exact Place.ext_val rfl (by simp; omega)

variable {a : Fin X.size} (ha : cell a) {col : Place P.count → Bool}
  (hcol : ∀ x y, P.faceSetoid x y → col x = col y)
include hcol

/-- A gap at depth zero has the colour of the base. -/
theorem col_of_eq_zero {x : Place Q.count} (hk : Y.kind x.1 = .lake)
    (hax : X.SameRegion a (face x.1)) (h0 : H x = 0) :
    col (refGap P hP cell path face x.1 x.2.1) = col (baseGap P hP a) := by
  have hlt : x.2.1 < Q.count x.1 + 1 := x.2.2
  have hc := hQ.count_lake _ hk
  refine hcol _ _ (hd.faceSetoid_of_eq_zero ?_ ?_ (baseGap_spec hd a).1)
  · exact ((h.sameRegion_refGap hd hk _ (by omega)).symm.trans hax.symm).trans
      (baseGap_spec hd a).2
  · rw [← hQ.apply_lake x hk, h0]

include ha

omit hcol in
open Classical in
/-- The falls of one colour: those of the cell and those at the segments inside. -/
theorem card_falls :
    Nat.card {q : Point Q.count // (Y.kind q.1 = .lake ∧ X.SameRegion a (face q.1)) ∧
      ¬ IsHeight.IsUp H q ∧ col (refGap P hP cell path face q.1 q.2.1) = true} =
    Nat.card {q : Point P.count // X.SameRegion a q.1 ∧ ¬ IsHeight.IsUp hP q ∧
        col q.before = true} +
      Nat.card {x : Place Q.count // (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
        ¬ Y.IsRim cell path x.1 ∧ x.2.1 < depth P hP cell path face x.1 ∧
        col (refGap P hP cell path face x.1 x.2.1) = true} := by
  let QF := {q : Point Q.count // (Y.kind q.1 = .lake ∧ X.SameRegion a (face q.1)) ∧
      ¬ IsHeight.IsUp H q ∧ col (refGap P hP cell path face q.1 q.2.1) = true}
  rw [← Nat.card_congr (Equiv.sumCompl fun q : QF => Y.IsRim cell path q.1.1), Nat.card_sum]
  -- at a dart of the rim the points are those of its owner
  have hrim : ∀ q : Point Q.count, Y.kind q.1 = .lake → Y.IsRim cell path q.1 →
      segDart path (owner cell path face q.1) = some q.1 ∧
        q.2.1 < P.count (owner cell path face q.1) ∧
        ∀ hi : q.2.1 < P.count (owner cell path face q.1),
          let p : Point P.count := ⟨owner cell path face q.1, ⟨q.2.1, hi⟩⟩
          (IsHeight.IsUp H q ↔ IsHeight.IsUp hP p) ∧
            refGap P hP cell path face q.1 q.2.1 = p.before := by
    intro q hk hr
    obtain ⟨hc, hmem, -⟩ := h.sameRegion_owner hr
    have hlt : q.2.1 < Q.count q.1 := q.2.2
    have hq := hQ.count_lake _ hk
    rw [h.refCount_rim hc hmem] at hq
    split at hq
    swap
    · omega
    next hseg =>
    refine ⟨hseg, by omega, fun hi => ?_⟩
    have e₀ : refGap P hP cell path face q.1 q.2.1 =
        Point.before ⟨owner cell path face q.1, ⟨q.2.1, hi⟩⟩ := by
      rw [h.refGap_rim hc hmem, if_pos hseg]
      exact Place.ext_val rfl (by simp [Point.before]; omega)
    have e₁ : refGap P hP cell path face q.1 (q.2.1 + 1) =
        Point.place ⟨owner cell path face q.1, ⟨q.2.1, hi⟩⟩ := by
      rw [h.refGap_rim hc hmem, if_pos hseg]
      exact Place.ext_val rfl (by simp [Point.place]; omega)
    refine ⟨?_, e₀⟩
    rw [IsHeight.IsUp, IsHeight.IsUp, hQ.apply_lake _ hk, hQ.apply_lake _ hk,
      show refGap P hP cell path face q.before.1 q.before.2.1 = _ from e₀,
      show refGap P hP cell path face q.place.1 q.place.2.1 = _ from e₁]
  congr 1
  · refine Nat.card_eq_of_bijective (fun q => ⟨⟨owner cell path face q.1.1.1,
      ⟨q.1.1.2.1, (hrim _ q.1.2.1.1 q.2).2.1⟩⟩, q.1.2.1.2.trans (h.sameRegion_owner q.2).2.2,
        fun hu => q.1.2.2.1 (((hrim _ q.1.2.1.1 q.2).2.2 _).1.2 hu),
        ((hrim _ q.1.2.1.1 q.2).2.2 _).2 ▸ q.1.2.2.2⟩) ⟨?_, ?_⟩
    · intro q q' e
      have e' := congrArg (fun p : {p : Point P.count // _} => p.1) e
      simp only at e'
      have ho : owner cell path face q.1.1.1 = owner cell path face q'.1.1.1 :=
        congrArg Sigma.fst e'
      have hs := (hrim _ q.1.2.1.1 q.2).1
      rw [ho, (hrim _ q'.1.2.1.1 q'.2).1, Option.some_inj] at hs
      exact Subtype.ext (Subtype.ext (Point.ext_val hs.symm
        (congrArg (fun p : Point P.count => p.2.1) e')))
    · rintro ⟨⟨b, i⟩, hab, hu, hc⟩
      obtain ⟨e, hseg, hmem⟩ := h.exists_segDart (h.cell_of_sameRegion ha hab)
      have hcb := h.cell_of_sameRegion ha hab
      have ho := h.owner_eq hcb hmem
      have hk := h.kind_path b hcb e hmem
      have hr : Y.IsRim cell path e := ⟨b, hcb, hmem⟩
      have hi : i.1 < Q.count e := by
        rw [hQ.count_lake e hk, h.refCount_rim hcb hmem, if_pos hseg]
        exact i.2
      subst ho
      obtain ⟨hiff, hbefore⟩ := (hrim ⟨e, ⟨i.1, hi⟩⟩ hk hr).2.2 i.2
      refine ⟨⟨⟨⟨e, ⟨i.1, hi⟩⟩, ⟨hk, hab.trans (h.face_path _ hcb e hmem)⟩,
        fun hq => hu (hiff.1 hq), ?_⟩, hr⟩, ?_⟩
      · rw [hbefore]
        exact hc
      · exact Subtype.ext (Point.ext_val rfl rfl)
  · have hup : ∀ q : Point Q.count, Y.kind q.1 = .lake → ¬ Y.IsRim cell path q.1 →
        (¬ IsHeight.IsUp H q ↔ q.2.1 < depth P hP cell path face q.1) := by
      intro q hk hr
      have hb : H q.before = |(depth P hP cell path face q.1 : ℤ) - q.2.1| := by
        rw [h.apply_inner hd hQ (x := q.before) hk hr]
        simp [Point.before]
      have hp : H q.place = |(depth P hP cell path face q.1 : ℤ) - (q.2.1 + 1 : ℕ)| := by
        rw [h.apply_inner hd hQ (x := q.place) hk hr]
        simp [Point.place]
      rw [IsHeight.IsUp, hb, hp, Nat.cast_add, Nat.cast_one]
      rcases lt_or_ge q.2.1 (depth P hP cell path face q.1) with hlt | hge
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
        omega
    refine Nat.card_eq_of_bijective (fun q => ⟨q.1.1.before, q.1.2.1, q.2,
      (hup _ q.1.2.1.1 q.2).1 q.1.2.2.1, q.1.2.2.2⟩) ⟨?_, ?_⟩
    · intro q q' e
      have e' := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext (Point.ext_val (congrArg (fun z : Place Q.count => z.1) e')
        (congrArg (fun z : Place Q.count => z.2.1) e')))
    · rintro ⟨x, hR, hr, hlt, hc⟩
      have hi : x.2.1 < Q.count x.1 := by
        have hn := hQ.count_lake _ hR.1
        rw [refCount, if_neg hr] at hn
        omega
      exact ⟨⟨⟨⟨x.1, ⟨x.2.1, hi⟩⟩, hR, (hup _ hR.1 hr).2 hlt, hc⟩, hr⟩,
        Subtype.ext (Place.ext_val rfl rfl)⟩

omit ha in
open Classical in
/-- The gaps of a colour at the middles of the segments inside are the darts there, when the base
has the colour. -/
private theorem card_middle_segments :
    Nat.card {x : Place Q.count // (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
        ¬ Y.IsRim cell path x.1 ∧ x.2.1 = depth P hP cell path face x.1 ∧
        col (refGap P hP cell path face x.1 x.2.1) = true} =
      if col (baseGap P hP a) = true then
        Nat.card {e // Y.kind e = .lake ∧ X.SameRegion a (face e) ∧ ¬ Y.IsRim cell path e}
      else 0 := by
  have hz : ∀ x : Place Q.count, Y.kind x.1 = .lake → X.SameRegion a (face x.1) →
      ¬ Y.IsRim cell path x.1 → x.2.1 = depth P hP cell path face x.1 →
      col (refGap P hP cell path face x.1 x.2.1) = col (baseGap P hP a) :=
    fun x hk hR hr he => h.col_of_eq_zero hd hQ hcol hk hR (by
      rw [h.apply_inner hd hQ hk hr, he]
      simp)
  split
  · next hb =>
    refine Nat.card_eq_of_bijective (fun x => ⟨x.1.1, x.2.1.1, x.2.1.2, x.2.2.1⟩)
      ⟨fun x y e => Subtype.ext (Place.ext_val (congrArg Subtype.val e) ?_), fun e => ?_⟩
    · rw [x.2.2.2.1, y.2.2.2.1, show x.1.1 = y.1.1 from congrArg Subtype.val e]
    · obtain ⟨e, hk, hR, hr⟩ := e
      have hlt : depth P hP cell path face e < Q.count e + 1 := by
        rw [hQ.count_lake _ hk, refCount, if_neg hr]
        omega
      exact ⟨⟨⟨e, ⟨_, hlt⟩⟩, ⟨hk, hR⟩, hr, rfl, (hz ⟨e, ⟨_, hlt⟩⟩ hk hR hr rfl).trans hb⟩, rfl⟩
  · next hb =>
    refine Nat.card_eq_zero.2 (.inl ⟨?_⟩)
    rintro ⟨x, ⟨hk, hR⟩, hr, he, hc⟩
    exact hb ((hz x hk hR hr he).symm.trans hc)

omit ha in
open Classical in
/-- The segments of one colour inside the faces, by their falls. -/
theorem card_segments :
    Nat.card {x : Place Q.count // (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
        ¬ Y.IsRim cell path x.1 ∧ col (refGap P hP cell path face x.1 x.2.1) = true} =
      2 * Nat.card {x : Place Q.count // (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
        ¬ Y.IsRim cell path x.1 ∧ x.2.1 < depth P hP cell path face x.1 ∧
        col (refGap P hP cell path face x.1 x.2.1) = true} +
      if col (baseGap P hP a) = true then
        Nat.card {e // Y.kind e = .lake ∧ X.SameRegion a (face e) ∧ ¬ Y.IsRim cell path e}
      else 0 := by
  have hfin : ∀ p : Place Q.count → Prop, Nat.card {x // p x} = (Finset.univ.filter p).card :=
    fun p => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [hfin]
  set T := Finset.univ.filter fun x : Place Q.count => (Y.kind x.1 = .lake ∧
    X.SameRegion a (face x.1)) ∧ ¬ Y.IsRim cell path x.1 ∧
      col (refGap P hP cell path face x.1 x.2.1) = true
  set D := fun x : Place Q.count => depth P hP cell path face x.1
  have hlow : ∀ (inst : DecidablePred fun x : Place Q.count => (Y.kind x.1 = .lake ∧
      X.SameRegion a (face x.1)) ∧ ¬ Y.IsRim cell path x.1 ∧ x.2.1 < D x ∧
        col (refGap P hP cell path face x.1 x.2.1) = true),
      (@Finset.filter _ _ inst Finset.univ).card = (T.filter fun x => x.2.1 < D x).card := by
    intro inst
    congr 1
    ext x
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hall : ∀ (inst : DecidablePred fun x : Place Q.count => (Y.kind x.1 = .lake ∧
      X.SameRegion a (face x.1)) ∧ ¬ Y.IsRim cell path x.1 ∧
        col (refGap P hP cell path face x.1 x.2.1) = true),
      (@Finset.filter _ _ inst Finset.univ).card = T.card := by
    intro inst
    congr 1
    ext x
    simp [T]
  rw [hlow, hall]
  have h₁ := Finset.card_filter_add_card_filter_not (s := T) (p := fun x => x.2.1 < D x)
  have h₂ := Finset.card_filter_add_card_filter_not
    (s := T.filter fun x => ¬ x.2.1 < D x) (p := fun x => x.2.1 = D x)
  have hcount : ∀ x : Place Q.count, Y.kind x.1 = .lake → ¬ Y.IsRim cell path x.1 →
      Q.count x.1 = D x + depth P hP cell path face (Y.boundaryMate x.1) := fun x hk hr => by
    rw [hQ.count_lake _ hk, refCount, if_neg hr]
  -- beyond the middle a gap is one before the middle on the other dart
  have hback : ((T.filter fun x => ¬ x.2.1 < D x).filter fun x => ¬ x.2.1 = D x).card =
      (T.filter fun x => x.2.1 < D x).card := by
    have hmap : ∀ x ∈ T, ∀ y : Place Q.count, y.1 = Y.boundaryMate x.1 →
        x.2.1 + y.2.1 = Q.count x.1 → y ∈ T ∧ (D x < x.2.1 ↔ y.2.1 < D y) ∧
          (x.2.1 < D x ↔ D y < y.2.1) := by
      intro x hx y hy hsum
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨hk, hR⟩, hr, hc⟩ := hx
      have hn := hcount x hk hr
      simp only [D, hy] at hn ⊢
      have hlt : x.2.1 < Q.count x.1 + 1 := x.2.2
      have e := h.refGap_boundaryMate_of_not_isRim hd hk hr (i := x.2.1)
        (by rw [← hQ.count_lake _ hk]; omega)
      rw [← hQ.count_lake _ hk, show Q.count x.1 - x.2.1 = y.2.1 by omega] at e
      exact ⟨⟨⟨h.kind_mate _ hk, hR.trans (h.face_mate _ hk hr)⟩,
        mt h.isRim_boundaryMate_iff.1 hr, e.symm ▸ hc⟩, by omega, by omega⟩
    have hcm : ∀ e, Y.kind e = .lake → Q.count (Y.boundaryMate e) = Q.count e := fun e hk => by
      rw [hQ.count_lake _ (h.kind_mate e hk), hQ.count_lake _ hk, h.refCount_boundaryMate]
    let flip : ∀ x ∈ T, Place Q.count := fun x hx =>
      ⟨Y.boundaryMate x.1, ⟨Q.count x.1 - x.2.1, by
        rw [hcm _ (Finset.mem_filter.1 hx).2.1.1]
        omega⟩⟩
    have hsum : ∀ x (hx : x ∈ T), x.2.1 + (flip x hx).2.1 = Q.count x.1 := fun x _ => by
      have : x.2.1 < Q.count x.1 + 1 := x.2.2
      simp only [flip]
      omega
    refine Finset.card_bij' (fun x hx => flip x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1)
      (fun x hx => flip x (Finset.mem_filter.1 hx).1) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) fun x hx => ?_
    · simp only [Finset.mem_filter] at hx ⊢
      obtain ⟨m₁, m₂, -⟩ := hmap x hx.1.1 _ rfl (hsum x hx.1.1)
      exact ⟨m₁, m₂.1 (by omega)⟩
    · simp only [Finset.mem_filter] at hx ⊢
      obtain ⟨m₁, -, m₃⟩ := hmap x hx.1 _ rfl (hsum x hx.1)
      have := m₃.1 hx.2
      exact ⟨⟨m₁, by omega⟩, by omega⟩
    all_goals
      simp only [Finset.mem_filter] at hx
      refine Place.ext_val (boundaryMate_boundaryMate _) ?_
      have : x.2.1 < Q.count x.1 + 1 := x.2.2
      simp only [flip]
      have hT : x ∈ T := by first | exact hx.1.1 | exact hx.1
      rw [hcm _ (Finset.mem_filter.1 hT).2.1.1]
      omega
  -- at the middle the gaps are the darts, of the colour of the base
  have hmid : ((T.filter fun x => ¬ x.2.1 < D x).filter fun x => x.2.1 = D x).card =
      if col (baseGap P hP a) = true then
        Nat.card {e // Y.kind e = .lake ∧ X.SameRegion a (face e) ∧ ¬ Y.IsRim cell path e}
      else 0 := by
    rw [← h.card_middle_segments hd hQ hcol, hfin]
    congr 1
    ext x
    simp only [T, D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨hx.1.1.1, hx.1.1.2.1, hx.2, hx.1.1.2.2⟩,
      fun hx => ⟨⟨⟨hx.1, hx.2.1, hx.2.2.2⟩, by omega⟩, hx.2.2.1⟩⟩
  omega

omit ha in
/-- The colour is constant on the faces of a lake. -/
private theorem col_eq_of_faceSetoid (x y : Place Q.count) (hk : Y.kind x.1 = .lake)
    (hxy : Q.faceSetoid x y) :
    col (refGap P hP cell path face x.1 x.2.1) = col (refGap P hP cell path face y.1 y.2.1) := by
  suffices key : ∀ x y, Q.faceSetoid x y → (Y.kind x.1 = .lake ↔ Y.kind y.1 = .lake) ∧
      (Y.kind x.1 = .lake → col (refGap P hP cell path face x.1 x.2.1) =
        col (refGap P hP cell path face y.1 y.2.1)) from
      (key x y hxy).2 hk
  intro x y hxy
  induction hxy with
  | rel u v huv =>
    refine ⟨?_, fun hk => huv ▸ hcol _ _ (hQ.faceSetoid_refGap_nextGap h hd hk)⟩
    rw [Y.kind_eq_of_sameRegion (IsHeight.sameRegion_of_faceSetoid
      (Relation.EqvGen.rel u v huv : Q.faceSetoid u v))]
  | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hk => (ih.2 (ih.1.2 hk)).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hk => (ih.2 hk).trans (ih'.2 (ih.1.1 hk))⟩

omit ha h hQ in
open Classical in
/-- Depth zero of the cell is one face. -/
private theorem card_zero_faces :
    Nat.card {l : Quotient (Perm.SameCycle.setoid X.next) //
      ∃ x : Place P.count, ⟦x.1⟧ = l ∧ X.SameRegion a x.1 ∧ hP x = 0 ∧ col x = true} =
      if col (baseGap P hP a) = true then 1 else 0 := by
  obtain ⟨hb0, hbr⟩ := baseGap_spec hd a
  split
  · next hb =>
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟦(baseGap P hP a).1⟧, _, rfl, hbr, hb0, hb⟩, ?_⟩
    rintro ⟨l, x, rfl, hx, -, -⟩
    exact Subtype.ext (Quotient.sound (hx.symm.trans hbr))
  · next hb =>
    refine (Nat.card_eq_zero.2 (.inl ⟨?_⟩))
    rintro ⟨l, x, rfl, hx, hx0, hc⟩
    exact hb ((hcol _ _ (hd.faceSetoid_of_eq_zero (hbr.symm.trans hx) hb0 hx0)).trans hc)

open Classical in
/-- **The faces of a colour in a refined region**, less the segments and plus the vertices
inside, are as many as those of the cell. -/
theorem two_mul_card_faces :
    2 * Nat.card (Quotient (Q.faceSetoid.comap (Subtype.val :
        {x : Place Q.count // (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
          col (refGap P hP cell path face x.1 x.2.1) = true} → Place Q.count))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid Y.turn).comap (Subtype.val :
        {e // (Y.kind e = .lake ∧ X.SameRegion a (face e) ∧
          ∀ n, ¬ Y.IsRim cell path ((⇑Y.turn)^[n] e)) ∧
          col (refGap P hP cell path face e 0) = true} → Fin Y.size))) =
      Nat.card {x : Place Q.count // (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
        ¬ Y.IsRim cell path x.1 ∧ col (refGap P hP cell path face x.1 x.2.1) = true} +
      2 * Nat.card (Quotient (P.faceSetoid.comap (Subtype.val :
        {z : Place P.count // X.SameRegion a z.1 ∧ col z = true} → Place P.count))) := by
  have hclosed := h.col_eq_of_faceSetoid hd hQ hcol
  have hnn : ∀ x, 0 ≤ H x := fun x => by
    by_cases hk : Y.kind x.1 = .lake
    · rw [hQ.apply_lake x hk]
      exact hd.nonneg _
    · rw [hQ.apply_ne_lake x hk]
      exact hQ.side_nonneg x
  have hF := IsHeight.card_faces hQ.height hQ.arc hnn
    (S := fun e => Y.kind e = .lake ∧ X.SameRegion a (face e))
    (fun d e hde => ⟨fun hd' => ⟨(h.lake_sameRegion_face hd'.1 hde).1,
        hd'.2.trans (h.lake_sameRegion_face hd'.1 hde).2⟩,
      fun he => ⟨(h.lake_sameRegion_face he.1 hde.symm).1,
        he.2.trans (h.lake_sameRegion_face he.1 hde.symm).2⟩⟩)
    (fun d hd' => h.exists_zero_lake hd hQ hd'.1)
    (col := fun x => col (refGap P hP cell path face x.1 x.2.1))
    (fun x y hx hxy => hclosed x y hx.1 hxy)
  have hP' := IsHeight.card_faces hd.height hd.arc hd.nonneg (S := fun b => X.SameRegion a b)
    (fun d e hde => ⟨fun k => k.trans hde, fun k => k.trans hde.symm⟩)
    (fun d _ => hd.exists_zero d) (col := col) fun x y _ hxy => hcol x y hxy
  have hone := card_zero_faces hd hcol (a := a)
  have hlakes : Nat.card {l : Quotient (Perm.SameCycle.setoid Y.next) //
      ∃ x : Place Q.count, ⟦x.1⟧ = l ∧ (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
        H x = 0 ∧ col (refGap P hP cell path face x.1 x.2.1) = true} =
      if col (baseGap P hP a) = true then Nat.card (Quotient ((Perm.SameCycle.setoid Y.next).comap
        (Subtype.val : {e // Y.kind e = .lake ∧ X.SameRegion a (face e)} → Fin Y.size)))
      else 0 := by
    split
    · next hb =>
      let L := {l : Quotient (Perm.SameCycle.setoid Y.next) //
        ∃ x : Place Q.count, ⟦x.1⟧ = l ∧ (Y.kind x.1 = .lake ∧ X.SameRegion a (face x.1)) ∧
          H x = 0 ∧ col (refGap P hP cell path face x.1 x.2.1) = true}
      refine (Nat.card_eq_of_bijective (Quotient.lift
        (fun e : {e // Y.kind e = .lake ∧ X.SameRegion a (face e)} => (⟨⟦e.1⟧, ?_⟩ : L))
        fun e e' hee => Subtype.ext (Quotient.sound hee)) ⟨?_, ?_⟩).symm
      · obtain ⟨x, hx, hx0⟩ := h.exists_zero_lake hd hQ e.2.1
        obtain ⟨hk, hr⟩ := h.lake_sameRegion_face e.2.1 hx
        exact ⟨x, Quotient.sound hx.symm, ⟨hk, e.2.2.trans hr⟩, hx0,
          (h.col_of_eq_zero hd hQ hcol hk (e.2.2.trans hr) hx0).trans hb⟩
      · intro l l' e
        induction l using Quotient.ind with
        | _ u => induction l' using Quotient.ind with
          | _ u' =>
            have e' := congrArg Subtype.val e
            simp only [Quotient.lift_mk] at e'
            exact Quotient.sound (Quotient.exact e' :)
      · rintro ⟨l, x, rfl, hx, -, -⟩
        exact ⟨⟦⟨x.1, hx⟩⟧, rfl⟩
    · next hb =>
      refine (Nat.card_eq_zero.2 (.inl ⟨?_⟩))
      rintro ⟨l, x, rfl, hx, hx0, hc⟩
      exact hb ((h.col_of_eq_zero hd hQ hcol hx.1 hx.2 hx0).symm.trans hc)
  -- the vertices inside are at depth zero
  have hvert : Nat.card (Quotient ((Perm.SameCycle.setoid Y.turn).comap (Subtype.val :
        {e // (Y.kind e = .lake ∧ X.SameRegion a (face e) ∧
          ∀ n, ¬ Y.IsRim cell path ((⇑Y.turn)^[n] e)) ∧
          col (refGap P hP cell path face e 0) = true} → Fin Y.size))) =
      if col (baseGap P hP a) = true then Nat.card (Quotient
        ((Perm.SameCycle.setoid Y.turn).comap (Subtype.val : {e // Y.kind e = .lake ∧
          X.SameRegion a (face e) ∧ ∀ n, ¬ Y.IsRim cell path ((⇑Y.turn)^[n] e)} → Fin Y.size)))
      else 0 := by
    have hv : ∀ e, Y.kind e = .lake → X.SameRegion a (face e) →
        (∀ n, ¬ Y.IsRim cell path ((⇑Y.turn)^[n] e)) →
        col (refGap P hP cell path face e 0) = col (baseGap P hP a) := fun e hk hR hn => by
      rw [hcol _ _ (h.faceSetoid_refGap_zero hd e), tailGap,
        dif_neg fun ⟨n, k⟩ => hn n k, baseGap_congr P hP hR]
    split
    · next hb =>
      exact Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun e =>
        and_iff_left_of_imp fun he => (hv e he.1 he.2.1 he.2.2).trans hb) fun _ _ => Iff.rfl)
    · next hb =>
      refine (Nat.card_eq_zero.2 (.inl ⟨fun l => ?_⟩))
      obtain ⟨⟨e, he, hc⟩, -⟩ := Quotient.exists_rep l
      exact hb ((hv e he.1 he.2.1 he.2.2).symm.trans hc)
  have hfalls := h.card_falls hd hQ ha (col := col)
  have hseg := h.card_segments hd hQ hcol (a := a)
  have heuler := h.euler a ha
  have hbefore : ∀ q : Point Q.count,
      refGap P hP cell path face q.before.1 q.before.2.1 = refGap P hP cell path face q.1 q.2.1 :=
    fun _ => rfl
  simp only [hbefore] at hF
  rw [hfalls, hlakes] at hF
  rw [hone] at hP'
  rw [hF, hvert, hseg, hP']
  split_ifs <;> omega

end NormalSurfaces.Knottedness.PatternedComplex.IsRefinement
