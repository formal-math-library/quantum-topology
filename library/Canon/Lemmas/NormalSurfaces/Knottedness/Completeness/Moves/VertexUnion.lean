/-
A surface with the disc round a vertex beside it, seen on the sides of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.BandSide
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupCounts
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.VertexDisc

/-!
# A surface beside a vertex disc

When the disc round a vertex is put beside a surface, the gaps are those of the surface and, in
pairs at the corners of the vertex, the new ones. The colourings give colourings of the surface,
and the Euler characteristic of a side changes by one.

## Main definitions

* `PatternedComplex.Pattern.withVertexDisc`: the union, with `innerPlace` and `innerVertexPoint`.

## Main results

* `PatternedComplex.Pattern.exists_colouring_of_withVertexDisc`,
  `PatternedComplex.Pattern.sideEuler_withVertexDisc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- The other dart of an edge in the boundary is at a vertex with its tail when this dart is with
its head. -/
theorem vertexLow_boundaryMate {x d : Fin C.size} (hd : C.kind d ≠ .glued) :
    vertexLow x (C.boundaryMate d) = vertexLow x (C.next d) := by
  have h := vertexSetoid_next_boundaryMate (kind_boundaryMate_ne hd)
  rw [boundaryMate_boundaryMate] at h
  have hiff : C.vertexSetoid x (C.boundaryMate d) ↔ C.vertexSetoid x (C.next d) :=
    ⟨fun e => Setoid.trans' _ e h, fun e => Setoid.trans' _ e (Setoid.symm' _ h)⟩
  unfold vertexLow
  classical exact if_congr hiff rfl rfl

/-- At most one point comes first. -/
theorem vertexLow_le (x d : Fin C.size) : vertexLow x d ≤ 1 := by
  rw [vertexLow]
  split_ifs <;> omega

/-- A dart at the vertex has a first point. -/
theorem vertexLow_of_rel {x d : Fin C.size} (h : C.vertexSetoid x d) : vertexLow x d = 1 :=
  if_pos h

/-- A dart elsewhere has none. -/
theorem vertexLow_of_not {x d : Fin C.size} (h : ¬ C.vertexSetoid x d) : vertexLow x d = 0 :=
  if_neg h

/-- The classes of a set that adds one class to another. -/
theorem card_classes_eq_add_one {S S' : Fin C.size → Prop} (hSS' : ∀ d, S d → S' d)
    (hclosed : ∀ d e, S d → S' e → C.vertexSetoid e d → S e)
    (hone : ∀ d e, S' d → ¬ S d → S' e → ¬ S e → C.vertexSetoid d e)
    (hex : ∃ d, S' d ∧ ¬ S d) :
    Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val : {d // S' d} → Fin C.size))) =
      Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val : {d // S d} → Fin C.size))) + 1 := by
  rw [card_quotient_eq_add_off (X := {d // S' d}) (B := {d // S d})
    (C.vertexSetoid.comap Subtype.val) (C.vertexSetoid.comap Subtype.val)
    (fun d => ⟨d.1, hSS' _ d.2⟩) fun _ _ => Iff.rfl]
  refine congrArg (_ + ·) (Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ?_⟩)
  · induction a using Quotient.inductionOn with
    | h u =>
      induction b using Quotient.inductionOn with
      | h v =>
        exact Quotient.sound (hone _ _ u.1.2 (fun e => u.2 ⟨_, e⟩ (Setoid.refl' _ _)) v.1.2
          fun e => v.2 ⟨_, e⟩ (Setoid.refl' _ _))
  · obtain ⟨d, hd, hd'⟩ := hex
    exact ⟨Quotient.mk _ ⟨⟨d, hd⟩, fun b h => hd' (hclosed _ _ b.2 hd h)⟩⟩

namespace Pattern

variable (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) {x : Fin C.size}
  (hx : C.kind x = .lake) (P : C.Pattern)

/-- A surface with the disc round a vertex beside it. -/
noncomputable def withVertexDisc : C.Pattern :=
  beside (isOuter_vertexDisc hsep hreg hx) P

/-- The points of the union. -/
theorem count_withVertexDisc (d : Fin C.size) :
    (withVertexDisc hsep hreg hx P).count d =
      P.count d + vertexLow x d + vertexLow x (C.next d) := by
  show P.count d + (vertexDisc hsep hreg hx).count d = _
  rw [count_vertexDisc, add_assoc]

/-- A place of `P` among those of the union. -/
noncomputable def innerPlace (z : Place P.count) : Place (withVertexDisc hsep hreg hx P).count :=
  ⟨z.1, ⟨vertexLow x z.1 + z.2.1, by
    have := z.2.2
    rw [count_withVertexDisc]
    omega⟩⟩

/-- A point of `P` among those of the union. -/
noncomputable def innerVertexPoint (p : Point P.count) :
    Point (withVertexDisc hsep hreg hx P).count :=
  innerPoint (isOuter_vertexDisc hsep hreg hx) p

/-- Different places stay different. -/
theorem innerPlace_injective : Injective (innerPlace hsep hreg hx P) := fun a b e => by
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  obtain rfl : a = b := congrArg (fun u : Place _ => u.1) e
  have : vertexLow x a + i.1 = vertexLow x a + j.1 :=
    congrArg (fun u : Place (withVertexDisc hsep hreg hx P).count => u.2.1) e
  exact Place.ext_val rfl (show i.1 = j.1 by omega)

/-- The arcs of `P` stay in the union. -/
theorem arc_innerVertexPoint (p : Point P.count) :
    (withVertexDisc hsep hreg hx P).arc (innerVertexPoint hsep hreg hx P p) =
      innerVertexPoint hsep hreg hx P (P.arc p) :=
  besideArc_innerPoint _ p

/-- The place of a point of `P`. -/
theorem place_innerVertexPoint (p : Point P.count) :
    (innerVertexPoint hsep hreg hx P p).place = innerPlace hsep hreg hx P p.place :=
  Place.ext_val rfl rfl

/-- The gap before a point of `P`. -/
theorem gapBefore_innerVertexPoint (p : Point P.count) :
    (withVertexDisc hsep hreg hx P).gapBefore (innerVertexPoint hsep hreg hx P p) =
      innerPlace hsep hreg hx P (P.gapBefore p) :=
  Place.ext_val rfl rfl

/-- **The corners of the vertex**: the first point of a tail there is joined to the last point of
the dart before it. -/
theorem arc_withVertexDisc {p q : Point (withVertexDisc hsep hreg hx P).count}
    (hp : C.vertexSetoid x p.1) (hp0 : p.2.1 = 0) (hq : C.next q.1 = p.1)
    (hq1 : q.2.1 + 1 = (withVertexDisc hsep hreg hx P).count q.1) :
    (withVertexDisc hsep hreg hx P).arc p = q := by
  have hD := isOuter_vertexDisc hsep hreg hx
  obtain ⟨e, i⟩ := p
  obtain ⟨d, j⟩ := q
  dsimp only at hp hp0 hq hq1
  obtain ⟨hh, harc⟩ := arc_vertexPoint hsep hreg hx hp
  have he : outerPoint (P := P) hD (vertexPoint hsep hreg hx hp) =
      (⟨e, i⟩ : Point (withVertexDisc hsep hreg hx P).count) := by
    refine Point.ext_val rfl ?_
    show (if 0 < vertexLow x e then 0 else P.count e + 0) = i.1
    rw [if_pos (by rw [vertexLow_of_rel hp]; omega), hp0]
  rw [← he]
  refine (besideArc_outerPoint hD _).trans ?_
  rw [harc]
  have hd : C.next.symm e = d := by rw [← hq, Equiv.symm_apply_apply]
  subst hd
  refine Point.ext_val rfl ?_
  have hc := count_vertexDisc hsep hreg hx (C.next.symm e)
  rw [Equiv.apply_symm_apply, vertexLow_of_rel hp] at hc
  have hU := count_withVertexDisc hsep hreg hx P (C.next.symm e)
  rw [Equiv.apply_symm_apply, vertexLow_of_rel hp] at hU
  show (if markCount _ _ (C.next.symm e) - 1 < vertexLow x (C.next.symm e) then _
    else P.count (C.next.symm e) + (markCount _ _ (C.next.symm e) - 1)) = j.1
  change markCount _ _ (C.next.symm e) = _ at hc
  rw [if_neg (by omega)]
  omega

/-- A gap of the union that is new: before the first point or after the last at the vertex. -/
def IsNewGap (y : Place (withVertexDisc hsep hreg hx P).count) : Prop :=
  C.vertexSetoid x y.1 ∧ y.2.1 = 0 ∨
    C.vertexSetoid x (C.next y.1) ∧ y.2.1 = (withVertexDisc hsep hreg hx P).count y.1

variable {P}

/-- A gap of `P` is not new. -/
theorem not_isNewGap_innerPlace (z : Place P.count) :
    ¬ IsNewGap hsep hreg hx P (innerPlace hsep hreg hx P z) := by
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · change C.vertexSetoid x z.1 at h₁
    change vertexLow x z.1 + z.2.1 = 0 at h₂
    rw [vertexLow_of_rel h₁] at h₂
    omega
  · change C.vertexSetoid x (C.next z.1) at h₁
    change vertexLow x z.1 + z.2.1 = (withVertexDisc hsep hreg hx P).count z.1 at h₂
    rw [count_withVertexDisc, vertexLow_of_rel h₁] at h₂
    have := z.2.2
    omega

/-- Every gap is new or one of `P`. -/
theorem isNewGap_or_innerPlace (y : Place (withVertexDisc hsep hreg hx P).count) :
    IsNewGap hsep hreg hx P y ∨
      ∃ z, innerPlace hsep hreg hx P z = y := by
  obtain ⟨d, i⟩ := y
  by_cases h : IsNewGap hsep hreg hx P ⟨d, i⟩
  · exact Or.inl h
  simp only [IsNewGap, not_or, not_and] at h
  refine Or.inr ⟨⟨d, ⟨i.1 - vertexLow x d, ?_⟩⟩, Place.ext_val rfl ?_⟩
  · have := i.2
    simp only [count_withVertexDisc] at this h
    by_cases h₁ : C.vertexSetoid x (C.next d)
    · have := h.2 h₁
      have := vertexLow_le x d
      rw [vertexLow_of_rel h₁] at *
      omega
    · rw [vertexLow_of_not h₁] at *
      omega
  · show vertexLow x d + (i.1 - vertexLow x d) = i.1
    by_cases h₁ : C.vertexSetoid x d
    · have := h.1 h₁
      rw [vertexLow_of_rel h₁]
      omega
    · rw [vertexLow_of_not h₁]
      omega

/-- **The next gap of a gap of `P` is that of `P`.** -/
theorem nextGap_innerPlace (z : Place P.count) :
    (withVertexDisc hsep hreg hx P).nextGap (innerPlace hsep hreg hx P z) =
      innerPlace hsep hreg hx P (P.nextGap z) := by
  by_cases hlt : z.2.1 < P.count z.1
  · have e : z = P.gapBefore ⟨z.1, ⟨z.2.1, hlt⟩⟩ := Place.ext_val rfl rfl
    rw [e, nextGap_gapBefore P, ← gapBefore_innerVertexPoint, nextGap_gapBefore,
      arc_innerVertexPoint, place_innerVertexPoint]
  rw [show P.nextGap z = ⟨C.next z.1, 0⟩ from dif_neg hlt]
  have hz : z.2.1 = P.count z.1 := by have := z.2.2; omega
  let U := withVertexDisc hsep hreg hx P
  by_cases hn : C.vertexSetoid x (C.next z.1)
  · have hU : U.count z.1 = P.count z.1 + vertexLow x z.1 + 1 := by
      rw [count_withVertexDisc, vertexLow_of_rel hn]
    let q : Point U.count := ⟨z.1, ⟨vertexLow x z.1 + z.2.1, by omega⟩⟩
    let p : Point U.count := ⟨C.next z.1, ⟨0, by
      rw [count_withVertexDisc, vertexLow_of_rel hn]; omega⟩⟩
    have harc : U.arc p = q := arc_withVertexDisc hsep hreg hx P hn rfl rfl (by
      show vertexLow x z.1 + z.2.1 + 1 = U.count z.1
      omega)
    rw [show innerPlace hsep hreg hx P z = U.gapBefore q from Place.ext_val rfl rfl]
    refine (nextGap_gapBefore U q).trans ?_
    rw [← harc, U.arc_arc]
    exact Place.ext_val rfl (show 0 + 1 = vertexLow x (C.next z.1) + 0 by
      rw [vertexLow_of_rel hn])
  · have hnot : ¬ (innerPlace hsep hreg hx P z).2.1 < U.count (innerPlace hsep hreg hx P z).1 := by
      show ¬ vertexLow x z.1 + z.2.1 < U.count z.1
      rw [count_withVertexDisc, vertexLow_of_not hn]
      omega
    rw [nextGap, dif_neg hnot]
    exact Place.ext_val rfl (show 0 = vertexLow x (C.next z.1) + 0 by
      rw [vertexLow_of_not hn])

/-- **The new gaps are in pairs**, each the next of the other. -/
theorem nextGap_of_isNewGap {y : Place (withVertexDisc hsep hreg hx P).count}
    (hy : IsNewGap hsep hreg hx P y) :
    IsNewGap hsep hreg hx P ((withVertexDisc hsep hreg hx P).nextGap y) ∧
      (withVertexDisc hsep hreg hx P).nextGap ((withVertexDisc hsep hreg hx P).nextGap y) = y ∧
      (withVertexDisc hsep hreg hx P).nextGap y ≠ y := by
  let U := withVertexDisc hsep hreg hx P
  have hfirst : ∀ y : Place U.count, C.vertexSetoid x y.1 → y.2.1 = 0 →
      U.nextGap y = ⟨C.next.symm y.1, Fin.last _⟩ := fun y h₁ h₂ => by
    have hpos : 0 < U.count y.1 := by rw [count_withVertexDisc, vertexLow_of_rel h₁]; omega
    let p : Point (withVertexDisc hsep hreg hx P).count := ⟨y.1, ⟨0, hpos⟩⟩
    have hlast : 0 < U.count (C.next.symm y.1) := by
      rw [count_withVertexDisc, Equiv.apply_symm_apply, vertexLow_of_rel h₁]; omega
    let q : Point U.count := ⟨C.next.symm y.1, ⟨U.count (C.next.symm y.1) - 1, by omega⟩⟩
    have harc : U.arc p = q := arc_withVertexDisc hsep hreg hx P h₁ rfl
      (Equiv.apply_symm_apply _ _)
      (show U.count (C.next.symm y.1) - 1 + 1 = U.count (C.next.symm y.1) by omega)
    rw [show y = U.gapBefore p from Place.ext_val rfl h₂]
    refine (nextGap_gapBefore U p).trans ?_
    rw [harc]
    exact Place.ext_val rfl
      (show U.count (C.next.symm y.1) - 1 + 1 = U.count (C.next.symm y.1) by omega)
  have hlast : ∀ d, U.nextGap (⟨d, Fin.last _⟩ : Place U.count) = ⟨C.next d, 0⟩ :=
    fun d => dif_neg (by simp)
  rcases hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hfirst y h₁ h₂]
    refine ⟨Or.inr ⟨by rwa [Equiv.apply_symm_apply], Fin.val_last _⟩, ?_, fun e => ?_⟩
    · rw [hlast]
      exact Place.ext_val (Equiv.apply_symm_apply _ _) h₂.symm
    · have h₀ := congrArg (fun u : Place U.count => u.2.1) e
      simp only [Fin.val_last, h₂] at h₀
      rw [count_withVertexDisc, Equiv.apply_symm_apply, vertexLow_of_rel h₁] at h₀
      omega
  · have ey : y = ⟨y.1, Fin.last _⟩ := Place.ext_val rfl (h₂.trans (Fin.val_last _).symm)
    rw [ey, hlast]
    refine ⟨Or.inl ⟨h₁, rfl⟩, ?_, fun e => ?_⟩
    · rw [hfirst _ h₁ rfl]
      exact Place.ext_val (Equiv.symm_apply_apply _ _) ((Fin.val_last _).trans
        ((congrArg U.count (Equiv.symm_apply_apply _ _)).trans (Fin.val_last _).symm))
    · have h₀ := congrArg (fun u : Place U.count => u.2.1) e
      simp only [Fin.val_last, Fin.val_zero] at h₀
      rw [count_withVertexDisc, vertexLow_of_rel h₁] at h₀
      omega

/-- The mate of a gap of `P` is that of `P`. -/
theorem mateGap_innerPlace {z : Place P.count} (hz : C.kind z.1 ≠ .glued) :
    (withVertexDisc hsep hreg hx P).mateGap (innerPlace hsep hreg hx P z) =
      innerPlace hsep hreg hx P (P.mateGap z) := by
  refine Place.ext_val rfl ?_
  show _ = vertexLow x (C.boundaryMate z.1) + (P.mateGap z).2.1
  rw [vertexLow_boundaryMate hz, val_mateGap, val_mateGap]
  show (withVertexDisc hsep hreg hx P).count z.1 - (vertexLow x z.1 + z.2.1) = _
  rw [count_withVertexDisc]
  have := z.2.2
  omega

variable {colU : Place (withVertexDisc hsep hreg hx P).count → Bool}

/-- The colour of the new gaps is that of the first. -/
theorem colour_of_isNewGap (hU : (withVertexDisc hsep hreg hx P).IsColouring colU)
    {y : Place (withVertexDisc hsep hreg hx P).count} (hy : IsNewGap hsep hreg hx P y)
    (hk : C.kind y.1 = .lake) : colU y = colU ⟨x, 0⟩ := by
  have hconst : ∀ d, C.kind d = .lake → C.vertexSetoid x d → colU ⟨d, 0⟩ = colU ⟨x, 0⟩ :=
    fun d hd h => (hU.colour_eq_of_sameCycle hsep hx
      ((vertexSetoid_iff_sameCycle hreg (by rw [hx]; decide) (by rw [hd]; decide)).1 h :)).2.1
  rcases hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [show y = ⟨y.1, 0⟩ from Place.ext_val rfl h₂]
    exact hconst _ hk h₁
  · rw [show y = ⟨y.1, Fin.last _⟩ from Place.ext_val rfl (h₂.trans (Fin.val_last _).symm),
      ← hU.corner _ hk]
    exact hconst _ ((C.kind_next _).trans hk) h₁

/-- The colour beyond the first point at the vertex is the other one. -/
theorem colour_innerPlace_zero (hU : (withVertexDisc hsep hreg hx P).IsColouring colU)
    {d : Fin C.size} (hd : C.kind d = .lake) (hv : C.vertexSetoid x d) :
    colU (innerPlace hsep hreg hx P ⟨d, 0⟩) =
      !colU ⟨x, 0⟩ := by
  let U := withVertexDisc hsep hreg hx P
  let p : Point U.count := ⟨d, ⟨0, by rw [count_withVertexDisc, vertexLow_of_rel hv]; omega⟩⟩
  rw [show innerPlace hsep hreg hx P ⟨d, 0⟩ = p.place from
      Place.ext_val rfl (show vertexLow x d + 0 = 0 + 1 by rw [vertexLow_of_rel hv]), hU.point p hd,
    colour_of_isNewGap hsep hreg hx hU (y := U.gapBefore p) (Or.inl ⟨hv, rfl⟩) hd]

/-- **The colours of `P` from those of the union.** -/
theorem exists_colouring_of_withVertexDisc
    (hU : (withVertexDisc hsep hreg hx P).IsColouring colU) :
    ∃ col, P.IsColouring col ∧ ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colU (innerPlace hsep hreg hx P z) := by
  obtain ⟨col, hseg, hcol⟩ := exists_segment_colour (P := P)
    (fun z => colU (innerPlace hsep hreg hx P z))
    fun z hz _ => by
      show colU (innerPlace hsep hreg hx P (P.mateGap z)) = colU (innerPlace hsep hreg hx P z)
      rw [← mateGap_innerPlace hsep hreg hx ((by rw [hz]; decide))]
      exact hU.apply_mateGap (x := innerPlace hsep hreg hx P z) hz
  refine ⟨col, isColouring_of_steps hseg (fun d hd => ?_) (fun p hp => ?_), hcol⟩
  · rw [hcol _ ((C.kind_next d).trans hd), hcol _ hd]
    have e := nextGap_innerPlace hsep hreg hx (P := P) ⟨d, Fin.last _⟩
    rw [show P.nextGap ⟨d, Fin.last _⟩ = (⟨C.next d, 0⟩ : Place P.count) from
      dif_neg (by simp)] at e
    rw [← e]
    exact hU.apply_nextGap (x := innerPlace hsep hreg hx P (⟨d, Fin.last _⟩ : Place P.count)) hd
  · rw [hcol _ hp, hcol (P.gapBefore p) hp, ← place_innerVertexPoint, ← gapBefore_innerVertexPoint]
    exact hU.point (innerVertexPoint hsep hreg hx P p) hp

variable {col : Place P.count → Bool}

/-- A gap of a side of `P` on the side of the union. -/
noncomputable def liftGapSide
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colU (innerPlace hsep hreg hx P z))
    (z : P.sideGaps col) : (withVertexDisc hsep hreg hx P).sideGaps colU :=
  ⟨innerPlace hsep hreg hx P z.1, z.2.1, (hcol _ z.2.1).symm.trans z.2.2⟩

/-- The next gaps on the lifted side. -/
theorem sidePerm_liftGapSide (hU : (withVertexDisc hsep hreg hx P).IsColouring colU)
    (hP : P.IsColouring col)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colU (innerPlace hsep hreg hx P z))
    (z : P.sideGaps col) :
    sidePerm hU (liftGapSide hsep hreg hx hcol z) =
      liftGapSide hsep hreg hx hcol (sidePerm hP z) :=
  Subtype.ext (by
    rw [val_sidePerm]
    show (withVertexDisc hsep hreg hx P).nextGap (innerPlace hsep hreg hx P z.1) =
      innerPlace hsep hreg hx P (sidePerm hP z).1
    rw [nextGap_innerPlace, val_sidePerm])

/-- The vertices inside a side of the union: one more when the gaps at the vertex are in it, one
fewer otherwise. -/
theorem innerVertices_withVertexDisc (hU : (withVertexDisc hsep hreg hx P).IsColouring colU)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colU (innerPlace hsep hreg hx P z)) :
    ((withVertexDisc hsep hreg hx P).innerVertices colU : ℤ) =
      P.innerVertices col + if colU ⟨x, 0⟩ then 1 else -1 := by
  classical
  have hzero : ∀ d, C.kind d = .lake → ¬ C.vertexSetoid x d →
      col ⟨d, 0⟩ = colU ⟨d, 0⟩ := fun d hd hv => by
    rw [hcol _ hd]
    exact congrArg colU (Place.ext_val rfl (show vertexLow x d + 0 = 0 by rw [vertexLow_of_not hv]))
  have hv : ∀ d, C.kind d = .lake → C.vertexSetoid x d →
      colU ⟨d, 0⟩ = colU ⟨x, 0⟩ ∧ col ⟨d, 0⟩ = !colU ⟨x, 0⟩ := fun d hd hvd =>
    ⟨colour_of_isNewGap hsep hreg hx hU (y := ⟨d, 0⟩) (Or.inl ⟨hvd, rfl⟩) hd, by
      rw [hcol _ hd, colour_innerPlace_zero hsep hreg hx hU hd hvd]⟩
  by_cases hc : colU ⟨x, 0⟩ = true
  · have h : (withVertexDisc hsep hreg hx P).innerVertices colU = P.innerVertices col + 1 := by
      refine card_classes_eq_add_one (S := fun d => C.kind d = .lake ∧ col ⟨d, 0⟩ = true)
        (S' := fun d => C.kind d = .lake ∧ colU ⟨d, 0⟩ = true) (fun d hd => ?_)
        (fun d e hd he hed => ?_) (fun d e hd hd' he he' => ?_) ⟨x, ⟨hx, hc⟩, ?_⟩
      · refine ⟨hd.1, ?_⟩
        by_cases hvd : C.vertexSetoid x d
        · rw [(hv d hd.1 hvd).1, hc]
        · rw [← hzero d hd.1 hvd]; exact hd.2
      · have hne : ¬ C.vertexSetoid x e := fun h => by
          have := hd.2
          rw [(hv d hd.1 (Setoid.trans' _ h hed)).2, hc] at this
          exact absurd this (by decide)
        exact ⟨he.1, (hzero e he.1 hne).trans he.2⟩
      · have key : ∀ d, C.kind d = .lake → colU ⟨d, 0⟩ = true →
            ¬ (C.kind d = .lake ∧ col ⟨d, 0⟩ = true) → C.vertexSetoid x d := fun d h₁ h₂ h₃ =>
          by_contra fun h => h₃ ⟨h₁, (hzero d h₁ h).trans h₂⟩
        exact Setoid.trans' _ (Setoid.symm' _ (key d hd.1 hd.2 hd'))
          (key e he.1 he.2 he')
      · intro h
        have := h.2
        rw [(hv x hx (Setoid.refl' _ x)).2, hc] at this
        exact absurd this (by decide)
    rw [if_pos hc, h]
    push_cast
    ring
  · rw [Bool.not_eq_true] at hc
    have h : P.innerVertices col = (withVertexDisc hsep hreg hx P).innerVertices colU + 1 := by
      refine card_classes_eq_add_one (S := fun d => C.kind d = .lake ∧ colU ⟨d, 0⟩ = true)
        (S' := fun d => C.kind d = .lake ∧ col ⟨d, 0⟩ = true) (fun d hd => ?_)
        (fun d e hd he hed => ?_) (fun d e hd hd' he he' => ?_) ⟨x, ⟨hx, ?_⟩, ?_⟩
      · refine ⟨hd.1, ?_⟩
        by_cases hvd : C.vertexSetoid x d
        · rw [(hv d hd.1 hvd).2, hc]; rfl
        · rw [hzero d hd.1 hvd]; exact hd.2
      · have hne : ¬ C.vertexSetoid x e := fun h => by
          have := hd.2
          rw [(hv d hd.1 (Setoid.trans' _ h hed)).1, hc] at this
          exact absurd this (by decide)
        exact ⟨he.1, (hzero e he.1 hne).symm.trans he.2⟩
      · have key : ∀ d, C.kind d = .lake → col ⟨d, 0⟩ = true →
            ¬ (C.kind d = .lake ∧ colU ⟨d, 0⟩ = true) → C.vertexSetoid x d := fun d h₁ h₂ h₃ =>
          by_contra fun h => h₃ ⟨h₁, (hzero d h₁ h).symm.trans h₂⟩
        exact Setoid.trans' _ (Setoid.symm' _ (key d hd.1 hd.2 hd'))
          (key e he.1 he.2 he')
      · rw [(hv x hx (Setoid.refl' _ x)).2, hc]; rfl
      · intro h
        rw [h.2] at hc
        exact absurd hc (by decide)
    rw [if_neg (by simp [hc]), h]
    push_cast
    ring

/-- **The Euler characteristic of a side of the union** is that of the side of `P`, more or less
one as the gaps at the vertex are in it or not. -/
theorem sideEuler_withVertexDisc (hU : (withVertexDisc hsep hreg hx P).IsColouring colU)
    (hP : P.IsColouring col)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colU (innerPlace hsep hreg hx P z)) :
    (withVertexDisc hsep hreg hx P).sideEuler colU =
      P.sideEuler col + if colU ⟨x, 0⟩ then 1 else -1 := by
  classical
  let ι := liftGapSide hsep hreg hx hcol
  have hι : Injective ι := fun a b e =>
    Subtype.ext (innerPlace_injective hsep hreg hx P (congrArg Subtype.val e))
  let σ : Perm (P.sideGaps col) := sidePerm hP
  let τ : Perm ((withVertexDisc hsep hreg hx P).sideGaps colU) := sidePerm hU
  have hsemi : ∀ z, τ (ι z) = ι (σ z) := sidePerm_liftGapSide hsep hreg hx hU hP hcol
  have hpow : ∀ (k : ℕ) z, (τ ^ k) (ι z) = ι ((σ ^ k) z) := fun k => by
    induction k with
    | zero => exact fun z => rfl
    | succ k ih => exact fun z => by rw [pow_succ', Perm.mul_apply, ih, hsemi, pow_succ']; rfl
  have hrange : ∀ {y z}, τ.SameCycle (ι z) y → ∃ w, ι w = y ∧ σ.SameCycle z w := fun {y z} h => by
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨(σ ^ k) z, (hpow k z).symm.trans hk, ⟨k, by rw [zpow_natCast]⟩⟩
  let Off := {y : (withVertexDisc hsep hreg hx P).sideGaps colU // ∀ z, ¬ τ.SameCycle y (ι z)}
  have hnew : ∀ y : Off, IsNewGap hsep hreg hx P y.1.1 := fun y => by
    refine (isNewGap_or_innerPlace hsep hreg hx y.1.1).resolve_right fun ⟨z, hz⟩ => ?_
    have hk : C.kind z.1 = .lake := by
      have := y.1.2.1
      rw [← hz] at this
      exact this
    refine y.2 ⟨z, hk, (hcol z hk).trans (hz ▸ y.1.2.2)⟩ ?_
    rw [show ι ⟨z, _⟩ = y.1 from Subtype.ext hz]
  have hoff : ∀ y : (withVertexDisc hsep hreg hx P).sideGaps colU,
      IsNewGap hsep hreg hx P y.1 → ∀ z, ¬ τ.SameCycle y (ι z) :=
    fun y hy z h => by
      obtain ⟨w, hw, -⟩ := hrange h.symm
      exact not_isNewGap_innerPlace hsep hreg hx w.1 (by
        rw [← hw] at hy
        exact hy)
  have hmem : ∀ y : Off, ∀ z, ¬ τ.SameCycle (τ y.1) (ι z) := fun y z h =>
    y.2 z (Perm.sameCycle_apply_left.1 h)
  let f : Perm Off := Involutive.toPerm (fun y => ⟨τ y.1, hmem y⟩) fun y => Subtype.ext (Subtype.ext
    (by
      show (τ (τ y.1)).1 = y.1.1
      rw [val_sidePerm, val_sidePerm]
      exact (nextGap_of_isNewGap hsep hreg hx (hnew y)).2.1))
  have hff : ∀ y, f (f y) = y := fun y =>
    (Involutive.toPerm_involutive (fun y : Off => _)) y
  have hoffcard : 2 * Nat.card (Quotient ((Perm.SameCycle.setoid τ).comap
      (Subtype.val : Off → (withVertexDisc hsep hreg hx P).sideGaps colU))) = Nat.card Off := by
    rw [← two_mul_card_cycles_of_involutive (f := f) hff fun y e =>
      (nextGap_of_isNewGap hsep hreg hx (hnew y)).2.2 ((val_sidePerm hU y.1).symm.trans
        (congrArg (fun u : Off => u.1.1) e))]
    refine congrArg (2 * ·) (Nat.card_congr (Quotient.congr (Equiv.refl _) fun y w => ?_))
    show τ.SameCycle y.1 w.1 ↔ f.SameCycle y w
    rw [sameCycle_iff_of_involutive hff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      have : ∀ k, (τ ^ k) y.1 = y.1 ∨ (τ ^ k) y.1 = (f y).1 := fun k => by
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with e | e <;> rw [e]
          · exact Or.inr rfl
          · exact Or.inl (congrArg Subtype.val (hff y))
      exact (this k).imp (fun e => Subtype.ext (hk.symm.trans e))
        fun e => Subtype.ext (hk.symm.trans e)
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.refl _ _
      · exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hF : Nat.card (Quotient ((withVertexDisc hsep hreg hx P).faceSetoid.comap
      (Subtype.val : (withVertexDisc hsep hreg hx P).sideGaps colU → _))) =
      Nat.card (Quotient (P.faceSetoid.comap (Subtype.val : P.sideGaps col → _))) +
        Nat.card (Quotient ((Perm.SameCycle.setoid τ).comap
          (Subtype.val : Off → (withVertexDisc hsep hreg hx P).sideGaps colU))) := by
    rw [card_faces_eq hU, card_faces_eq hP]
    exact card_quotient_eq_add_off (Perm.SameCycle.setoid τ) (Perm.SameCycle.setoid σ) ι
      fun a b => ⟨fun h => by
        obtain ⟨w, hw, hs⟩ := hrange h
        exact hι hw ▸ hs, fun h => by
        obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
        exact ⟨k, by rw [zpow_natCast, hpow]⟩⟩
  have hE := two_mul_card_segments hU hsep
  have hE' := two_mul_card_segments hP hsep
  have hcard : Nat.card ((withVertexDisc hsep hreg hx P).sideGaps colU) =
      Nat.card (P.sideGaps col) + Nat.card Off := by
    rw [← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim ι Subtype.val) ⟨?_, fun y => ?_⟩).symm
    · rintro (a | a) (b | b) e
      · exact congrArg Sum.inl (hι e)
      · exact absurd (show τ.SameCycle b.1 (ι a) by rw [← (show ι a = b.1 from e)]) (b.2 a)
      · exact absurd (show τ.SameCycle a.1 (ι b) by rw [(show a.1 = ι b from e)]) (a.2 b)
      · exact congrArg Sum.inr (Subtype.ext e)
    · rcases isNewGap_or_innerPlace hsep hreg hx y.1 with hy | ⟨z, hz⟩
      · exact ⟨.inr ⟨y, hoff y hy⟩, rfl⟩
      · have hk : C.kind z.1 = .lake := by
          have := y.2.1
          rw [← hz] at this
          exact this
        exact ⟨.inl ⟨z, hk, (hcol z hk).trans (hz ▸ y.2.2)⟩, Subtype.ext hz⟩
  have hV := innerVertices_withVertexDisc hsep hreg hx hU hcol
  simp only [sideEuler]
  rw [hV, hF]
  push_cast
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
