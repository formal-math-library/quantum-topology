/-
A disc banded to the disc round a vertex at the end of one of its edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveBand
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.LakeData
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.VertexUnion
import Canon.Lemmas.NormalSurfaces.Knottedness.NearBand
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact

/-!
# A vertex disc added to a disc

The disc round a vertex is put beside a disc and banded to its first point on an edge of a lake at
the vertex. The result is a disc. A side of it gives one of the old disc of the same Euler
characteristic. When at most two marked ends are at the vertex and the old disc meets one of them,
a trivial boundary gives a trivial one.

## Main definitions

* `PatternedComplex.Pattern.IsVertexAdded`: what the new surface is in the lakes.

## Main results

* `PatternedComplex.Pattern.isDisc_bandPair_beside`: two discs banded in a lake are a disc.
* `PatternedComplex.Pattern.IsDisc.exists_vertexAdded`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

/-- `T` has, besides the points of `P`, one at every end at the vertex of `x`; the first two points
of `x` are joined and the last point before it takes the place of the first of `P` there. -/
structure IsVertexAdded (T P : C.Pattern) (x : Fin C.size) : Prop where
  /-- A point at every end at the vertex is added. -/
  count : ∀ d, T.count d = P.count d + vertexLow x d + vertexLow x (C.next d)
  /-- The first two points of `x` are joined. -/
  arc_first : ∀ p q : Point T.count, p.1 = x → p.2.1 = 0 → q.1 = x → q.2.1 = 1 → T.arc p = q
  /-- The last point before `x` goes where the first of `P` went. -/
  arc_last : ∀ (a : Point P.count) (p : Point T.count), a.1 = x → a.2.1 = 0 → C.next p.1 = x →
    p.2.1 + 1 = T.count p.1 →
    (T.arc p).1 = (P.arc a).1 ∧ (T.arc p).2.1 = vertexLow x (P.arc a).1 + (P.arc a).2.1

variable {P : C.Pattern} {x : Fin C.size}

/-- **Two discs beside each other banded in a lake are a disc.** -/
theorem isDisc_bandPair_beside {P D : C.Pattern} {lo : Fin C.size → ℕ} (hD : D.IsOuter lo)
    (hP : P.IsDisc) (hDdisc : D.IsDisc) {a₀ : Point P.count} {b₀ : Point D.count}
    {p q : Point (beside hD P).count} (hd : p.1 = q.1) (hi : q.2.1 = p.2.1 + 1)
    (ha : (beside hD P).arc p ≠ q) (hk : C.kind p.1 = .lake) (ep : outerPoint hD b₀ = p)
    (eq : innerPoint hD a₀ = q) : (bandPair hd hi ha).IsDisc := by
  let U := beside hD P
  let T := bandPair hd hi ha
  have hb := U.isBandable_of_succ hd hi ha
  have hkp : C.kind p.1 ≠ .glued := ne_glued_of_lake hk
  have hnot : ¬ FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint p q := by
    rw [← ep, ← eq]
    exact not_flagSetoid_beside hD a₀ b₀
  obtain ⟨v₁, -⟩ := arc_band_of_lake hb hkp
  -- the band is a disc
  have hj : FlagSurface.flagSetoid T.arc T.flipPoint T.gluePoint p (U.arc p) :=
    flagSetoid_of_sameCurve (sameCurve_band_of_not hb hkp fun e =>
      hnot (flagSetoid_of_sameCurve e)).1
  have hpq : FlagSurface.flagSetoid T.arc T.flipPoint T.gluePoint p q := by
    have := FlagSurface.flagSetoid_apply₀ T.arc T.flipPoint T.gluePoint p
    rwa [show T.arc p = q from v₁] at this
  have hin : ∀ a b : Point P.count,
      FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (innerPoint hD a)
      (innerPoint hD b) := fun a b =>
    FlagSurface.flagSetoid_le
      (r := (FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint).comap
        (innerPoint hD))
      (fun z => by
        show FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (innerPoint hD z) _
        rw [← besideArc_innerPoint]
        exact FlagSurface.flagSetoid_apply₀ U.arc U.flipPoint U.gluePoint _)
      (fun z => by
        show FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (innerPoint hD z)
          (innerPoint hD (P.flipPoint z))
        rw [← (flipPoint_beside hD).1]
        exact FlagSurface.flagSetoid_apply₁ _ _ _ _)
      (fun z => by
        show FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (innerPoint hD z)
          (innerPoint hD (P.gluePoint z))
        rw [← (gluePoint_beside hD).1]
        exact FlagSurface.flagSetoid_apply₂ _ _ _ _)
      (hP.1.flags a b)
  have hout : ∀ a b : Point D.count,
      FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (outerPoint hD a) (outerPoint hD b) :=
    fun a b =>
    FlagSurface.flagSetoid_le
      (r := (FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint).comap (outerPoint hD))
      (fun z => by
        show FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (outerPoint hD z) _
        rw [← besideArc_outerPoint]
        exact FlagSurface.flagSetoid_apply₀ U.arc U.flipPoint U.gluePoint _)
      (fun z => by
        show FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (outerPoint hD z) _
        rw [← (flipPoint_beside hD).2]
        exact FlagSurface.flagSetoid_apply₁ _ _ _ _)
      (fun z => by
        show FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint (outerPoint hD z) _
        rw [← (gluePoint_beside hD).2]
        exact FlagSurface.flagSetoid_apply₂ _ _ _ _)
      (hDdisc.1.flags a b)
  have hconn : T.IsConnected := by
    have hall : ∀ y : Point U.count,
        FlagSurface.flagSetoid T.arc T.flipPoint T.gluePoint p y := fun y => by
      have key : ∀ {u w : Point U.count},
          FlagSurface.flagSetoid U.arc U.flipPoint U.gluePoint u w →
          FlagSurface.flagSetoid T.arc T.flipPoint T.gluePoint p u →
          FlagSurface.flagSetoid T.arc T.flipPoint T.gluePoint p w := fun {u w} h hu => by
        rcases flagSetoid_band_cases hb hkp h with e | ⟨-, e | e⟩
        exacts [Setoid.trans' _ hu e, e, Setoid.trans' _ hj e]
      obtain ⟨a | b, rfl⟩ := (besideEquiv hD).surjective y
      · exact key (by rw [← eq]; exact hin a₀ a) hpq
      · exact key (by rw [← ep]; exact hout b₀ b) (Setoid.refl' _ p)
    exact isConnected_of_flags fun a b => Setoid.trans' _ (Setoid.symm' _ (hall a)) (hall b)
  refine ⟨hconn, ?_, p, hk⟩
  show T.eulerChar = 1
  have hle := cost_band_le_of_not_connected hb hkp hnot
  change T.cost ≤ U.cost at hle
  have hUd : U.doubleDefect = 0 := by
    show (beside hD P).doubleDefect = 0
    rw [doubleDefect_beside, hP.hasDiscBoundary.defect, hDdisc.hasDiscBoundary.defect, add_zero]
  have hnn := T.doubleDefect_nonneg
  have hcost := cost_eq_of_isConnected hconn (p := p) hkp
  have hcr : T.crossings = U.crossings := rfl
  rw [cost] at hcost
  rw [cost, cost, hUd, hcr] at hle
  omega

/-- A branch is away from a vertex with two marked ends, and stays one when the other tails keep
their marks. -/
theorem isBranch_of_markedTail_iff {T : C.Pattern} {col : Place P.count → Bool}
    {colT : Place T.count → Bool} {m₁ m₂ : Fin C.size}
    (hmarks : ∀ d, C.mark d = true → C.kind d = .lake → C.vertexSetoid x d → d = m₁ ∨ d = m₂)
    (htail : ∀ d, ¬ C.vertexSetoid x d → (P.IsMarkedTail col d ↔ T.IsMarkedTail colT d)) :
    ∀ u, P.IsBranch col u → T.IsBranch colT u := by
  classical
  intro u hu
  have hnv : ¬ C.vertexSetoid x u := fun h => by
    let f : {e // P.IsMarkedTail col e ∧ C.vertexSetoid u e} → Bool := fun e =>
      decide (e.1 = m₁)
    have hf : Injective f := fun a b e => by
      have ha' := hmarks _ a.2.1.1 a.2.1.2.1 (Setoid.trans' _ h a.2.2)
      have hb' := hmarks _ b.2.1.1 b.2.1.2.1 (Setoid.trans' _ h b.2.2)
      refine Subtype.ext ?_
      by_cases c : a.1 = m₁
      · rw [c, of_decide_eq_true (e.symm.trans (decide_eq_true c))]
      · have c' : b.1 ≠ m₁ := fun c' =>
          c (of_decide_eq_true (e.trans (decide_eq_true c')))
        rw [ha'.resolve_left c, hb'.resolve_left c']
    have hle := hu.2.trans (Nat.card_le_card_of_injective f hf)
    simp at hle
  refine ⟨(htail u hnv).1 hu.1, hu.2.trans_eq (Nat.card_congr (Equiv.subtypeEquivRight
    fun e => ?_))⟩
  exact and_congr_left fun h => htail e fun hv => hnv (Setoid.trans' _ hv (Setoid.symm' _ h))

/-- A closed row of marks off the surface avoids a vertex whose marked ends are two, one of them
crossed. -/
theorem not_vertexSetoid_of_even {A : Set (Fin C.size)} {col : Place P.count → Bool}
    {m₁ m₂ : Fin C.size}
    (hmarks : ∀ d, C.mark d = true → C.kind d = .lake → C.vertexSetoid x d → d = m₁ ∨ d = m₂)
    (hm : 0 < P.count m₁) (hA : ∀ d ∈ A, P.IsMarkedTail col d ∧ P.count d = 0)
    (hev : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) :
    ∀ d ∈ A, ¬ C.vertexSetoid x d := by
  intro d hdA h
  have key : ∀ e ∈ A, C.vertexSetoid x e → e = m₂ := fun e he hv =>
    (hmarks e (hA e he).1.1 (hA e he).1.2.1 hv).resolve_left fun c => by
      have := (hA e he).2
      rw [c] at this
      omega
  have h1 : Nat.card {e // e ∈ A ∧ C.vertexSetoid d e} = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext
      ((key _ a.2.1 (Setoid.trans' _ h a.2.2)).trans
        (key _ b.2.1 (Setoid.trans' _ h b.2.2)).symm)⟩, ⟨d, hdA, Setoid.refl' _ d⟩⟩
  have := hev d hdA
  rw [h1] at this
  exact absurd this (by decide)

/-- Forgetting the vertex disc: the old gaps stay and the new ones go above the first point. -/
private theorem exists_forget_gaps (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hx : C.kind x = .lake) (hpos : 0 < P.count x)
    {p q : Point (withVertexDisc hsep hreg hx P).count} (hp₀ : p.1 = x) (hp : p.2.1 = 0)
    (hq : q = innerVertexPoint hsep hreg hx P ⟨x, ⟨0, hpos⟩⟩)
    (hd : p.1 = q.1) (hi : q.2.1 = p.2.1 + 1) (ha : (withVertexDisc hsep hreg hx P).arc p ≠ q)
    {colT : Place (withVertexDisc hsep hreg hx P).count → Bool} {col : Place P.count → Bool}
    (hU : (withVertexDisc hsep hreg hx P).IsColouring colT)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colT (innerPlace hsep hreg hx P z)) :
    ∃ g : (bandPair hd hi ha).sideGaps colT → P.sideGaps col,
      (∀ y z, innerPlace hsep hreg hx P z.1 = y.1 → g y = z) ∧
        ∀ y, IsNewGap hsep hreg hx P y.1 →
          (g y).1 = Point.place (⟨x, ⟨0, hpos⟩⟩ : Point P.count) := by
  let U := withVertexDisc hsep hreg hx P
  let T := bandPair hd hi ha
  let a₀ : Point P.count := ⟨x, ⟨0, hpos⟩⟩
  have hk : C.kind p.1 = .lake := by rw [hp₀]; exact hx
  have hbefore : U.gapBefore p = ⟨x, 0⟩ := Place.ext_val hp₀ hp
  have hplace : q.place = innerPlace hsep hreg hx P a₀.place :=
    hq ▸ place_innerVertexPoint hsep hreg hx P a₀
  have hnewc : ∀ y : T.sideGaps colT, IsNewGap hsep hreg hx P y.1 → col a₀.place = true := by
    intro y hy
    have hc : colT (⟨x, 0⟩ : Place U.count) = true :=
      (colour_of_isNewGap hsep hreg hx hU hy y.2.1).symm.trans y.2.2
    rw [hcol a₀.place hx, ← hplace, (colours_bandPair hd hi hk hU).1, hbefore, hc]
  have hcase : ∀ y : T.sideGaps colT, ∃ z : P.sideGaps col,
      innerPlace hsep hreg hx P z.1 = y.1 ∨ IsNewGap hsep hreg hx P y.1 ∧ z.1 = a₀.place := by
    intro y
    rcases isNewGap_or_innerPlace hsep hreg hx y.1 with hy | ⟨z, hz⟩
    · exact ⟨⟨a₀.place, hx, hnewc y hy⟩, Or.inr ⟨hy, rfl⟩⟩
    · have hkz : C.kind z.1 = .lake := by
        have := y.2.1
        rw [← hz] at this
        exact this
      exact ⟨⟨z, hkz, (hcol z hkz).trans (hz ▸ y.2.2)⟩, Or.inl hz⟩
  choose g hg using hcase
  have hgin : ∀ (y : T.sideGaps colT) (z : P.sideGaps col),
      innerPlace hsep hreg hx P z.1 = y.1 → g y = z := fun y z hz => by
    rcases hg y with h | ⟨h, -⟩
    · exact Subtype.ext (innerPlace_injective hsep hreg hx P (h.trans hz.symm))
    · exact absurd h (hz ▸ not_isNewGap_innerPlace hsep hreg hx z.1)
  have hgnew : ∀ y : T.sideGaps colT, IsNewGap hsep hreg hx P y.1 → (g y).1 = a₀.place :=
    fun y hy => by
      rcases hg y with h | ⟨-, h⟩
      · exact absurd hy (h ▸ not_isNewGap_innerPlace hsep hreg hx (g y).1)
      · exact h
  exact ⟨g, hgin, hgnew⟩

/-- Forgetting the vertex disc keeps mates joined. -/
private theorem sideJoined_forget_mate (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hx : C.kind x = .lake) {p q : Point (withVertexDisc hsep hreg hx P).count}
    (hd : p.1 = q.1) (hi : q.2.1 = p.2.1 + 1) (ha : (withVertexDisc hsep hreg hx P).arc p ≠ q)
    {a₀ : Point P.count}
    {colT : Place (withVertexDisc hsep hreg hx P).count → Bool} {col : Place P.count → Bool}
    (hcolP : P.IsColouring col)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colT (innerPlace hsep hreg hx P z))
    {g : (bandPair hd hi ha).sideGaps colT → P.sideGaps col}
    (hgin : ∀ y z, innerPlace hsep hreg hx P z.1 = y.1 → g y = z)
    (hgnew : ∀ y, IsNewGap hsep hreg hx P y.1 → (g y).1 = a₀.place)
    {y y' : (bandPair hd hi ha).sideGaps colT}
    (hyy : y'.1 = (withVertexDisc hsep hreg hx P).mateGap y.1) :
    P.SideJoined col (g y) (g y') := by
  let U := withVertexDisc hsep hreg hx P
  rcases isNewGap_or_innerPlace hsep hreg hx y.1 with hy | ⟨z, hz⟩
  · rcases isNewGap_or_innerPlace hsep hreg hx y'.1 with hy' | ⟨z', hz'⟩
    · rw [show g y' = g y from Subtype.ext ((hgnew y' hy').trans (hgnew y hy).symm)]
      exact Relation.EqvGen.refl _
    · exfalso
      have hk' : C.kind z'.1 ≠ .glued := ne_glued_of_lake (by
        have := y'.2.1
        rw [← hz'] at this
        exact this)
      have e : innerPlace hsep hreg hx P (P.mateGap z') = y.1 := by
        rw [← mateGap_innerPlace hsep hreg hx hk', hz', hyy]
        exact U.mateGap_mateGap y.1
      exact not_isNewGap_innerPlace hsep hreg hx _ (e ▸ hy)
  · have hkz : C.kind z.1 = .lake := by
      have := y.2.1
      rw [← hz] at this
      exact this
    let w : P.sideGaps col := ⟨z, hkz, (hcol z hkz).trans (hz ▸ y.2.2)⟩
    rw [hgin y w hz, hgin y' (sideMate hcolP hsep w) (by
      rw [hyy, ← hz]
      exact (mateGap_innerPlace hsep hreg hx (ne_glued_of_lake hkz)).symm)]
    exact sideJoined_sideMate hcolP hsep w

/-- Forgetting the vertex disc keeps neighbours along the rim joined. -/
private theorem sideJoined_forget_next (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hx : C.kind x = .lake) (hpos : 0 < P.count x)
    (hpU : 0 < (withVertexDisc hsep hreg hx P).count x)
    (hd : (⟨x, ⟨0, hpU⟩⟩ : Point (withVertexDisc hsep hreg hx P).count).1 =
      (innerVertexPoint hsep hreg hx P ⟨x, ⟨0, hpos⟩⟩).1)
    (hi : (innerVertexPoint hsep hreg hx P ⟨x, ⟨0, hpos⟩⟩).2.1 =
      (⟨x, ⟨0, hpU⟩⟩ : Point (withVertexDisc hsep hreg hx P).count).2.1 + 1)
    (ha : (withVertexDisc hsep hreg hx P).arc ⟨x, ⟨0, hpU⟩⟩ ≠
      innerVertexPoint hsep hreg hx P ⟨x, ⟨0, hpos⟩⟩)
    {colT : Place (withVertexDisc hsep hreg hx P).count → Bool} {col : Place P.count → Bool}
    (hcolT : (bandPair hd hi ha).IsColouring colT) (hcolP : P.IsColouring col)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colT (innerPlace hsep hreg hx P z))
    {g : (bandPair hd hi ha).sideGaps colT → P.sideGaps col}
    (hgin : ∀ y z, innerPlace hsep hreg hx P z.1 = y.1 → g y = z)
    (hgnew : ∀ y, IsNewGap hsep hreg hx P y.1 →
      (g y).1 = Point.place (⟨x, ⟨0, hpos⟩⟩ : Point P.count))
    (y : (bandPair hd hi ha).sideGaps colT) :
    P.SideJoined col (g y) (g (sidePerm hcolT y)) := by
  have hU₀ := count_withVertexDisc hsep hreg hx P
  have hLx : vertexLow x x = 1 := vertexLow_of_rel (Setoid.refl' _ x)
  let U := withVertexDisc hsep hreg hx P
  let T := bandPair hd hi ha
  let a₀ : Point P.count := ⟨x, ⟨0, hpos⟩⟩
  let p : Point U.count := ⟨x, ⟨0, hpU⟩⟩
  let q := innerVertexPoint hsep hreg hx P a₀
  have harcq : U.arc q = innerVertexPoint hsep hreg hx P (P.arc a₀) :=
    arc_innerVertexPoint hsep hreg hx P a₀
  have hplace : q.place = innerPlace hsep hreg hx P a₀.place :=
    place_innerVertexPoint hsep hreg hx P a₀
  have hk : C.kind p.1 = .lake := hx
  have hp₁ : p.place = innerPlace hsep hreg hx P ⟨x, 0⟩ :=
    Place.ext_val rfl (show 0 + 1 = vertexLow x x + 0 by omega)
  have hq₁ : U.gapBefore (U.arc q) = innerPlace hsep hreg hx P (P.gapBefore (P.arc a₀)) := by
    rw [harcq]
    exact gapBefore_innerVertexPoint hsep hreg hx P _
  have hnext : C.next (C.next.symm x) = x := Equiv.apply_symm_apply _ _
  have hl : vertexLow x (C.next.symm x) + P.count (C.next.symm x) + 1 =
      U.count (C.next.symm x) := by
    rw [hU₀, hnext, hLx]
    omega
  have harcp' : U.arc p = ⟨C.next.symm x,
      ⟨vertexLow x (C.next.symm x) + P.count (C.next.symm x), by omega⟩⟩ :=
    arc_withVertexDisc hsep hreg hx P (Setoid.refl' _ x) rfl hnext hl
  have hp₂ : U.gapBefore (U.arc p) =
      innerPlace hsep hreg hx P ⟨C.next.symm x, Fin.last _⟩ := by
    rw [harcp']
    exact Place.ext_val rfl rfl
  obtain ⟨n₁, n₂, n₃, n₄⟩ := nextGap_bandPair hd hi ha hk
  set y' := sidePerm hcolT y
  have hv : y'.1 = T.nextGap y.1 := val_sidePerm _ y
  rcases isNewGap_or_innerPlace hsep hreg hx y.1 with hy | ⟨z, hz⟩
  · have hz₀ : (g y').1 = a₀.place := by
      by_cases h₁ : y.1 = U.gapBefore p
      · rw [h₁, n₁, hplace] at hv
        rw [hgin y' (g y) (by rw [hgnew y hy]; exact hv.symm), hgnew y hy]
      refine hgnew y' ?_
      have hne : ∀ z', y.1 ≠ innerPlace hsep hreg hx P z' := fun z' e =>
        not_isNewGap_innerPlace hsep hreg hx z' (e ▸ hy)
      rw [hv, nextGap_bandPair_of_ne hd hi ha hk h₁ (hp₁ ▸ hne _) (hp₂ ▸ hne _)
        (hq₁ ▸ hne _)]
      exact (nextGap_of_isNewGap hsep hreg hx hy).1
    rw [show g y' = g y from Subtype.ext (hz₀.trans (hgnew y hy).symm)]
    exact Relation.EqvGen.refl _
  · have hkz : C.kind z.1 = .lake := by
      have := y.2.1
      rw [← hz] at this
      exact this
    let w : P.sideGaps col := ⟨z, hkz, (hcol z hkz).trans (hz ▸ y.2.2)⟩
    rw [hgin y w hz]
    have step : ∀ u : P.sideGaps col, (sidePerm hcolP u).1 = P.nextGap u.1 :=
      val_sidePerm hcolP
    have hnone : y.1 ≠ U.gapBefore p := fun e =>
      not_isNewGap_innerPlace hsep hreg hx z
        (hz.trans e ▸ Or.inl ⟨Setoid.refl' _ x, rfl⟩)
    by_cases h₂ : y.1 = p.place
    · rw [h₂, n₂] at hv
      rw [show g y' = g y from congrArg g (Subtype.ext (hv.trans h₂.symm)), hgin y w hz]
      exact Relation.EqvGen.refl _
    by_cases h₃ : y.1 = U.gapBefore (U.arc p)
    · rw [h₃, n₃, harcq, place_innerVertexPoint] at hv
      have e := innerPlace_injective hsep hreg hx P (hz.trans (h₃.trans hp₂))
      have e₁ : (sidePerm hcolP w).1 = P.gapBefore a₀ := by
        rw [step, show w.1 = z from rfl, e, nextGap, dif_neg (by simp)]
        exact Place.ext_val (Equiv.apply_symm_apply _ _) rfl
      rw [hgin y' (sidePerm hcolP (sidePerm hcolP w)) (by
        rw [hv, step, e₁, nextGap_gapBefore])]
      exact Relation.EqvGen.trans _ _ _ (sideJoined_sidePerm hcolP w)
        (sideJoined_sidePerm hcolP _)
    by_cases h₄ : y.1 = U.gapBefore (U.arc q)
    · rw [h₄, n₄] at hv
      have e := innerPlace_injective hsep hreg hx P (hz.trans (h₄.trans hq₁))
      have hnew : IsNewGap hsep hreg hx P y'.1 := by
        have hc₁ : C.next (U.arc p).1 = x ∧ (U.arc p).2.1 + 1 = U.count (U.arc p).1 := by
          rw [harcp']
          exact ⟨hnext, hl⟩
        rw [hv]
        refine Or.inr ⟨?_, hc₁.2⟩
        show C.vertexSetoid x (C.next (U.arc p).1)
        rw [hc₁.1]
      rw [show g y' = sidePerm hcolP w from Subtype.ext ((hgnew y' hnew).trans (by
        rw [step, show w.1 = z from rfl, e, nextGap_gapBefore, P.arc_arc]))]
      exact sideJoined_sidePerm hcolP w
    rw [hgin y' (sidePerm hcolP w) (by
      rw [hv, nextGap_bandPair_of_ne hd hi ha hk hnone h₂ h₃ h₄, ← hz, step]
      exact (nextGap_innerPlace hsep hreg hx z).symm)]
    exact sideJoined_sidePerm hcolP w

/-- **A connected side of the band gives a connected side of the old surface.** -/
theorem sideJoined_of_bandVertex (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hx : C.kind x = .lake) {a₀ : Point P.count} (ha₁ : a₀.1 = x) (ha₀ : a₀.2.1 = 0)
    {p q : Point (withVertexDisc hsep hreg hx P).count} (hp₀ : p.1 = x) (hp : p.2.1 = 0)
    (hd : p.1 = q.1) (hi : q.2.1 = p.2.1 + 1) (ha : (withVertexDisc hsep hreg hx P).arc p ≠ q)
    {colT : Place (withVertexDisc hsep hreg hx P).count → Bool} {col : Place P.count → Bool}
    (hcolT : (bandPair hd hi ha).IsColouring colT)
    (hconn : ∀ z w, (bandPair hd hi ha).SideJoined colT z w) (hcolP : P.IsColouring col)
    (hcol : ∀ z : Place P.count, C.kind z.1 = .lake →
      col z = colT (innerPlace hsep hreg hx P z)) (z w : P.sideGaps col) :
    P.SideJoined col z w := by
  have hU₀ := count_withVertexDisc hsep hreg hx P
  have hLx : vertexLow x x = 1 := vertexLow_of_rel (Setoid.refl' _ x)
  let U := withVertexDisc hsep hreg hx P
  let T := bandPair hd hi ha
  have hpos : 0 < P.count x := by
    have := a₀.2.2
    have := congrArg P.count ha₁
    omega
  obtain rfl : a₀ = ⟨x, ⟨0, hpos⟩⟩ := Point.ext_val ha₁ ha₀
  have hpU : 0 < U.count x := by rw [hU₀, hLx]; omega
  obtain rfl : p = ⟨x, ⟨0, hpU⟩⟩ := Point.ext_val hp₀ hp
  obtain rfl : q = innerVertexPoint hsep hreg hx P ⟨x, ⟨0, hpos⟩⟩ :=
    Point.ext_val hd.symm (hi.trans (show 0 + 1 = vertexLow x x + 0 by omega))
  have hU : U.IsColouring colT := (isColouring_bandPair_iff hd hi ha).1 hcolT
  have hlift : ∀ z : P.sideGaps col,
      C.kind z.1.1 = .lake ∧ colT (innerPlace hsep hreg hx P z.1) = true :=
    fun z => ⟨z.2.1, (hcol _ z.2.1).symm.trans z.2.2⟩
  obtain ⟨g, hgin, hgnew⟩ :=
    exists_forget_gaps hsep hreg hx hpos rfl rfl rfl hd hi ha hU hcol
  refine sideJoined_of_map hcolT hconn g
    (fun y y' hyy => sideJoined_forget_mate hsep hreg hx hd hi ha hcolP hcol hgin hgnew hyy)
    (fun y => sideJoined_forget_next hsep hreg hx hpos hpU hd hi ha hcolT hcolP hcol hgin hgnew y)
    (fun z => ⟨⟨innerPlace hsep hreg hx P z.1, hlift z⟩, ?_⟩) z w
  have e : g ⟨innerPlace hsep hreg hx P z.1, hlift z⟩ = z := hgin _ z rfl
  exact e.symm ▸ Relation.EqvGen.refl z

/-- **A disc with a vertex disc banded to it**: a disc, whose trivial boundary gives one of the old
disc when at most two marked ends are at the vertex and the old disc crosses one of them. -/
theorem IsDisc.exists_vertexAdded (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hlinks : C.HasDiscLinks) (hP : P.IsDisc) (hx : C.kind x = .lake) (hpos : 0 < P.count x)
    {m₁ m₂ : Fin C.size}
    (hmarks : ∀ d, C.mark d = true → C.kind d = .lake → C.vertexSetoid x d → d = m₁ ∨ d = m₂)
    (hm : 0 < P.count m₁) :
    ∃ T : C.Pattern, T.IsDisc ∧ T.IsVertexAdded P x ∧
      (T.HasTrivialBoundary → P.HasTrivialBoundary) := by
  classical
  set hD := isOuter_vertexDisc hsep hreg hx
  have hU₀ := count_withVertexDisc hsep hreg hx P
  have hLx : vertexLow x x = 1 := vertexLow_of_rel (Setoid.refl' _ x)
  let U := withVertexDisc hsep hreg hx P
  let a₀ : Point P.count := ⟨x, ⟨0, hpos⟩⟩
  let q₀ := vertexPoint hsep hreg hx (Setoid.refl' _ x)
  let p : Point U.count := ⟨x, ⟨0, by rw [hU₀, hLx]; omega⟩⟩
  let q : Point U.count := ⟨x, ⟨1, by rw [hU₀, hLx]; omega⟩⟩
  have ep : outerPoint (P := P) hD q₀ = p := Point.ext_val rfl (by
    show (if 0 < vertexLow x x then 0 else P.count x + 0) = 0
    rw [if_pos (by omega)])
  have eq : innerVertexPoint hsep hreg hx P a₀ = q :=
    Point.ext_val rfl (show vertexLow x x + 0 = 1 by omega)
  have hinne : ∀ (a : Point P.count) (b : Point (vertexDisc hsep hreg hx).count),
      innerVertexPoint hsep hreg hx P a ≠ outerPoint (P := P) hD b := fun a b e =>
    Sum.inl_ne_inr ((besideEquiv hD).injective (a₁ := Sum.inl a) (a₂ := Sum.inr b) e)
  have harcp : U.arc p = outerPoint (P := P) hD ((vertexDisc hsep hreg hx).arc q₀) := by
    rw [← ep]
    exact besideArc_outerPoint hD q₀
  have harcq : U.arc q = innerVertexPoint hsep hreg hx P (P.arc a₀) := by
    rw [← eq]
    exact arc_innerVertexPoint hsep hreg hx P a₀
  have ha : U.arc p ≠ q := fun e => hinne a₀ _ (eq.trans (e.symm.trans harcp))
  have hd : p.1 = q.1 := rfl
  have hi : q.2.1 = p.2.1 + 1 := rfl
  have hb := U.isBandable_of_succ hd hi ha
  let T := bandPair hd hi ha
  have hk : C.kind p.1 = .lake := hx
  have hkp : C.kind p.1 ≠ .glued := ne_glued_of_lake hx
  obtain ⟨v₁, v₃⟩ := arc_band_of_lake hb hkp
  have hDdisc : (vertexDisc hsep hreg hx).IsDisc :=
    (isExact_vertexDisc hsep hreg hx hlinks).isDisc (isConnected_vertexDisc hsep hreg hx)
      ⟨q₀, hx⟩
  have hdisc : T.IsDisc := isDisc_bandPair_beside hD hP hDdisc hd hi ha hk ep eq
  refine ⟨T, hdisc, ⟨fun d => hU₀ d, fun p' q' h₁ h₂ h₃ h₄ => ?_,
    fun a p' h₁ h₂ h₃ h₄ => ?_⟩, ?_⟩
  · obtain rfl : p' = p := Point.ext_val h₁ h₂
    obtain rfl : q' = q := Point.ext_val h₃ h₄
    exact v₁
  · obtain rfl : a = a₀ := Point.ext_val h₁ h₂
    have e : U.arc p = p' := arc_withVertexDisc hsep hreg hx P (Setoid.refl' _ x) rfl h₃ h₄
    have e' : T.arc p' = innerVertexPoint hsep hreg hx P (P.arc a₀) :=
      (congrArg T.arc e.symm).trans (v₃.trans harcq)
    exact ⟨congrArg (fun u : Point U.count => u.1) e',
      congrArg (fun u : Point U.count => u.2.1) e'⟩
  -- a trivial side of the band gives one of the old disc
  rintro ⟨colT, hT⟩
  have hU : U.IsColouring colT := (isColouring_bandPair_iff hd hi ha).1 hT.isColouring
  obtain ⟨col, hcolP, hcol⟩ := exists_colouring_of_withVertexDisc hsep hreg hx hU
  have hbefore : U.gapBefore p = ⟨x, 0⟩ := Place.ext_val rfl rfl
  have hjoined := sideJoined_of_bandVertex hsep hreg hx (a₀ := a₀) rfl rfl rfl rfl hd hi ha
    hT.isColouring (isDiscSide_iff.1 hT.isDiscSide).1 hcolP hcol
  have hzero : ∀ d, C.kind d = .lake → ¬ C.vertexSetoid x d →
      col ⟨d, 0⟩ = colT ⟨d, 0⟩ := fun d hd hv => by
    rw [hcol _ hd]
    exact congrArg colT (Place.ext_val rfl (show vertexLow x d + 0 = 0 by
      rw [vertexLow_of_not hv]))
  have htail : ∀ d, ¬ C.vertexSetoid x d → (P.IsMarkedTail col d ↔ T.IsMarkedTail colT d) :=
    fun d hv => and_congr_right fun _ => and_congr_right fun hd => by rw [hzero d hd hv]
  refine ⟨col, hcolP, isDiscSide_iff.2 ⟨hjoined, ?_⟩, fun d e hd' he => ?_, fun A hA hev => ?_⟩
  · have hone : T.sideEuler colT = 1 := (isDiscSide_iff.1 hT.isDiscSide).2
    have h₁ : U.sideEuler colT =
        T.sideEuler colT + if colT (⟨x, 0⟩ : Place U.count) then 1 else -1 := by
      rw [← hbefore]
      exact sideEuler_band hd hi ha hk hU
    have h₂ : U.sideEuler colT =
        P.sideEuler col + if colT (⟨x, 0⟩ : Place U.count) then 1 else -1 :=
      sideEuler_withVertexDisc hsep hreg hx hU hcolP hcol
    omega
  · have hbr := isBranch_of_markedTail_iff hmarks htail
    exact hT.branch_unique d e (hbr d hd') (hbr e he)
  · have hnv := not_vertexSetoid_of_even hmarks hm (fun d hd => ⟨(hA d hd).1, (hA d hd).2.1⟩) hev
    refine hT.no_circle A (fun d hdA => ?_) hev
    obtain ⟨hmk, hc, e, heA, hne, hg'⟩ := hA d hdA
    have hmate : e = C.boundaryMate d := by
      rcases (P.gapSetoid_iff_mateGap (ne_glued_of_lake hmk.2.1)
        (ne_glued_of_lake (hA e heA).1.2.1)).1 hg' with h | h
      · exact absurd (congrArg (fun u : Place P.count => u.1) h) hne
      · exact congrArg (fun u : Place P.count => u.1) h
    have hhi : vertexLow x (C.next d) = 0 := by
      rw [← vertexLow_boundaryMate (ne_glued_of_lake hmk.2.1), ← hmate,
        vertexLow_of_not (hnv e heA)]
    have hcT : T.count d = 0 := by
      show U.count d = 0
      rw [hU₀, hc, hhi, vertexLow_of_not (hnv d hdA)]
    refine ⟨(htail d (hnv d hdA)).1 hmk, hcT, e, heA, hne, ?_⟩
    refine Setoid.trans' _ (T.gapSetoid_boundaryMate (ne_glued_of_lake hmk.2.1) 0) ?_
    rw [show (⟨C.boundaryMate d, ⟨T.count d - (0 : Fin (T.count d + 1)).1, by
        rw [T.count_boundaryMate]; omega⟩⟩ : Place T.count) = ⟨e, 0⟩ from
      Place.ext_val hmate.symm (by simp [hcT])]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
