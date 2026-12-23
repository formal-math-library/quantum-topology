/-
One side of the boundary of a surface, as a surface with boundary.
-/
import Canon.Lemmas.Links5.Proofs.DartSurface
import Canon.Lemmas.Links5.Proofs.FlagSpace
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SideTools
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut

/-!
# The sides of the boundary of a surface

The arcs of a surface in the lakes cut the boundary of the complex into pieces of two colours. The
pieces of the colour `true` are polygons whose sides are segments of edges and arcs. Glued along
the segments they are a surface with boundary, and the arcs are its boundary.

## Main definitions

* `Links5.InColour`: the sides of the pieces of one colour.
* `Links5.SideSurface`: the surface glued from them.

## Main results

* `Links5.eulerChar_side`: its Euler characteristic.
-/

open Equiv StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} (P : C.Pattern) (col : Place P.count → Bool)

/-- The sides of the pieces of the colour `true`: segments, and arcs seen from these pieces. -/
def InColour : P.CutDart → Prop
  | .seg x => C.kind x.1 = .lake ∧ col x = true
  | .along p => C.kind p.1 = .lake ∧ col (P.gapBefore p) = true
  | .beside _ => False

/-- The other segment of an edge at a segment; arcs stay. -/
noncomputable def segmentMate : P.CutDart → P.CutDart
  | .seg x => .seg (P.mateGap x)
  | u => u

variable {P col}

/-- Changing the segment twice does nothing. -/
theorem segmentMate_segmentMate (u : P.CutDart) : segmentMate P (segmentMate P u) = u := by
  rcases u with x | p | p
  · exact congrArg CutDart.seg (P.mateGap_mateGap x)
  · rfl
  · rfl

/-- The next side of a piece has the colour. -/
theorem inColour_cutNext_iff (hcol : P.IsColouring col) (u : P.CutDart) :
    InColour P col (P.cutNext u) ↔ InColour P col u := by
  rcases u with x | p | p
  · by_cases h : x.2.1 < P.count x.1
    · rw [cutNext, dif_pos h]
      exact Iff.rfl
    · rw [cutNext, dif_neg h]
      have e := hcol.mem_side_nextGap_iff x
      rwa [nextGap, dif_neg h] at e
  · have e := hcol.mem_side_nextGap_iff (P.gapBefore p)
    rwa [nextGap, dif_pos (show (P.gapBefore p).2.1 < P.count (P.gapBefore p).1 from p.2.2)] at e
  · exact Iff.rfl

/-- The other segment has the colour. -/
theorem inColour_segmentMate_iff (hsep : C.HasSeparateCaps) (hcol : P.IsColouring col)
    (u : P.CutDart) : InColour P col (segmentMate P u) ↔ InColour P col u := by
  have key : ∀ x, C.kind x.1 = .lake ∧ col x = true →
      C.kind (P.mateGap x).1 = .lake ∧ col (P.mateGap x) = true :=
    fun x hx => hcol.mem_side_mateGap hsep ⟨x, hx⟩
  rcases u with x | p | p
  · refine ⟨fun h => ?_, key x⟩
    have := key _ h
    rwa [P.mateGap_mateGap] at this
  · exact Iff.rfl
  · exact Iff.rfl

section Surface

variable (hsep : C.HasSeparateCaps) (hcol : P.IsColouring col)

/-- The sides of the pieces of one colour. -/
abbrev ColourSide (P : C.Pattern) (col : Place P.count → Bool) : Type := {u // InColour P col u}

/-- The next side of a piece. -/
def nextSide : Perm (ColourSide P col) :=
  (P.cutRot * P.cutFlipPerm).subtypePerm fun u => by
    show InColour P col (P.cutNext (P.cutFlip (P.cutFlip u))) ↔ _
    rw [P.cutFlip_cutFlip, inColour_cutNext_iff hcol]

/-- The side glued to a side, itself on arcs. -/
noncomputable def mateSide : Perm (ColourSide P col) :=
  (Function.Involutive.toPerm _ segmentMate_segmentMate).subtypePerm
    (inColour_segmentMate_iff hsep hcol)

/-- The next side of a piece, in the complex cut along the surface. -/
@[simp]
theorem val_nextSide (u : ColourSide P col) : (nextSide hcol u).1 = P.cutNext u.1 :=
  congrArg P.cutNext (P.cutFlip_cutFlip u.1)

/-- The glued side is the other segment. -/
@[simp]
theorem val_mateSide (u : ColourSide P col) : (mateSide hsep hcol u).1 = segmentMate P u.1 := rfl

/-- Changing the side twice does nothing. -/
theorem mateSide_mateSide (u : ColourSide P col) :
    mateSide hsep hcol (mateSide hsep hcol u) = u :=
  Subtype.ext (segmentMate_segmentMate u.1)

/-- The changes of the flags of the pieces of one colour. -/
noncomputable def sideChanges : Fin 3 → Perm (ColourSide P col × Bool) :=
  ![endChange _, cornerChange (nextSide hcol), mateChange _ (mateSide_mateSide hsep hcol)]

/-- The pieces of one colour glued along the segments. -/
abbrev SideSurface : Type := FlagSpace (sideChanges hsep hcol)

/-- The gap of a side of a piece: itself, or the one before the arc. -/
def sideGap : ColourSide P col → P.sideGaps col
  | ⟨.seg x, h⟩ => ⟨x, h⟩
  | ⟨.along p, h⟩ => ⟨P.gapBefore p, h⟩
  | ⟨.beside _, h⟩ => h.elim

/-- A segment as a side. -/
def segmentSide (x : P.sideGaps col) : ColourSide P col := ⟨.seg x.1, x.2⟩

/-- Different segments are different sides. -/
theorem segmentSide_injective : Function.Injective (segmentSide (P := P) (col := col)) :=
  fun _ _ h => Subtype.ext (CutDart.seg.inj (congrArg Subtype.val h))

/-- The next side after a segment that ends at a point. -/
theorem nextSide_segmentSide_of_lt {x : P.sideGaps col} (h : x.1.2.1 < P.count x.1.1) :
    (nextSide hcol (segmentSide x)).1 = .along ⟨x.1.1, ⟨x.1.2.1, h⟩⟩ := by
  rw [val_nextSide]
  exact dif_pos h

/-- A side is the segment before it or follows it. -/
theorem eq_or_eq_nextSide (u : ColourSide P col) :
    u = segmentSide (sideGap u) ∨ u = nextSide hcol (segmentSide (sideGap u)) := by
  obtain ⟨x | p | p, h⟩ := u
  · exact .inl rfl
  · exact .inr (Subtype.ext (nextSide_segmentSide_of_lt hcol (x := ⟨P.gapBefore p, h⟩) p.2.2).symm)
  · exact h.elim

/-- After an arc comes the next gap of the segment before it. -/
theorem nextSide_along {p : Point P.count} (h : InColour P col (.along p)) :
    nextSide hcol ⟨.along p, h⟩ = segmentSide (sidePerm hcol ⟨P.gapBefore p, h⟩) := by
  refine Subtype.ext ((val_nextSide hcol _).trans ?_)
  exact congrArg CutDart.seg ((val_sidePerm hcol ⟨P.gapBefore p, h⟩).trans
    (dif_pos (show (P.gapBefore p).2.1 < P.count (P.gapBefore p).1 from p.2.2))).symm

/-- After a segment comes the arc at its end or the next gap. -/
theorem nextSide_segmentSide (x : P.sideGaps col) :
    (∃ p h, P.gapBefore p = x.1 ∧ nextSide hcol (segmentSide x) = ⟨.along p, h⟩) ∨
      nextSide hcol (segmentSide x) = segmentSide (sidePerm hcol x) := by
  by_cases hx : x.1.2.1 < P.count x.1.1
  · exact .inl ⟨⟨x.1.1, ⟨x.1.2.1, hx⟩⟩, x.2, rfl,
      Subtype.ext (nextSide_segmentSide_of_lt hcol hx)⟩
  · refine .inr (Subtype.ext ((val_nextSide hcol _).trans ?_))
    exact (dif_neg hx).trans (congrArg CutDart.seg ((val_sidePerm hcol x).trans (dif_neg hx)).symm)

/-- The pieces are the cycles of the next gap. -/
theorem card_cycles_nextSide : Nat.card (Quotient (Perm.SameCycle.setoid (nextSide hcol))) =
    Nat.card (Quotient (Perm.SameCycle.setoid (sidePerm hcol))) := by
  have hseg : ∀ u, (nextSide hcol).SameCycle (segmentSide (sideGap u)) u := fun u => by
    rcases eq_or_eq_nextSide hcol u with h | h
    · exact h ▸ .refl _ _
    · exact ⟨1, by simpa using h.symm⟩
  refine card_cycles_eq_of_map sideGap (fun x => ⟨segmentSide x, rfl⟩)
    (fun u v h => (hseg u).symm.trans (h ▸ hseg v)) (fun u => ?_) fun x =>
      ⟨segmentSide x, segmentSide (sidePerm hcol x), rfl, rfl, ?_⟩
  · obtain ⟨x | p | p, h⟩ := u
    · rcases nextSide_segmentSide hcol ⟨x, h⟩ with ⟨p, hp, e, e'⟩ | e
      · have : sideGap (nextSide hcol (segmentSide ⟨x, h⟩)) = ⟨x, h⟩ := by
          rw [e']
          exact Subtype.ext e
        exact this ▸ .refl _ _
      · exact ⟨1, (congrArg sideGap e).symm⟩
    · exact ⟨1, (congrArg sideGap (nextSide_along hcol h)).symm⟩
    · exact h.elim
  · rcases nextSide_segmentSide hcol x with ⟨p, hp, e, e'⟩ | e
    · refine ⟨2, ?_⟩
      show nextSide hcol (nextSide hcol (segmentSide x)) = _
      rw [e', nextSide_along]
      exact congrArg (fun y => segmentSide (sidePerm hcol y)) (Subtype.ext e)
    · exact ⟨1, e⟩

/-- The arcs beside the pieces of one colour. -/
abbrev ColourArc (P : C.Pattern) (col : Place P.count → Bool) : Type :=
  {p : Point P.count // InColour P col (.along p)}

/-- Segments are glued to segments of the same edge, arcs are not glued. -/
theorem sameCycle_mateSide_iff {u v : ColourSide P col} :
    (mateSide hsep hcol).SameCycle u v ↔ v = u ∨ v.1 = segmentMate P u.1 :=
  (sameCycle_iff_of_involutive (mateSide_mateSide hsep hcol)).trans
    (or_congr Iff.rfl Subtype.ext_iff)

/-- The edges are the segments and the arcs. -/
theorem card_cycles_mateSide :
    Nat.card (Quotient (Perm.SameCycle.setoid (mateSide hsep hcol))) =
      Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : P.sideGaps col → _))) +
        Nat.card (ColourArc P col) := by
  have hgap : ∀ x y : P.sideGaps col, P.gapSetoid x.1 y.1 ↔
      (mateSide hsep hcol).SameCycle (segmentSide x) (segmentSide y) := fun x y => by
    rw [P.gapSetoid_iff_mateGap (by rw [x.2.1]; decide) (by rw [y.2.1]; decide),
      sameCycle_mateSide_iff]
    exact or_congr (Subtype.ext_iff.symm.trans segmentSide_injective.eq_iff.symm)
      (Iff.of_eq (CutDart.seg.injEq _ _)).symm
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (Sum.elim
    (Quotient.map segmentSide fun x y h => (hgap x y).1 h)
    fun p : ColourArc P col => Quotient.mk _ (⟨.along p.1, p.2⟩ : ColourSide P col)) ⟨?_, ?_⟩).symm
  · rintro (x | p) (y | q) e
    · induction x using Quotient.inductionOn with | _ x => ?_
      induction y using Quotient.inductionOn with | _ y => ?_
      exact congrArg _ (Quotient.sound ((hgap x y).2 (Quotient.exact e)))
    · induction x using Quotient.inductionOn with | _ x => ?_
      rcases (sameCycle_mateSide_iff hsep hcol).1 (Quotient.exact e) with h | h
      · cases congrArg Subtype.val h
      · cases h
    · induction y using Quotient.inductionOn with | _ y => ?_
      rcases (sameCycle_mateSide_iff hsep hcol).1 (Quotient.exact e) with h | h
      · cases congrArg Subtype.val h
      · cases h
    · refine congrArg _ (Subtype.ext ?_)
      rcases (sameCycle_mateSide_iff hsep hcol).1 (Quotient.exact e) with h | h
      · exact (CutDart.along.inj (congrArg Subtype.val h)).symm
      · exact (CutDart.along.inj h).symm
  · intro q
    induction q using Quotient.inductionOn with | _ u => ?_
    obtain ⟨x | p | p, h⟩ := u
    · exact ⟨.inl ⟦⟨x, h⟩⟧, rfl⟩
    · exact ⟨.inr ⟨p, h⟩, rfl⟩
    · exact h.elim

/-- The place where a side of a piece begins. -/
def tailPlace : P.CutDart → Place P.count
  | .seg x => x
  | .along p => p.place
  | .beside p => (P.arc p).place

/-- The vertex of the complex where a side of a piece begins, if it does not begin at a point. -/
def tailVertex (u : P.CutDart) : Option (Quotient C.vertexSetoid) :=
  if (tailPlace u).2.1 = 0 then some ⟦(tailPlace u).1⟧ else none

/-- An arc begins at a point. -/
theorem tailVertex_along (p : Point P.count) : tailVertex (.along p) = none :=
  if_neg (Nat.succ_ne_zero _)

/-- A segment after a point begins there. -/
theorem tailVertex_place (p : Point P.count) : tailVertex (.seg p.place) = none :=
  if_neg (Nat.succ_ne_zero _)

/-- The first segment of an edge begins at a vertex. -/
theorem tailVertex_corner (d : Fin C.size) :
    tailVertex (.seg (⟨d, 0⟩ : Place P.count)) = some ⟦d⟧ :=
  if_pos rfl

/-- The vertex of the complex at a flag, if it is not a point of the boundary curve. -/
def innerVertex (φ : ColourSide P col × Bool) : Option (Quotient C.vertexSetoid) :=
  tailVertex (if φ.2 then nextSide hcol φ.1 else φ.1).1

/-- The flags of a corner of a piece lie at one vertex. -/
theorem innerVertex_cornerChange (φ : ColourSide P col × Bool) :
    innerVertex hcol (cornerChange (nextSide hcol) φ) = innerVertex hcol φ := by
  obtain ⟨u, _ | _⟩ := φ
  · exact congrArg (fun v : ColourSide P col => tailVertex v.1)
      ((nextSide hcol).apply_symm_apply u)
  · rfl

/-- A segment is glued to another one. -/
theorem mateSide_seg_ne {x : Place P.count} (h : InColour P col (.seg x)) :
    mateSide hsep hcol ⟨.seg x, h⟩ ≠ ⟨.seg x, h⟩ := fun e =>
  boundaryMate_ne (by rw [h.1]; decide)
    (congrArg Sigma.fst (CutDart.seg.inj (congrArg Subtype.val e)))

/-- The flags of an edge at one end lie at one vertex. -/
theorem innerVertex_mateChange (φ : ColourSide P col × Bool) :
    innerVertex hcol (mateChange _ (mateSide_mateSide hsep hcol) φ) = innerVertex hcol φ := by
  suffices H : ∀ u, innerVertex hcol (mateChange _ (mateSide_mateSide hsep hcol) (u, false)) =
      innerVertex hcol (u, false) by
    obtain ⟨u, _ | _⟩ := φ
    · exact H u
    · by_cases e : mateSide hsep hcol u = u
      · rw [(mateChange_eq_self_iff _).2 e]
      · have e' : mateChange _ (mateSide_mateSide hsep hcol) (u, true) =
            (mateSide hsep hcol u, false) := by
          rw [mateChange_apply, if_neg e]
          rfl
        rw [e', ← H, ← e']
        exact congrArg _ ((isBorderedSurface_darts (next := nextSide hcol)
          (mateSide_mateSide hsep hcol)).invol₂ _)
  rintro ⟨x | p | p, h⟩
  · rw [mateChange_apply, if_neg (mateSide_seg_ne hsep hcol h), ← innerVertex_cornerChange]
    show tailVertex (nextSide hcol (mateSide hsep hcol ⟨.seg x, h⟩)).1 = tailVertex (.seg x)
    rw [val_nextSide, val_mateSide]
    show tailVertex (P.cutNext (.seg (P.mateGap x))) = _
    have hk : C.kind x.1 ≠ .glued := by rw [h.1]; decide
    by_cases hx : x.2.1 = 0
    · obtain ⟨d, i⟩ := x
      obtain rfl : i = 0 := Fin.ext hx
      rw [cutNext, dif_neg (by simp [val_mateGap, P.count_boundaryMate])]
      exact congrArg some (Quotient.sound (Setoid.symm' _ (vertexSetoid_next_boundaryMate hk)))
    · rw [cutNext, dif_pos (by
        have := x.2.2
        simp only [val_mateGap, fst_mateGap, P.count_boundaryMate]
        omega)]
      exact (if_neg (Nat.succ_ne_zero _)).trans (if_neg hx).symm
  · rw [(mateChange_eq_self_iff _).2 rfl]
  · exact h.elim

/-- The points of the boundary curve are as many as its arcs. -/
theorem card_boundary_vertices :
    Nat.card {q : Quotient (circleSetoid (cornerChange (nextSide hcol))
        (mateChange _ (mateSide_mateSide hsep hcol))) //
      ∃ φ, mateChange _ (mateSide_mateSide hsep hcol) φ = φ ∧ Quotient.mk _ φ = q} =
        Nat.card (ColourArc P col) := by
  have h := isBorderedSurface_darts (next := nextSide hcol) (mateSide_mateSide hsep hcol)
  refine Nat.eq_of_mul_eq_mul_left zero_lt_two
    ((two_mul_card_fixed_classes h.invol₁ h.ne₁ h.invol₂).trans ?_)
  rw [mul_comm, ← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun u : ColourArc P col × Bool =>
    (⟨(⟨.along u.1.1, u.1.2⟩, u.2), (mateChange_eq_self_iff _).2 rfl⟩ :
      {φ // mateChange _ (mateSide_mateSide hsep hcol) φ = φ})) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨p, hp⟩, b⟩ ⟨⟨q, hq⟩, c⟩ e
    simpa using e
  · rintro ⟨⟨⟨x | p | p, h⟩, b⟩, hφ⟩
    · exact absurd ((mateChange_eq_self_iff _).1 hφ) (mateSide_seg_ne hsep hcol h)
    · exact ⟨(⟨p, h⟩, b), rfl⟩
    · exact h.elim

/-- Flags of one point of the surface lie at one vertex. -/
theorem innerVertex_eq {φ ψ : ColourSide P col × Bool}
    (h : circleSetoid (cornerChange (nextSide hcol)) (mateChange _ (mateSide_mateSide hsep hcol))
      φ ψ) : innerVertex hcol φ = innerVertex hcol ψ :=
  circleSetoid_le (r := Setoid.ker (innerVertex hcol))
    (fun φ => (innerVertex_cornerChange hcol φ).symm)
    (fun φ => (innerVertex_mateChange hsep hcol φ).symm) h

/-- The flags of arcs lie at no vertex of the complex. -/
theorem innerVertex_of_fixed {φ : ColourSide P col × Bool}
    (h : mateChange _ (mateSide_mateSide hsep hcol) φ = φ) : innerVertex hcol φ = none := by
  obtain ⟨⟨x | p | p, hu⟩, b⟩ := φ
  · exact absurd ((mateChange_eq_self_iff _).1 h) (mateSide_seg_ne hsep hcol hu)
  · cases b
    · exact tailVertex_along p
    · show tailVertex (nextSide hcol ⟨.along p, hu⟩).1 = none
      rw [val_nextSide]
      exact tailVertex_place _
  · exact hu.elim

/-- The flags at a vertex of the complex are at one vertex of the surface. -/
theorem circleSetoid_of_turn {d e : Fin C.size} (hd : C.kind d = .lake ∧ col ⟨d, 0⟩ = true)
    (he : C.kind e = .lake ∧ col ⟨e, 0⟩ = true) (h : C.turn.SameCycle d e) :
    circleSetoid (cornerChange (nextSide hcol)) (mateChange _ (mateSide_mateSide hsep hcol))
      (⟨.seg ⟨d, 0⟩, hd⟩, false) (⟨.seg ⟨e, 0⟩, he⟩, false) := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  clear h
  induction n generalizing d with
  | zero =>
    obtain rfl : d = e := hn
    exact Setoid.refl' _ _
  | succ n ih =>
    have ht := hcol.turn_lake hsep (e := C.turn d) hd.1 ⟨1, rfl⟩
    refine Setoid.trans' _ ?_ (ih ⟨ht.1, ht.2.trans hd.2⟩ (by rw [← hn, pow_succ]; rfl))
    have e : cornerChange (nextSide hcol)
        (mateChange _ (mateSide_mateSide hsep hcol) (⟨.seg ⟨d, 0⟩, hd⟩, false)) =
          (⟨.seg ⟨C.turn d, 0⟩, ht.1, ht.2.trans hd.2⟩, false) := by
      rw [mateChange_apply, if_neg (mateSide_seg_ne hsep hcol
        (show InColour P col (.seg ⟨d, 0⟩) from hd))]
      refine Prod.ext (Subtype.ext ?_) rfl
      refine (val_nextSide hcol _).trans ?_
      show P.cutNext (.seg (P.mateGap ⟨d, 0⟩)) = .seg ⟨C.turn d, 0⟩
      rw [cutNext, dif_neg (by simp [val_mateGap, P.count_boundaryMate])]
      rfl
    rw [← e]
    exact Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)

/-- The vertices inside the surface are those of the complex. -/
theorem card_inner_vertices (hreg : C.HasRegularVertices) :
    Nat.card {q : Quotient (circleSetoid (cornerChange (nextSide hcol))
        (mateChange _ (mateSide_mateSide hsep hcol))) //
      ¬ ∃ φ, mateChange _ (mateSide_mateSide hsep hcol) φ = φ ∧ Quotient.mk _ φ = q} =
        P.innerVertices col := by
  set s := circleSetoid (cornerChange (nextSide hcol)) (mateChange _ (mateSide_mateSide hsep hcol))
  let T := {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true}
  let φ : T → ColourSide P col × Bool := fun d => (⟨.seg ⟨d.1, 0⟩, d.2⟩, false)
  have hφ : ∀ d, innerVertex hcol (φ d) = some ⟦d.1⟧ := fun d => tailVertex_corner d.1
  have hk : ∀ d : T, C.kind d.1 ≠ .glued := fun d => by rw [d.2.1]; decide
  have hstep : ∀ d e : T, C.vertexSetoid d.1 e.1 → s (φ d) (φ e) := fun d e h =>
    circleSetoid_of_turn hsep hcol d.2 e.2 ((vertexSetoid_iff_sameCycle hreg (hk d) (hk e)).1 h)
  have hin : ∀ q : Quotient (C.vertexSetoid.comap (Subtype.val : T → _)),
      ¬ ∃ ψ, mateChange _ (mateSide_mateSide hsep hcol) ψ = ψ ∧
        Quotient.mk _ ψ = Quotient.map φ hstep q := by
    intro q
    induction q using Quotient.inductionOn with | _ d => ?_
    rintro ⟨ψ, hψ, e⟩
    have := innerVertex_eq hsep hcol (Quotient.exact e)
    rw [innerVertex_of_fixed hsep hcol hψ, hφ] at this
    cases this
  refine (Nat.card_eq_of_bijective (fun q => ⟨Quotient.map φ hstep q, hin q⟩) ⟨?_, ?_⟩).symm
  · intro q q' e
    induction q using Quotient.inductionOn with | _ d => ?_
    induction q' using Quotient.inductionOn with | _ d' => ?_
    have := innerVertex_eq hsep hcol (Quotient.exact (congrArg Subtype.val e))
    rw [hφ, hφ] at this
    exact Quotient.sound (Quotient.exact (Option.some.inj this) :)
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | _ ψ => ?_
    have hfix : ∀ p h b, ¬ s ψ (⟨.along p, h⟩, b) := fun p h b e =>
      hq ⟨_, (mateChange_eq_self_iff (mateSide_mateSide hsep hcol)).2 rfl,
        Quotient.sound (Setoid.symm' _ e)⟩
    obtain ⟨⟨x | p | p, h⟩, hu⟩ : ∃ u, s ψ (u, false) := by
      obtain ⟨u, _ | _⟩ := ψ
      · exact ⟨u, Setoid.refl' _ _⟩
      · exact ⟨_, circleSetoid_left _ _ _⟩
    · by_cases hx : x.2.1 = 0
      · obtain ⟨d, i⟩ := x
        obtain rfl : i = 0 := Fin.ext hx
        exact ⟨⟦⟨d, h⟩⟧, Subtype.ext (Quotient.sound (Setoid.symm' _ hu))⟩
      · have e := Setoid.trans' _ hu (circleSetoid_left _ _ _)
        rw [cornerChange_false] at e
        obtain ⟨v, hv⟩ : ∃ v, (nextSide hcol).symm ⟨.seg x, h⟩ = v := ⟨_, rfl⟩
        rw [hv] at e
        have hv' := congrArg Subtype.val ((Equiv.symm_apply_eq _).1 hv)
        rw [val_nextSide] at hv'
        obtain ⟨y | p | p, h'⟩ := v
        · rw [cutNext] at hv'
          split at hv'
          · cases hv'
          · exact (hx (congrArg (fun u : Place P.count => u.2.1) (CutDart.seg.inj hv'))).elim
        · exact (hfix _ _ _ e).elim
        · exact h'.elim
    · exact (hfix _ _ _ hu).elim
    · exact h.elim

/-- **The Euler characteristic of a side.** -/
theorem eulerChar_side (hreg : C.HasRegularVertices) :
    eulerChar (endChange _) (cornerChange (nextSide hcol))
      (mateChange _ (mateSide_mateSide hsep hcol)) = P.sideEuler col := by
  have hV : numCircles (cornerChange (nextSide hcol))
      (mateChange _ (mateSide_mateSide hsep hcol)) =
        P.innerVertices col + Nat.card (ColourArc P col) := by
    classical
    rw [numCircles, ← card_inner_vertices hsep hcol hreg, ← card_boundary_vertices hsep hcol,
      add_comm, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  rw [FlagSurface.eulerChar, hV, numCircles_end_mate, card_cycles_mateSide, numCircles_end_corner,
    card_cycles_nextSide, ← card_faces_eq, sideEuler]
  push_cast
  ring

/-- The sides of a piece are joined. -/
theorem sideJoined_nextSide (u : ColourSide P col) :
    P.SideJoined col (sideGap u) (sideGap (nextSide hcol u)) := by
  obtain ⟨x | p | p, hu⟩ := u
  · rcases nextSide_segmentSide hcol ⟨x, hu⟩ with ⟨p, hp, e, e'⟩ | e
    · have : sideGap (nextSide hcol ⟨.seg x, hu⟩) = ⟨x, hu⟩ :=
        (congrArg sideGap e').trans (Subtype.ext e)
      rw [this]
      exact .refl _
    · have : sideGap (nextSide hcol ⟨.seg x, hu⟩) = sidePerm hcol ⟨x, hu⟩ := congrArg sideGap e
      rw [this]
      exact sideJoined_sidePerm hcol _
  · rw [nextSide_along]
    exact sideJoined_sidePerm hcol _
  · exact hu.elim

/-- **A side is connected** when its gaps are joined within it. -/
theorem isConnected_side_iff : FlagSurface.IsConnected (endChange _) (cornerChange (nextSide hcol))
    (mateChange _ (mateSide_mateSide hsep hcol)) ↔ ∀ x y, P.SideJoined col x y := by
  set r := FlagSurface.flagSetoid (endChange _) (cornerChange (nextSide hcol))
    (mateChange _ (mateSide_mateSide hsep hcol))
  have h₀ := FlagSurface.flagSetoid_apply₀ (endChange _) (cornerChange (nextSide hcol))
    (mateChange _ (mateSide_mateSide hsep hcol))
  have h₁ := FlagSurface.flagSetoid_apply₁ (endChange _) (cornerChange (nextSide hcol))
    (mateChange _ (mateSide_mateSide hsep hcol))
  have h₂ := FlagSurface.flagSetoid_apply₂ (endChange _) (cornerChange (nextSide hcol))
    (mateChange _ (mateSide_mateSide hsep hcol))
  constructor
  · intro h x y
    let t : Setoid (ColourSide P col × Bool) :=
      (Relation.EqvGen.setoid fun a b : P.sideGaps col =>
        P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1).comap fun φ => sideGap φ.1
    refine (FlagSurface.flagSetoid_le (r := t) (fun φ => .refl _) (fun φ => ?_) (fun φ => ?_) :
      r ≤ t) (h (segmentSide x, false) (segmentSide y, false))
    · obtain ⟨u, _ | _⟩ := φ
      · have := sideJoined_nextSide hcol ((nextSide hcol).symm u)
        rw [Equiv.apply_symm_apply] at this
        exact Setoid.symm' t (x := ((nextSide hcol).symm u, true)) this
      · exact sideJoined_nextSide hcol u
    · obtain ⟨⟨x | p | p, hu⟩, b⟩ := φ
      · exact sideJoined_sideMate hcol hsep ⟨x, hu⟩
      · exact .refl _
      · exact hu.elim
  · intro h
    have hend : ∀ u b b', r (u, b) (u, b') := fun u b b' => by
      have e := h₀ (u, b)
      cases b <;> cases b' <;> first | exact Setoid.refl' _ _ | exact e
    have hnext : ∀ u b b', r (u, b) (nextSide hcol u, b') := fun u b b' =>
      Setoid.trans' _ (hend u b true) (Setoid.trans' _ (h₁ (u, true)) (hend _ _ _))
    let t : Setoid (P.sideGaps col) := r.comap fun x => (segmentSide x, false)
    have hgap : ∀ x, t x (sidePerm hcol x) := fun x => by
      show r _ _
      rcases nextSide_segmentSide hcol x with ⟨p, hp, e, e'⟩ | e
      · have h' := hnext (nextSide hcol (segmentSide x)) false false
        rw [e', nextSide_along, show (⟨P.gapBefore p, hp⟩ : P.sideGaps col) = x from
          Subtype.ext e, ← e'] at h'
        exact Setoid.trans' _ (hnext (segmentSide x) false false) h'
      · have h' := hnext (segmentSide x) false false
        rwa [e] at h'
    have ht : ∀ x y, t x y := fun x y => by
      refine Setoid.eqvGen_le (s := t) (fun x y hxy => ?_) (h x y)
      rcases hxy with hxy | hxy
      · rcases (P.gapSetoid_iff_mateGap (by rw [x.2.1]; decide) (by rw [y.2.1]; decide)).1 hxy with
          e | e
        · exact (Subtype.ext e : y = x) ▸ Setoid.refl' _ _
        · have h' := h₂ (segmentSide x, false)
          rw [mateChange_apply] at h'
          have e' : mateSide hsep hcol (segmentSide x) = segmentSide y :=
            Subtype.ext (congrArg CutDart.seg e.symm)
          dsimp only at h'
          rw [e'] at h'
          exact Setoid.trans' r h' (hend _ _ _)
      · exact Perm.sameCycle_setoid_le_of_step (sidePerm hcol) t hgap
          ((sameCycle_sidePerm_iff hcol).2 hxy)
    have hall : ∀ φ : ColourSide P col × Bool, r φ (segmentSide (sideGap φ.1), false) := by
      rintro ⟨u, b⟩
      rcases eq_or_eq_nextSide hcol u with e | e
      · rw [← e]
        exact hend u b false
      · have h' := hnext (segmentSide (sideGap u)) false b
        rw [← e] at h'
        exact Setoid.symm' _ h'
    exact fun φ ψ => Setoid.trans' _ (hall φ) (Setoid.trans' _ (ht _ _) (Setoid.symm' _ (hall ψ)))

end Surface

end Links5
