/-
The turns along the rims of the pieces and along the boundary of the surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeGaps
import Canon.Lemmas.Perm.CycleCount

/-!
# The boundary circle of a disc

The next gap along the rim of a piece and the next point along the boundary of the surface are
permutations. The boundary of a disc is one circle of the second one, seen from both sides, and a
colouring of the lakes has one colour on each side of it.

## Main definitions

* `PatternedComplex.Pattern.nextPerm`, `turnPoint`: along the rim of a piece, and along the
  boundary of the surface.

## Main results

* `PatternedComplex.Pattern.IsDisc.sameCycle_turnPoint_or`: one circle, seen from both sides.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function StateCircles FlagSurface

namespace PatternedComplex

variable {C : PatternedComplex}

/-- With regular vertices the darts in the boundary at one vertex are one cycle of the turn. -/
theorem vertexSetoid_iff_sameCycle (hC : C.HasRegularVertices) {d e : Fin C.size}
    (hd : C.kind d ≠ .glued) (he : C.kind e ≠ .glued) :
    C.vertexSetoid d e ↔ C.turn.SameCycle d e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (circleSetoid_le (r := (Perm.SameCycle.setoid C.turn).comap C.tailDart)
      (fun φ => ?_) (fun φ => ?_)) (hC (⟨d, hd⟩, false) (⟨e, he⟩, false) h)
    · rw [Setoid.comap_rel, tailDart_cornerPerm]
    · obtain ⟨x, _ | _⟩ := φ
      · exact ⟨1, by simp [tailDart, turn_apply, -next_apply]⟩
      · exact Perm.SameCycle.symm ⟨1, by
          simp [tailDart, turn_apply, boundaryMate_boundaryMate, -next_apply]⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    suffices C.kind ((C.turn ^ n) d) ≠ .glued ∧
        C.vertexSetoid d ((C.turn ^ n) d) from this.2
    clear h he
    induction n with
    | zero => exact ⟨hd, Setoid.refl' _ _⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, turn_apply]
      exact ⟨(kind_next_ne_iff _).2 (kind_boundaryMate_ne ih.1),
        Setoid.trans' _ ih.2 (vertexSetoid_next_boundaryMate ih.1)⟩

namespace Pattern

variable (P : C.Pattern)

/-- The next gap along the rim of a piece, as a permutation. -/
noncomputable def nextPerm : Perm (Place P.count) :=
  P.chordPerm * P.succPerm

/-- The next point along the boundary of the surface. -/
noncomputable def turnPoint : Perm (Point P.count) :=
  P.arc * P.matePoint

/-- The permutation of the gaps is the next gap. -/
@[simp]
theorem nextPerm_apply (x : Place P.count) : P.nextPerm x = P.nextGap x :=
  (P.nextGap_eq x).symm

/-- The turn of a point is the arc of its mate. -/
theorem turnPoint_apply (p : Point P.count) : P.turnPoint p = P.arc (P.matePoint p) :=
  rfl

/-- The rims of the pieces are the cycles of the next gap. -/
theorem faceSetoid_eq : P.faceSetoid = Perm.SameCycle.setoid P.nextPerm := by
  refine le_antisymm (Setoid.eqvGen_le fun x y e => ⟨1, by simp [e]⟩) fun x y h => ?_
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    exact Setoid.trans' _ ih
      (Relation.EqvGen.rel _ _ (by rw [pow_succ', Perm.mul_apply, nextPerm_apply]))

/-- The place after that of a point is in the same region. -/
theorem kind_chordPerm (x : Place P.count) : C.kind (P.chordPerm x).1 = C.kind x.1 := by
  by_cases h : P.chordPerm x = x
  · rw [h]
  · obtain ⟨p, rfl⟩ := P.exists_place_of_chordPerm_ne h
    rw [chordPerm_place]
    exact P.kind_arc p

/-- The next gap is in the same region. -/
theorem kind_nextGap (x : Place P.count) : C.kind (P.nextGap x).1 = C.kind x.1 := by
  rw [nextGap_eq, kind_chordPerm, coe_succPerm]
  exact C.kind_eq_of_sameRegion (sameRegion_succPlace x)

/-- The turn of a corner on the gaps. -/
theorem nextGap_mateGap_zero (d : Fin C.size) :
    P.nextGap (P.mateGap ⟨d, 0⟩) = ⟨C.turn d, 0⟩ := by
  have h : ¬ (P.mateGap ⟨d, 0⟩).2.1 < P.count (P.mateGap ⟨d, 0⟩).1 := by
    simp [val_mateGap, P.count_boundaryMate]
  rw [nextGap, dif_neg h]
  rfl

/-- The turn of a point on the gaps. -/
theorem nextGap_mateGap_place {p : Point P.count} (h : C.kind p.1 ≠ .glued) :
    P.nextGap (P.mateGap p.place) = (P.turnPoint p).place := by
  rw [P.mateGap_place h, nextGap, dif_pos (show (P.gapBefore (P.matePoint p)).2.1 <
    P.count (P.gapBefore (P.matePoint p)).1 from (P.matePoint p).2.2)]
  rfl

/-- The turns of the mate go backwards. -/
theorem sameCycle_turnPoint_matePoint {p q : Point P.count} (h : P.turnPoint.SameCycle p q) :
    P.turnPoint.SameCycle (P.matePoint p) (P.matePoint q) := by
  have e : P.matePoint * P.turnPoint * P.matePoint⁻¹ = P.turnPoint⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun x => ?_)
    simp [turnPoint, matePoint_matePoint, P.arc_arc, Perm.inv_def,
      show ∀ z, P.matePoint.symm z = P.matePoint z from fun z => rfl]
  have := h.conj (g := P.matePoint)
  rwa [e, Perm.sameCycle_inv] at this

variable {P}

/-- **The boundary of a disc is one circle**, seen from its two sides. -/
theorem IsDisc.sameCycle_turnPoint_or (hP : P.IsDisc)
    {p q : Point P.count} (hp : C.kind p.1 = .lake) (hq : C.kind q.1 = .lake) :
    P.turnPoint.SameCycle p q ∨ P.turnPoint.SameCycle (P.matePoint p) q := by
  have hne : ∀ {x : Point P.count}, P.gluePoint x = x → C.kind x.1 ≠ .glued := fun {x} e hk =>
    (C.glue_ne_iff _).2 hk (by rw [← P.fst_gluePoint, e])
  let U : Point P.count → Prop := fun x =>
    P.turnPoint.SameCycle p x ∨ P.turnPoint.SameCycle (P.matePoint p) x
  have hmate : ∀ x, U x → U (P.matePoint x) := fun x hx => hx.elim
    (fun h => Or.inr (P.sameCycle_turnPoint_matePoint h))
    (fun h => Or.inl (by
      have := P.sameCycle_turnPoint_matePoint h
      rwa [P.matePoint_matePoint] at this))
  have hmate' : ∀ x, U (P.matePoint x) ↔ U x := fun x =>
    ⟨fun h => by simpa [P.matePoint_matePoint] using hmate _ h, hmate x⟩
  have harc : ∀ x, U (P.arc x) ↔ U x := fun x => by
    have : U (P.turnPoint (P.matePoint x)) ↔ U (P.matePoint x) := by
      simp only [U, Perm.sameCycle_apply_right]
    rwa [turnPoint_apply, P.matePoint_matePoint, hmate'] at this
  have key : ∀ x y, NormalSurfaces.Knottedness.boundarySetoid P.arc P.flipPoint P.gluePoint x y →
      (U x ↔ U y) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      obtain ⟨hx, hy, rfl | h⟩ := h
      · exact (harc x).symm
      · rcases (P.circleSetoid_iff_matePoint (hne hx) (hne hy)).1 h with rfl | rfl
        · rfl
        · exact (hmate' x).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key p q (P.isBorderedSurface.boundarySetoid_of_eulerChar_eq_one hP.1.flags
    hP.2.1 (P.gluePoint_eq_self (by rw [hp]; decide))
    (P.gluePoint_eq_self (by rw [hq]; decide)))).1 (Or.inl (Perm.SameCycle.refl _ _))

variable {col : Place P.count → Bool}

/-- The other colour is a colouring too. -/
theorem IsColouring.not (hcol : P.IsColouring col) : P.IsColouring fun x => !col x where
  segment x y h := by rw [hcol.segment x y h]
  corner d h := by rw [hcol.corner d h]
  point p h := by rw [hcol.point p h]
  arc p h := by rw [hcol.arc p h]

/-- The rim of a piece has one colour. -/
theorem IsColouring.apply_nextGap (hcol : P.IsColouring col) {x : Place P.count}
    (hx : C.kind x.1 = .lake) : col (P.nextGap x) = col x := by
  rw [nextGap]
  split
  · next h => exact hcol.arc ⟨x.1, ⟨x.2.1, h⟩⟩ hx
  · next h =>
    rw [hcol.corner x.1 hx]
    exact congrArg col (Place.ext_val rfl (by simp only [Fin.val_last]; omega))

/-- The mate has the colour. -/
theorem IsColouring.apply_mateGap (hcol : P.IsColouring col) {x : Place P.count}
    (hx : C.kind x.1 = .lake) : col (P.mateGap x) = col x :=
  (hcol.segment _ _ (P.gapSetoid_boundaryMate (by rw [hx]; decide) x.2)).symm

/-- The points of one side of the circle have one colour. -/
theorem IsColouring.apply_place_turnPoint (hcol : P.IsColouring col) (hsep : C.HasSeparateCaps)
    {p q : Point P.count} (hp : C.kind p.1 = .lake) (h : P.turnPoint.SameCycle p q) :
    C.kind q.1 = .lake ∧ col q.place = col p.place := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨hp, rfl⟩
  | succ n ih =>
    obtain ⟨hk, hc⟩ := ih
    rw [pow_succ', Perm.mul_apply, ← hc, turnPoint_apply]
    generalize (P.turnPoint ^ n) p = x at hk
    have hg : C.kind x.1 ≠ .glued := by rw [hk]; decide
    have hkm : C.kind (P.matePoint x).1 = .lake := by rw [fst_matePoint]; exact hsep _ hk
    refine ⟨(P.kind_arc _).trans hkm, ?_⟩
    rw [hcol.arc _ hkm, ← P.mateGap_place hg, hcol.apply_mateGap hk]

/-- The mate of a point has the other colour. -/
theorem IsColouring.apply_place_matePoint (hcol : P.IsColouring col) {p : Point P.count}
    (hp : C.kind p.1 = .lake) : col (P.matePoint p).place = !col p.place := by
  rw [← P.mateGap_gapBefore (by rw [hp]; decide), hcol.apply_mateGap (x := P.gapBefore p) hp,
    hcol.point p hp, Bool.not_not]

end Pattern

end PatternedComplex

end NormalSurfaces.Knottedness
