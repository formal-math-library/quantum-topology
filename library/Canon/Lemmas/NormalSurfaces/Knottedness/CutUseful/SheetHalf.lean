/-
One half of the compressed set of a sheet along a disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# Halves of a compressed sheet

When the pieces of a sheet and the two copies of a surface on it fall into parts with one copy
each, the surface gets two sides: whether its copy is in the part. The pieces of the part then
colour the gaps of the sheet, changing at each point and constant round its corners and across
its edges inside.

## Main definitions

* `PatternedComplex.Pattern.IsSheetHalf`: a connected part with one copy of each side.
* `PatternedComplex.Pattern.halfSide`, `PatternedComplex.Pattern.halfColour`: the side of a point
  and the colour of a gap.
* `PatternedComplex.Pattern.halfVertices`, `PatternedComplex.Pattern.halfFaces`,
  `PatternedComplex.Pattern.halfEdgeEnds`: the numbers of the coloured surface.
* `PatternedComplex.Pattern.IsSheetHalf.halfSurface`: the surface parallel to the half.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.halfColour_gapBefore`,
  `PatternedComplex.Pattern.IsSheetHalf.halfColour_place`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable {S : Finset (Fin C.size)}

/-- A connected part of the compressed set with one of the two copies at each point. -/
structure IsSheetHalf (D : C.Pattern) (S : Finset (Fin C.size))
    (M : Finset (Fin (C.cut D).size)) : Prop where
  /-- It is a part of the compressed set. -/
  part : (C.cut D).IsPushablePart (D.compressedRegions S) M
  /-- It is connected. -/
  connected : ∀ a b : {d // d ∈ M}, Relation.EqvGen (fun a b : {d // d ∈ M} =>
    b.1 = (C.cut D).next a.1 ∨ b.1 = (C.cut D).flip a.1 ∨
      b.1 = (C.cut D).flip ((C.cut D).glue ((C.cut D).flip a.1))) a b
  /-- Of the two copies at a point one is in it. -/
  beside_flip : ∀ q,
    cutEquiv D (.beside (D.flipPoint q)) ∈ M ↔ cutEquiv D (.beside q) ∉ M

variable (D : C.Pattern) (M : Finset (Fin (C.cut D).size))

/-- The side of a point: whether the copy beside it is in the part. -/
noncomputable def halfSide (q : Point D.count) : Bool :=
  decide (cutEquiv D (.beside q) ∈ M)

/-- The colour of a gap: whether the segment after it is in the part. -/
noncomputable def halfColour (x : Place D.count) : Bool :=
  decide (cutEquiv D (.seg x) ∈ M)

/-- The vertices of the colour. -/
noncomputable def halfVertices : ℕ :=
  Nat.card (Quotient (C.vertexSetoid.comap
    (Subtype.val : {d // D.halfColour M ⟨d, 0⟩ = true} → Fin C.size)))

/-- The faces of the colour. -/
noncomputable def halfFaces : ℕ :=
  Nat.card (Quotient (D.faceSetoid.comap
    (Subtype.val : {x // D.halfColour M x = true} → Place D.count)))

/-- Twice the edges of the colour: its gaps, and again those on edges beside lakes. -/
noncomputable def halfEdgeEnds : ℕ :=
  Nat.card {x // D.halfColour M x = true} +
    Nat.card {x // D.halfColour M x = true ∧ C.kind (C.flip x.1) ≠ .glued}

variable {D M}

namespace IsSheetHalf

variable (h : D.IsSheetHalf S M)
include h

/-- The part is not glued and can be pushed off. -/
theorem pushable (hS : C.IsPushable S) : (C.cut D).IsPushable M :=
  h.part.pushable (isPushable_compressedRegions hS)

/-- The side changes from one side of an edge to the other. -/
theorem halfSide_flipPoint (q : Point D.count) :
    D.halfSide M (D.flipPoint q) = !D.halfSide M q := by
  simp only [halfSide, h.beside_flip q]
  by_cases e : cutEquiv D (.beside q) ∈ M <;> simp [e]

/-- The side changes along an arc. -/
theorem halfSide_arc (q : Point D.count) : D.halfSide M (D.arc q) = !D.halfSide M q := by
  rw [← h.halfSide_flipPoint]
  have e := h.part.next_mem (cutEquiv D (.beside (D.flipPoint q)))
  rw [cut_next] at e
  simp only [cutNext, D.flipPoint_flipPoint] at e
  simp only [halfSide, e]

/-- A coloured gap is on the sheet. -/
theorem mem_of_halfColour {x : Place D.count} (hx : D.halfColour M x = true) : x.1 ∈ S :=
  (mem_compressedRegions.1 (h.part.subset (of_decide_eq_true hx)) : D.IsCompressedDart S (.seg x))

/-- The colour before a point of the sheet is its side. -/
theorem halfColour_gapBefore {q : Point D.count} (hq : q.1 ∈ S) :
    D.halfColour M (D.gapBefore q) = D.halfSide M q := by
  have e := h.part.next_mem (cutEquiv D (.seg (D.gapBefore q)))
  rw [cut_next, D.cutNext_seg_eq_along (x := D.gapBefore q) (q := q) rfl rfl] at e
  simp only [halfColour, halfSide, decide_eq_decide, ← e]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have := h.part.flip_mem _ hm (by rw [cut_flip]; exact mem_compressedRegions.2 trivial)
    rwa [cut_flip] at this
  · have := h.part.flip_mem _ hm (by rw [cut_flip]; exact mem_compressedRegions.2 hq)
    rwa [cut_flip] at this

/-- The colour changes at a point. -/
theorem halfColour_place (hS : C.IsPushable S) {q : Point D.count} (hq : q.1 ∈ S) :
    D.halfColour M q.place = !D.halfSide M q := by
  have hq' : (D.arc q).1 ∈ S := (hS.mem_iff_of_sameRegion (D.sameRegion_arc q)).2 hq
  rw [← h.halfSide_arc, ← h.halfColour_gapBefore hq']
  have e₁ := h.part.next_mem (cutEquiv D (.seg (D.gapBefore (D.arc q))))
  have e₂ := h.part.next_mem (cutEquiv D (.along (D.arc q)))
  rw [cut_next, D.cutNext_seg_eq_along (x := D.gapBefore (D.arc q)) (q := D.arc q) rfl rfl] at e₁
  rw [cut_next] at e₂
  simp only [cutNext, D.arc_arc] at e₂
  simp only [halfColour, decide_eq_decide]
  exact e₂.trans e₁

/-- The colour is unchanged round a corner. -/
theorem halfColour_corner (d : Fin C.size) :
    D.halfColour M ⟨C.next d, 0⟩ = D.halfColour M ⟨d, Fin.last _⟩ := by
  have e := h.part.next_mem (cutEquiv D (.seg ⟨d, Fin.last _⟩))
  rw [cut_next, D.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) rfl rfl rfl] at e
  simp only [halfColour, e]

/-- The colour is unchanged across an edge inside the sheet. -/
theorem halfColour_mateGap (hb : C.HasSteadyBridges) {x : Place D.count}
    (hx : C.kind x.1 ≠ .glued) (hf : C.kind (C.flip x.1) = .glued) :
    D.halfColour M (D.mateGap x) = D.halfColour M x := by
  have key : ∀ y : Place D.count, C.kind (C.flip y.1) = .glued → C.kind y.1 ≠ .glued →
      D.halfColour M y = true → D.halfColour M (D.mateGap y) = true := fun y hy hy' hm => by
    have e := h.part.glue_mem ((C.cut D).flip (cutEquiv D (.seg y)))
      (by rw [(C.cut D).flip_flip]; exact of_decide_eq_true hm)
    rw [cut_flip, cut_glue, cut_flip] at e
    refine decide_eq_true ?_
    refine Eq.mp (congrArg (fun u => cutEquiv D u ∈ M) ?_) e
    simp only [cutFlip, cutGlue, hy, if_true]
    refine congrArg CutDart.seg (Place.ext_val ?_ ?_)
    · rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip hy' hy]
    · have := y.2.2
      simp only [val_mateGap, D.count_glue, D.count_flip]
      omega
  rw [Bool.eq_iff_iff]
  refine ⟨fun hm => ?_, key x hf hx⟩
  have := key (D.mateGap x) ?_ ?_ hm
  · rwa [mateGap_mateGap] at this
  · rw [fst_mateGap, hb.boundaryMate_eq_flip_glue_flip hx hf, C.flip_flip, C.kind_glue]
    exact hf
  · rw [fst_mateGap]
    exact kind_boundaryMate_ne hx

/-- The parallel surface of a half has no point on the sides of the cuts. -/
theorem isOnSegments_pushoff (hS : C.IsPushable S) :
    IsOnSegments (P := D) (pushoff (h.pushable hS)) := fun q => by
  have := h.part.count_pushoff_add (isPushable_compressedRegions hS) (cutEquiv D (.along q))
  rw [isOnSegments_compressed hS q] at this
  exact (Nat.add_eq_zero_iff.1 this.symm).1

/-- **The surface parallel to a half**, in the complex. -/
noncomputable def halfSurface (hS : C.IsPushable S) : C.Pattern :=
  Pattern.lift (h.isOnSegments_pushoff hS)

end IsSheetHalf

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
