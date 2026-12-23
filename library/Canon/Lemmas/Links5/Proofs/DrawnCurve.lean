/-
A curve drawn on the boundary of a complex and its sides.
-/
import Canon.Lemmas.Links5.Proofs.FlagChart
import Canon.Lemmas.Links5.Proofs.FlagDisc
import Canon.Lemmas.Links5.Proofs.SideInclusion

/-!
# A curve drawn on the boundary and its sides

The arcs of a surface in the lakes make up a curve on the boundary of the complex, and the marked
edges a graph. The colours of a colouring are two closed sets with the curve in common.

## Main definitions

* `Links5.rimSet`, `Links5.markSet`, `Links5.sideSet`: the curve, the graph and a side of the curve.

## Main results

* `Links5.sideSet_union`, `Links5.sideSet_inter`: the two sides.
-/

open Equiv Set StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} (hsep : C.HasSeparateCaps)

variable (P) in
/-- The curve on the boundary made of the arcs of a surface. -/
def rimSet : Set (DrawnSurface P hsep) :=
  edgeSet (drawnChanges hsep) {φ | ∃ p, φ.1.1 = .along p}

variable (P) in
/-- The graph of the marked edges on the boundary. -/
def markSet : Set (DrawnSurface P hsep) :=
  edgeSet (drawnChanges hsep) {φ | ∃ x, φ.1.1 = .seg x ∧ C.mark x.1 = true}

/-- The pieces of the colour `true` on the boundary. -/
def sideSet (col : Place P.count → Bool) : Set (DrawnSurface P hsep) :=
  {q | ∃ φ : LakeSide P × Bool, InColour P col φ.1.1 ∧ ∃ z, FlagSpace.point _ φ z = q}

variable {hsep} {col : Place P.count → Bool}

/-- A side is the image of the surface made of its pieces. -/
theorem range_sideInclusion (hcol : P.IsColouring col) :
    range (sideInclusion hsep hcol) = sideSet hsep col := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨φ, z, rfl⟩ := FlagSpace.exists_point p
    exact ⟨toDrawn φ, φ.1.2, z, rfl⟩
  · rintro ⟨φ, hφ, z, rfl⟩
    obtain ⟨ψ, rfl⟩ := exists_toDrawn hφ
    exact ⟨.point _ ψ z, rfl⟩

/-- Finitely many pieces have a compact union. -/
theorem isCompact_sideSet (hcol : P.IsColouring col) : IsCompact (sideSet hsep col) := by
  rw [← range_sideInclusion hcol]
  exact isCompact_range (continuous_sideInclusion hsep hcol)

/-- Every side of a piece in a lake has one of the two colours. -/
theorem inColour_or_not (u : LakeSide P) :
    InColour P col u.1 ∨ InColour P (fun x => !col x) u.1 := by
  obtain ⟨x | p | p, h⟩ := u
  · cases e : col x
    · exact .inr ⟨h, by simp [e]⟩
    · exact .inl ⟨h, e⟩
  · cases e : col (P.gapBefore p)
    · exact .inr ⟨h, by simp [e]⟩
    · exact .inl ⟨h, e⟩
  · exact h.elim

/-- The two sides are the boundary. -/
theorem sideSet_union : sideSet hsep col ∪ sideSet hsep (fun x => !col x) = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨φ, z, rfl⟩ := FlagSpace.exists_point q
  exact (inColour_or_not φ.1).imp (fun h => ⟨φ, h, z, rfl⟩) fun h => ⟨φ, h, z, rfl⟩

/-- A side of a piece does not have both colours. -/
theorem not_inColour {u : P.CutDart} (h : InColour P (fun x => !col x) u) : ¬ InColour P col u := by
  intro h'
  obtain x | p | p := u
  · exact absurd h'.2 (by simpa using h.2)
  · exact absurd h'.2 (by simpa using h.2)
  · exact h

/-- Flags of one point have one colour unless the point is on the curve. -/
theorem inColour_iff_or_mem_rimSet (hcol : P.IsColouring col) {φ ψ : LakeSide P × Bool}
    {z : stdSimplex ℝ (Fin 3)}
    (h : SharesCells (drawnChanges hsep) z.1 φ ψ) :
    (InColour P col φ.1.1 ↔ InColour P col ψ.1.1) ∨ FlagSpace.point _ φ z ∈ rimSet P hsep := by
  induction h with
  | rel u v h =>
    obtain ⟨i, hi, rfl⟩ := h
    fin_cases i
    · exact .inl Iff.rfl
    · left
      obtain ⟨u, _ | _⟩ := u
      · have := inColour_cutNext_iff hcol (nextLake.symm u).1
        rw [← val_nextLake, Equiv.apply_symm_apply] at this
        exact this
      · show _ ↔ InColour P col (nextLake u).1
        rw [val_nextLake, inColour_cutNext_iff hcol]
    · obtain ⟨⟨x | p | p, h⟩, b⟩ := u
      · exact .inl (inColour_segmentMate_iff hsep hcol (.seg x)).symm
      · exact .inr ⟨_, ⟨p, rfl⟩, z, hi, rfl⟩
      · exact h.elim
  | refl u => exact .inl Iff.rfl
  | symm u v h ih =>
    rw [show FlagSpace.point (drawnChanges hsep) v z = FlagSpace.point _ u z from
      FlagSpace.point_eq_point_iff.2 ⟨rfl, h.symm⟩]
    exact ih.imp Iff.symm id
  | trans u v w h h' ih ih' =>
    rw [show FlagSpace.point (drawnChanges hsep) v z = FlagSpace.point _ u z from
      FlagSpace.point_eq_point_iff.2 ⟨rfl, h.symm⟩] at ih'
    rcases ih with ih | ih
    · exact ih'.imp ih.trans id
    · exact .inr ih

/-- The border of a side is the curve. -/
theorem image_border (hcol : P.IsColouring col) :
    sideInclusion hsep hcol '' border (sideChanges hsep hcol) = rimSet P hsep := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨⟨x | p | p, h⟩, b⟩, z, hφ, hz, rfl⟩, rfl⟩
    · exact absurd ((mateChange_eq_self_iff (mateSide_mateSide hsep hcol)).1 hφ)
        (mateSide_seg_ne hsep hcol h)
    · exact ⟨toDrawn (⟨.along p, h⟩, b), ⟨p, rfl⟩, z, hz, rfl⟩
    · exact h.elim
  · have key : ∀ (p : Point P.count) (h : InColour P col (.along p)) b z, z.1 2 = 0 →
        FlagSpace.point (drawnChanges hsep) (toDrawn (⟨.along p, h⟩, b)) z ∈
          sideInclusion hsep hcol '' border (sideChanges hsep hcol) := fun p h b z hz =>
      ⟨_, ⟨(⟨.along p, h⟩, b), z, (mateChange_eq_self_iff (mateSide_mateSide hsep hcol)).2 rfl, hz,
        rfl⟩, rfl⟩
    rintro _ ⟨⟨⟨_, h⟩, b⟩, ⟨p, rfl⟩, z, hz, rfl⟩
    by_cases hp : col (P.gapBefore p) = true
    · exact key p ⟨h, hp⟩ b z hz
    · have e := hcol.arc p h
      rw [hcol.point (P.arc p) ((P.kind_arc p).trans h)] at e
      have hp' : InColour P col (.along (P.arc p)) :=
        ⟨(P.kind_arc p).trans h, by simpa [hp] using e⟩
      rw [← FlagSpace.point_step (s := drawnChanges hsep) (i := 2) hz]
      rw [drawnChanges_two]
      exact key (P.arc p) hp' (!b) z hz

/-- The two sides meet in the curve. -/
theorem sideSet_inter (hcol : P.IsColouring col) :
    sideSet hsep col ∩ sideSet hsep (fun x => !col x) = rimSet P hsep := by
  refine Subset.antisymm ?_ (subset_inter ?_ ?_)
  · rintro _ ⟨⟨φ, hφ, z, rfl⟩, ψ, hψ, w, e⟩
    obtain ⟨rfl, h⟩ := FlagSpace.point_eq_point_iff.1 e
    exact (inColour_iff_or_mem_rimSet hcol h.symm).resolve_left fun h =>
      not_inColour hψ (h.1 hφ)
  · rw [← image_border hcol, ← range_sideInclusion hcol]
    exact image_subset_range _ _
  · rw [← image_border hcol.not, ← range_sideInclusion hcol.not]
    exact image_subset_range _ _

/-- The inside of a side is open. -/
theorem isOpen_sideSet_diff (hcol : P.IsColouring col) :
    IsOpen (sideSet hsep col \ rimSet P hsep) := by
  have e : sideSet hsep col \ rimSet P hsep = (sideSet hsep fun x => !col x)ᶜ := by
    rw [← sideSet_inter hcol, sdiff_self_inter]
    refine Subset.antisymm (fun x hx => hx.2) fun x hx => ⟨?_, hx⟩
    exact (sideSet_union (hsep := hsep) (col := col) ▸ mem_univ x).resolve_right hx
  rw [e]
  exact (isCompact_sideSet hcol.not).isClosed.isOpen_compl

/-- **A disc side is a disc** with the curve as its circle. -/
theorem isDisk_sideSet (hreg : C.HasRegularVertices) (hcol : P.IsColouring col)
    (h : P.IsDiscSide col) {p : Point P.count} (hp : C.kind p.1 = .lake) :
    MarkedSurface.IsDisk (sideSet hsep col) (rimSet P hsep) := by
  obtain ⟨q, hq⟩ : ∃ q, InColour P col (.along q) := by
    by_cases h : col (P.gapBefore p) = true
    · exact ⟨p, hp, h⟩
    · have e := hcol.arc p hp
      rw [hcol.point (P.arc p) ((P.kind_arc p).trans hp)] at e
      exact ⟨P.arc p, (P.kind_arc p).trans hp, by simpa [h] using e⟩
  obtain ⟨e, he⟩ := exists_homeomorph_closedBall
    (isBorderedSurface_darts (next := nextSide hcol) (mateSide_mateSide hsep hcol))
    ((isConnected_side_iff hsep hcol).2 (isDiscSide_iff.1 h).1)
    ((eulerChar_side hsep hcol hreg).trans (isDiscSide_iff.1 h).2)
    (x₀ := (⟨.along q, hq⟩, false)) ((mateChange_eq_self_iff _).2 rfl)
  refine ⟨fun z => sideInclusion hsep hcol (e.symm z), ?_, ?_, ?_⟩
  · exact (((continuous_sideInclusion hsep hcol).comp e.symm.continuous).isClosedEmbedding
      ((sideInclusion_injective hsep hcol).comp e.symm.injective)).isEmbedding
  · rw [← range_sideInclusion hcol]
    exact e.symm.surjective.range_comp _
  · rw [← image_border hcol]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, (he _).1 (by rwa [e.apply_symm_apply]), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, (he y).2 hy, congrArg (sideInclusion hsep hcol) (e.symm_apply_apply y)⟩

end Links5
