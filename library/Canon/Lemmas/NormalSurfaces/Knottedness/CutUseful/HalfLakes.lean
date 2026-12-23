/-
Discs on the surface parallel to a half are discs in the old lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.DiscInLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.PartKey
import Canon.Lemmas.NormalSurfaces.Knottedness.SheetSide

/-!
# The surface parallel to a half avoids the cut

When a surface has no point on the new lakes of the other side, the surface parallel to a half of
the compressed sheet avoids the cuts. So a disc among its components that crosses the pattern at
most three times has a trivial side without the sheet.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.count_halfSurface_along`.
* `PatternedComplex.Pattern.IsSheetHalf.exists_trivialSide_of_count_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {D : (C.cut P).Pattern} {M : Finset (Fin ((C.cut P).cut D).size)}

/-- The surface parallel to a half has no point on the sides of the cut. -/
theorem IsSheetHalf.count_halfSurface_along (h : D.IsSheetHalf (P.sheetLakes s b) M)
    (hS : (C.cut P).IsPushable (P.sheetLakes s b))
    (hoff : ∀ p, s p ≠ b → D.count (cutEquiv P (.beside p)) = 0) (p : Point P.count) :
    (h.halfSurface hS).count (cutEquiv P (.along p)) = 0 := by
  classical
  have hnone : ∀ u : P.CutDart, (∀ q, u ≠ .beside q) → cutEquiv P u ∉ P.sheetLakes s b :=
    fun u hu e => by
      rw [mem_sheetLakes] at e
      rcases u with x | q | q
      exacts [e.elim, e.elim, hu q rfl]
  have hprev : (C.cut P).next⁻¹ (cutEquiv P (.along p)) = cutEquiv P (.seg (P.gapBefore p)) := by
    rw [Perm.inv_eq_iff_eq, cut_next]
    exact congrArg (cutEquiv P)
      (P.cutNext_seg_eq_along (x := P.gapBefore p) (q := p) rfl rfl).symm
  have h₁ : ¬ D.IsHalfTail M (cutEquiv P (.along p)) := fun e => by
    refine hnone _ ?_ (?_ : cutEquiv P (P.cutFlip (.seg (P.gapBefore p))) ∈ _)
    · simp [cutFlip]
    · have := ((h.isHalfTail_iff hS _).1 e).1.2.2
      rwa [hprev, cut_flip] at this
  have h₂ : ¬ D.IsHalfTail M ((C.cut P).flip (cutEquiv P (.along p))) := fun e => by
    rw [cut_flip] at e
    obtain ⟨⟨hd, -, hm⟩, -⟩ := (h.isHalfTail_iff hS _).1 e
    obtain ⟨r, hr⟩ : ∃ r, (C.cut P).next⁻¹ (cutEquiv P (P.cutFlip (.along p))) =
        cutEquiv P (.beside r) := ⟨P.flipPoint (P.arc p), by
      rw [Perm.inv_eq_iff_eq, cut_next]
      simp [cutFlip, cutNext, P.arc_arc]⟩
    rw [hr, cut_flip] at hm
    exact hnone _ (by simp [cutFlip]) hm
  rw [h.count_halfSurface hS, if_neg h₁, if_neg h₂, offCount, add_zero, Nat.add_zero]
  split
  · next ho =>
    rw [← D.count_flip, cut_flip]
    refine hoff p fun e => ho.2 ?_
    rw [cut_flip, mem_sheetLakes]
    exact e
  · rfl

/-- **A disc among the components of the surface parallel to a half has a trivial side off the
sheet.** -/
theorem IsSheetHalf.exists_trivialSide_of_count_le (h : D.IsSheetHalf (P.sheetLakes s b) M)
    (hS : (C.cut P).IsPushable (P.sheetLakes s b))
    (hoff : ∀ p, s p ≠ b → D.count (cutEquiv P (.beside p)) = 0) (hG : C.IsGoodStage)
    (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hclass : ¬ C.IsNull (P.signedCount s)) {Q : (C.cut P).Pattern} (hQd : Q.IsDisc)
    (hcr : Q.crossings ≤ 3) (hle : ∀ d, Q.count d ≤ (h.halfSurface hS).count d) :
    ∃ R, Q.IsTrivialSide R ∧ ∀ x : Place Q.count, x.1 ∈ P.sheetLakes s b → R x = false := by
  have hQ : IsOnSegments Q := fun p =>
    Nat.le_zero.1 ((hle _).trans (h.count_halfSurface_along hS hoff p).le)
  obtain ⟨R, hR, hfalse⟩ := hG.exists_trivialSide_cut hs hconn hclass hQ hQd hcr
  refine ⟨R, hR, fun ⟨d, i⟩ hd => ?_⟩
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [mem_sheetLakes] at hd
  rcases u with x | p | p
  exacts [hd.elim, hd.elim, hfalse p i]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
