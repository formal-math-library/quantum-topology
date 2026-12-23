/-
The part cut off at the quads of an end ball, and the colours on its old lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Node
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutPrism

/-!
# The part of an end ball

With the quads at the frontier of an end ball unglued, the lower copy and the quads make one
part of the cut complex. The pushed end ball colours the old lakes of this part: the colour `true`
is what is inside the band.

## Main definitions

* `PatternedComplex.Pattern.IsEndColour`: the colours of the pushed end ball on the part.

## Main results

* `IsEndPart.mem_of_capBand`: the band is in the part.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

open Classical in
/-- The colours of the pushed end ball on the part: a trivial side, inside the part and the band,
without the new lakes. -/
structure IsEndColour (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges)
    (hcap : C.HasSeparateCaps) (hs : P.IsCoorientation s) (N : Finset (Fin (C.cut P).size))
    (col : Place (h.pushed hS hcap hs).count → Bool) : Prop where
  /-- The side is trivial. -/
  isTrivialSide : (h.pushed hS hcap hs).IsTrivialSide col
  /-- The side is in the part. -/
  mem : ∀ x, (C.cut P).kind x.1 = .lake → col x = true → x.1 ∈ N
  /-- The new lakes are outside. -/
  beside : ∀ p i, col ⟨cutEquiv P (.beside p), i⟩ = false
  /-- An old lake starts inside exactly where it is off the band and has no point at its tail. -/
  zero : ∀ d ∈ N, P.IsOldLakeDart d → (col ⟨d, 0⟩ = true ↔ ¬ P.capBand s b K U d ∧
    ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) d)
  /-- One gap of each old lake dart of the part off the band is inside. -/
  middle : ∀ x, x.1 ∈ N → P.IsOldLakeDart x.1 → (col x = true ↔ ¬ P.capBand s b K U x.1 ∧
    (x.2 : ℕ) = if bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) x.1 then 1 else 0)

namespace IsEndPart

variable {h : P.IsEndBall s K b U} {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndPart h N)
include hN

/-- The sides at the lower points are in the part. -/
theorem along_mem {p : Point P.count} (hp : P.IsLowerPoint s b U p) :
    cutEquiv P (.along p) ∈ N := by
  rw [← hN.flip_mem, cut_flip]
  exact (hN.beside_mem p).2 hp

variable (hs : P.IsCoorientation s)
include hs

/-- The lowest segment of an end joined to a quad is in the part. -/
theorem seg_zero_mem {v : Fin C.size} (hv : P.IsExitVertical K U v) :
    cutEquiv P (.seg ⟨v, 0⟩) ∈ N := by
  obtain ⟨a, hl⟩ := h.isLowerPoint_of_exitVertical hs hv
  rw [← hN.next_mem, cut_next,
    P.cutNext_seg_eq_along (x := ⟨v, 0⟩) (q := ⟨v, ⟨0, a⟩⟩) rfl rfl]
  exact hN.along_mem hl

/-- **The band is in the part.** -/
theorem mem_of_capBand {d : Fin (C.cut P).size} (hd : P.capBand s b K U d) : d ∈ N := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [capBand_cutEquiv] at hd
  have hend : ∀ x, P.IsExitEnd K U x → cutEquiv P (.seg ⟨x, 0⟩) ∈ N := fun x hx => by
    rcases IsEndBall.isExitVertical_of_isExitEnd hx with hv | hv | hv
    · exact hN.seg_zero_mem hs hv
    · rw [← hN.rot_mem, rot_seg_zero]
      exact hN.seg_zero_mem hs hv
    · rw [← hN.rot_mem, ← hN.rot_mem, rot_seg_zero, rot_seg_zero]
      exact hN.seg_zero_mem hs hv
  rcases u with x | p | p
  · rcases hd with ⟨h0, hx⟩ | ⟨hl, hx⟩
    · rw [show x = ⟨x.1, 0⟩ from Place.ext_val rfl h0]
      exact hend _ hx
    · rw [← hN.flip_mem, cut_flip, show P.cutFlip (.seg x) = .seg ⟨C.flip x.1, 0⟩ from
        congrArg CutDart.seg (Place.ext_val rfl (by simp [hl]))]
      exact hend _ hx
  · exact hN.along_mem hd
  · exact (hN.beside_mem p).2 hd

end IsEndPart

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
