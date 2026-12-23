/-
Words of crossings of one strand with a block of strands, with either sign of the crossings, and
their reading from lists of strands sorted by abscissa.
-/
import Canon.Lemmas.Tangle.Ribbon.Braiding
import Mathlib.Data.Real.Basic

/-!
# One strand passing a block of strands

* `TangleB.RibbonCat.strandPass p s l w r`: the word in which a strand of sign `s` passes the
  strands of `w` from their left to their right, with crossings of sign `p`; for `p = true` it is
  `TangleB.RibbonCat.strandOver`.
* `TangleB.RibbonCat.blockPass p s l w r`: the word in which a strand of sign `s` passes the
  strands of `w` from their right to their left, the strands of `w` being the first branches of
  the crossings, of sign `p`; for `p = true` it is the word `braidSlabs l w [s] r` of the
  braiding of `w` with the strand.
* `TangleB.RibbonCat.map_eq_strandPass`, `TangleB.RibbonCat.reverse_map_eq_blockPass`: these
  words as lists of slabs indexed by the strands of the block, each slab with the strands of
  smaller abscissa on its left and those of greater abscissa on its right.
-/

open Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-- The word of slabs in which a strand of sign `s` passes the strands of `w`, from their left
to their right, between the passive strands `l` and `r`, with crossings of sign `p`: the strand
is in front for `p = true` and behind for `p = false`. -/
def strandPass (p s : Bool) : (l w r : List Bool) → List (Slab sig)
  | _, [], _ => []
  | l, t :: w, r => ⟨l, Gen.box (S := sig) (p, s, t), w ++ r⟩ :: strandPass p s (l ++ [t]) w r

theorem strandPass_true (s : Bool) (l w r : List Bool) :
    strandPass true s l w r = strandOver s l w r := by
  induction w generalizing l with
  | nil => rfl
  | cons t w ih => simp [strandPass, strandOver, ih]

theorem isPath_strandPass (p s : Bool) (l w r : List Bool) :
    IsPath (S := sig) (l ++ s :: (w ++ r)) (strandPass p s l w r) (l ++ (w ++ s :: r)) := by
  induction w generalizing l with
  | nil => exact (rfl : l ++ s :: ([] ++ r) = l ++ ([] ++ s :: r))
  | cons t w ih =>
    refine ⟨rfl, ?_⟩
    exact isPath_cast (ih (l ++ [t])) (by simp [Slab.tgt, Gen.cod]) (by simp)

/-- The word of slabs in which a strand of sign `s` passes the strands of `w`, from their right
to their left, between the passive strands `l` and `r`: the strands of `w` are the first
branches of the crossings, of sign `p`, so the strands of `w` are in front for `p = true`. -/
def blockPass (p s : Bool) : (l w r : List Bool) → List (Slab sig)
  | _, [], _ => []
  | l, t :: w, r => blockPass p s (l ++ [t]) w r ++ [⟨l, Gen.box (S := sig) (p, t, s), w ++ r⟩]

theorem blockPass_true (s : Bool) (l w r : List Bool) :
    blockPass true s l w r = braidSlabs l w [s] r := by
  induction w generalizing l with
  | nil => rfl
  | cons t w ih => simp [blockPass, braidSlabs, strandOver, ih]

theorem isPath_blockPass (p s : Bool) (l w r : List Bool) :
    IsPath (S := sig) (l ++ (w ++ s :: r)) (blockPass p s l w r) (l ++ s :: (w ++ r)) := by
  induction w generalizing l with
  | nil => exact (rfl : l ++ ([] ++ s :: r) = l ++ s :: ([] ++ r))
  | cons t w ih =>
    refine IsPath.append (Y := l ++ t :: s :: (w ++ r)) ?_ ⟨?_, ?_⟩
    · exact isPath_cast (ih (l ++ [t])) (by simp) (by simp)
    · simp [Slab.src, Gen.dom]
    · show l ++ ([s, t] ++ (w ++ r)) = l ++ s :: (t :: w ++ r)
      simp

/-! ### Strands sorted by abscissa -/

/-- In a list of strands with increasing abscissas, the strands on the left of a given strand
are those before it. -/
theorem filter_lt_of_pairwise {L R : List (ℝ × Bool)} {t : ℝ × Bool}
    (h : (L ++ t :: R).Pairwise fun a b => a.1 < b.1) :
    (L ++ t :: R).filter (fun a => decide (a.1 < t.1)) = L := by
  rw [List.pairwise_append] at h
  obtain ⟨-, hR, hLR⟩ := h
  rw [List.pairwise_cons] at hR
  rw [List.filter_append, List.filter_cons_of_neg (by simp),
    List.filter_eq_self.2 fun a ha => by simpa using hLR a ha t List.mem_cons_self,
    List.filter_eq_nil_iff.2 fun a ha => by simpa using (hR.1 a ha).le, List.append_nil]

/-- In a list of strands with increasing abscissas, the strands on the right of a given strand
are those after it. -/
theorem filter_gt_of_pairwise {L R : List (ℝ × Bool)} {t : ℝ × Bool}
    (h : (L ++ t :: R).Pairwise fun a b => a.1 < b.1) :
    (L ++ t :: R).filter (fun a => decide (t.1 < a.1)) = R := by
  rw [List.pairwise_append] at h
  obtain ⟨-, hR, hLR⟩ := h
  rw [List.pairwise_cons] at hR
  rw [List.filter_append, List.filter_cons_of_neg (by simp),
    List.filter_eq_nil_iff.2 fun a ha => by
      simpa using (hLR a ha t List.mem_cons_self).le,
    List.filter_eq_self.2 fun a ha => by simpa using hR.1 a ha, List.nil_append]

/-- The word of a strand passing a block from left to right, read strand by strand: each
crossing has on its left the strands of smaller abscissa and on its right those of greater
abscissa. -/
theorem map_eq_strandPass (p s : Bool) (B : List (ℝ × Bool)) :
    ∀ (L R : List (ℝ × Bool)), (L ++ B ++ R).Pairwise (fun a b => a.1 < b.1) →
      B.map (fun b => (⟨((L ++ B ++ R).filter fun a => decide (a.1 < b.1)).map Prod.snd,
        Gen.box (S := sig) (p, s, b.2),
        ((L ++ B ++ R).filter fun a => decide (b.1 < a.1)).map Prod.snd⟩ : Slab sig)) =
      strandPass p s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd) := by
  induction B with
  | nil => intro L R _; rfl
  | cons t B ih =>
    intro L R h
    have e : L ++ t :: B ++ R = L ++ [t] ++ B ++ R := by simp
    have h' : (L ++ t :: (B ++ R)).Pairwise fun a b => a.1 < b.1 := by simpa using h
    have e' : L ++ t :: B ++ R = L ++ t :: (B ++ R) := by simp
    rw [List.map_cons, List.map_cons, strandPass]
    congr 1
    · rw [e', filter_lt_of_pairwise h', filter_gt_of_pairwise h', List.map_append]
    · rw [e]
      have := ih (L ++ [t]) R (by rw [← e]; exact h)
      rw [this, List.map_append]
      rfl

/-- The word of a strand passing a block from right to left, read strand by strand in the
order of the block and then reversed: each crossing has on its left the strands of smaller
abscissa and on its right those of greater abscissa. -/
theorem reverse_map_eq_blockPass (p s : Bool) (B : List (ℝ × Bool)) :
    ∀ (L R : List (ℝ × Bool)), (L ++ B ++ R).Pairwise (fun a b => a.1 < b.1) →
      (B.map (fun b => (⟨((L ++ B ++ R).filter fun a => decide (a.1 < b.1)).map Prod.snd,
        Gen.box (S := sig) (p, b.2, s),
        ((L ++ B ++ R).filter fun a => decide (b.1 < a.1)).map Prod.snd⟩ : Slab sig))).reverse =
      blockPass p s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd) := by
  induction B with
  | nil => intro L R _; rfl
  | cons t B ih =>
    intro L R h
    have e : L ++ t :: B ++ R = L ++ [t] ++ B ++ R := by simp
    have h' : (L ++ t :: (B ++ R)).Pairwise fun a b => a.1 < b.1 := by simpa using h
    have e' : L ++ t :: B ++ R = L ++ t :: (B ++ R) := by simp
    rw [List.map_cons, List.map_cons, List.reverse_cons, blockPass]
    congr 1
    · rw [e]
      have := ih (L ++ [t]) R (by rw [← e]; exact h)
      rw [this, List.map_append]
      rfl
    · rw [e', filter_lt_of_pairwise h', filter_gt_of_pairwise h', List.map_append]

end RibbonCat

end TangleB
