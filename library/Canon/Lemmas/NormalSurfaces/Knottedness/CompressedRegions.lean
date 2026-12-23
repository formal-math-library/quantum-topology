/-
Compressing the surface parallel to a set of lakes along a surface on it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffKey

/-!
# Compressed surfaces

Let `S` be lakes without common edges, for instance the new lakes on one side of a cut, and `D` a
surface. In the complex cut along `D` the pieces of `S` and the two copies of `D` make up a set of
regions whose parallel surface avoids the cuts: it is a surface of the complex with the points of
the surface parallel to `S` and two for each point of `D` away from `S`. When the arcs in which `D`
meets `S` are counted as chords, its key is at most that of `S` plus the crossings of `D` twice
less eight times its Euler characteristic: compressing along a disc adds two to the Euler
characteristic.

## Main definitions

* `PatternedComplex.Pattern.compressedRegions`: the pieces of `S` and the copies of `D`.
* `PatternedComplex.Pattern.compressedSurface`: the surface in the complex.

## Main results

* `PatternedComplex.Pattern.count_compressedSurface`: its numbers of points.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {S : Finset (Fin C.size)}

/-- No two regions of the set have an edge in common. -/
def IsApart (S : Finset (Fin C.size)) : Prop :=
  ∀ d ∈ S, C.flip d ∉ S

namespace Pattern

variable (D : C.Pattern)

/-- The darts of the pieces of a set and of the two copies of a surface. -/
def IsCompressedDart (S : Finset (Fin C.size)) : D.CutDart → Prop
  | .seg x => x.1 ∈ S
  | .along q => q.1 ∈ S
  | .beside _ => True

open Classical in
/-- The pieces of a set and the two copies of a surface, in the complex cut along the surface. -/
noncomputable def compressedRegions (S : Finset (Fin C.size)) : Finset (Fin (C.cut D).size) :=
  Finset.univ.filter fun u => D.IsCompressedDart S ((cutEquiv D).symm u)

variable {D}

/-- Membership in the compressed set. -/
@[simp]
theorem mem_compressedRegions {u : D.CutDart} :
    cutEquiv D u ∈ D.compressedRegions S ↔ D.IsCompressedDart S u := by
  simp [compressedRegions]

/-- The pieces and the copies can be pushed off. -/
theorem isPushable_compressedRegions (hS : C.IsPushable S) :
    (C.cut D).IsPushable (D.compressedRegions S) := by
  refine ⟨fun d => ?_, fun d hd => ?_, fun d hd => ?_, fun d => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
  · rw [cut_next, mem_compressedRegions, mem_compressedRegions]
    rcases u with x | q | q
    · by_cases h : x.2.1 < D.count x.1
      · rw [cutNext, dif_pos h]
        rfl
      · rw [cutNext, dif_neg h]
        exact hS.next_mem x.1
    · exact hS.mem_iff_of_sameRegion (D.sameRegion_arc q)
    · exact Iff.rfl
  · rw [mem_compressedRegions] at hd
    rw [cut_kind]
    rcases u with x | q | q
    · exact hS.not_glued _ hd
    · exact hS.not_glued _ hd
    · exact RegionKind.noConfusion
  · rw [cut_kind] at hd
    rw [cut_flip, mem_compressedRegions]
    rcases u with x | q | q
    · exact hS.flip_notMem_of_cap _ hd
    · exact (q.2.cast (D.count_eq_zero_of_cap _ hd)).elim0
    · cases hd
  · rw [cut_glue, cut_flip, cut_flip, mem_compressedRegions, mem_compressedRegions]
    rcases u with x | q | q
    · by_cases h : C.kind x.1 = .glued
      · simp only [cutGlue, if_pos h, cutFlip, IsCompressedDart]
        exact hS.flip_glue_mem x.1
      · simp only [cutGlue, if_neg h]
    · by_cases h : C.kind q.1 = .glued
      · simp only [cutGlue, if_pos h, cutFlip, IsCompressedDart]
      · simp only [cutGlue, if_neg h]
    · exact Iff.rfl

/-- Away from a set: neither the dart nor its flip is in it. -/
def IsOff (S : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  d ∉ S ∧ C.flip d ∉ S

/-- Being away is seen alike from both ends. -/
theorem isOff_flip (d : Fin C.size) : IsOff S (C.flip d) ↔ IsOff S d := by
  rw [IsOff, IsOff, C.flip_flip, and_comm]

/-- Before a point of `D` the compressed surface has a point on every segment away from `S`. -/
theorem isHeadMark_seg_of_lt {d : Fin C.size} (i : Fin (D.count d + 1)) (h : i.1 < D.count d) :
    IsHeadMark (D.compressedRegions S) (cutEquiv D (.seg ⟨d, i⟩)) ↔ IsOff S d := by
  rw [IsHeadMark, cut_flip, cut_next, D.cutNext_seg_eq_along (q := ⟨d, ⟨i.1, h⟩⟩) rfl rfl,
    cut_flip, mem_compressedRegions, mem_compressedRegions, mem_compressedRegions]
  simp [cutFlip, IsCompressedDart, IsOff]

/-- At the end of an edge the compressed surface follows the one parallel to `S`. -/
theorem isHeadMark_seg_last (d : Fin C.size) :
    IsHeadMark (D.compressedRegions S) (cutEquiv D (.seg ⟨d, Fin.last _⟩)) ↔ IsHeadMark S d := by
  rw [IsHeadMark, cut_flip, cut_next, D.cutNext_seg_eq_seg (y := ⟨C.next d, 0⟩) rfl rfl rfl,
    cut_flip, mem_compressedRegions, mem_compressedRegions, mem_compressedRegions]
  rfl

/-- At the start of an edge the compressed surface follows the one parallel to `S`. -/
theorem isTailMark_seg_zero (hS : C.IsPushable S) (d : Fin C.size) :
    IsTailMark (D.compressedRegions S) (cutEquiv D (.seg ⟨d, 0⟩)) ↔ IsTailMark S d := by
  rw [← (isPushable_compressedRegions hS).isHeadMark_flip, cut_flip, ← hS.isHeadMark_flip d]
  refine Iff.trans (Iff.of_eq (congrArg (IsHeadMark _) (congrArg (cutEquiv D)
    (congrArg CutDart.seg ?_)))) (isHeadMark_seg_last (C.flip d))
  exact Place.ext_val rfl (by simp [D.count_flip])

/-- After a point of `D` the compressed surface has a point on every segment away from `S`. -/
theorem isTailMark_seg_of_pos (hS : C.IsPushable S) {d : Fin C.size} (i : Fin (D.count d + 1))
    (h : 0 < i.1) :
    IsTailMark (D.compressedRegions S) (cutEquiv D (.seg ⟨d, i⟩)) ↔ IsOff S d := by
  rw [← (isPushable_compressedRegions hS).isHeadMark_flip, cut_flip, ← isOff_flip d]
  exact isHeadMark_seg_of_lt (d := C.flip d) ⟨D.count d - i.1, by rw [D.count_flip]; omega⟩
    (by have := D.count_flip d; show D.count d - i.1 < _; omega)

/-- The compressed surface has no point on the sides of the cuts. -/
theorem isOnSegments_compressed (hS : C.IsPushable S) :
    IsOnSegments (P := D) (pushoff (isPushable_compressedRegions (D := D) hS)) := by
  intro q
  have h : cutEquiv D (.beside q) ∈ D.compressedRegions S := mem_compressedRegions.2 trivial
  refine markCount_eq_zero (fun ht => ht.2.1 ?_) fun hh => hh.2.1 ?_ <;>
    rwa [cut_flip]

/-- **The compressed surface**: parallel to the pieces and the copies, in the complex. -/
noncomputable def compressedSurface (D : C.Pattern) (hS : C.IsPushable S) : C.Pattern :=
  lift (isOnSegments_compressed (D := D) hS)

open Classical in
/-- The numbers of points of a surface away from a set. -/
noncomputable def offCount (D : C.Pattern) (S : Finset (Fin C.size)) (d : Fin C.size) : ℕ :=
  if IsOff S d then D.count d else 0

/-- A sum over the numbers on a dart that is one value at the first and one at all others. -/
private theorem sum_ite_first {n : ℕ} {Q : Fin (n + 1) → Prop} [DecidablePred Q] {a b : Prop}
    [Decidable a] [Decidable b] (h0 : Q 0 ↔ a) (hs : ∀ i : Fin n, Q i.succ ↔ b) :
    ∑ i, (if Q i then 1 else 0) = (if a then 1 else 0) + if b then n else 0 := by
  rw [Fin.sum_univ_succ]
  simp only [h0, hs]
  split_ifs <;> simp

/-- A sum over the numbers on a dart that is one value at the last and one at all others. -/
private theorem sum_ite_last {n : ℕ} {Q : Fin (n + 1) → Prop} [DecidablePred Q] {a b : Prop}
    [Decidable a] [Decidable b] (hl : Q (Fin.last n) ↔ a) (hs : ∀ i : Fin n, Q i.castSucc ↔ b) :
    ∑ i, (if Q i then 1 else 0) = (if b then n else 0) + if a then 1 else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [hl, hs]
  split_ifs <;> simp

/-- **The points of the compressed surface**: those beside `S` and two for each point of `D` away
from it. -/
theorem count_compressedSurface (hS : C.IsPushable S) (d : Fin C.size) :
    (D.compressedSurface hS).count d =
      (pushoff hS).count d + 2 * D.offCount S d := by
  classical
  show ∑ i, markCount (IsTailMark (D.compressedRegions S)) (IsHeadMark (D.compressedRegions S))
      (cutEquiv D (.seg ⟨d, i⟩)) = markCount (IsTailMark S) (IsHeadMark S) d + 2 * D.offCount S d
  simp only [markCount, Finset.sum_add_distrib]
  rw [sum_ite_first (a := IsTailMark S d) (b := IsOff S d) (isTailMark_seg_zero hS d)
      (fun i => isTailMark_seg_of_pos hS i.succ (Nat.succ_pos i.1)),
    sum_ite_last (a := IsHeadMark S d) (b := IsOff S d) (isHeadMark_seg_last d)
      (fun i => isHeadMark_seg_of_lt i.castSucc i.2)]
  simp only [offCount]
  split_ifs <;> omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
