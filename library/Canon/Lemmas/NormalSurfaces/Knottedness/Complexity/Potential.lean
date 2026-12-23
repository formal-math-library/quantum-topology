/-
Potentials on the sphere of a cell for closed cochains of its edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Count
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Potentials on the spheres of the cells

The spheres of the cells are a surface given by flags all of whose components are spheres.  Hence
values on the darts in a finite group, opposite on the two darts of an edge and with sum zero
round every region, are the differences of values at the tails: every closed curve on a sphere
has two sides.

## Main results

* `PatternedComplex.exists_rimPotential`: rim sums zero are differences along the rims.
* `PatternedComplex.IsSpherical.exists_cellPotential`: they are differences at the tails.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagSurface

variable {C : PatternedComplex} {G : Type*} [AddCommGroup G]

open scoped Classical in
/-- Values with sum zero round every region are differences along the rims. -/
theorem exists_rimPotential {z : Fin C.size → G}
    (hz : ∀ d, ∑ e with C.SameRegion d e, z e = 0) :
    ∃ h : Fin C.size → G, ∀ d, h (C.next d) = h d + z d := by
  refine ⟨fun d => ∑ j ∈ Finset.range (dartDist (regionKey d) d), z (C.next^[j] (regionKey d)),
    fun d => ?_⟩
  have hk : C.SameRegion (regionKey d) d := (sameRegion_regionKey d).symm
  have hnext : C.SameRegion d (C.next d) := sameRegion_iterate_next 1 d
  have hkey : regionKey (C.next d) = regionKey d := (regionKey_eq_iff.2 hnext).symm
  simp only [hkey]
  obtain ⟨hlt, hd⟩ := dartDist_spec hk
  obtain ⟨hlt', hd'⟩ := dartDist_spec (hk.trans hnext)
  generalize dartDist (regionKey d) (C.next d) = a at hlt' hd'
  generalize dartDist (regionKey d) d = n at hlt hd
  generalize regionKey d = k at *
  have hstep : C.next^[n + 1] k = C.next d := by rw [iterate_succ_apply', hd]
  rcases Nat.lt_or_ge (n + 1) (minimalPeriod C.next k) with hn | hn
  · obtain rfl := iterate_injOn_Iio_minimalPeriod hlt' hn (hd'.trans hstep.symm)
    rw [Finset.sum_range_succ, hd]
  · have hper : minimalPeriod C.next k = n + 1 := by omega
    have ha : a = 0 := iterate_injOn_Iio_minimalPeriod hlt' (minimalPeriod_next_pos k)
      (hd'.trans (hstep.symm.trans (by rw [← hper, iterate_minimalPeriod]; rfl)))
    rw [ha, Finset.range_zero, Finset.sum_empty]
    have hsum : ∑ j ∈ Finset.range (n + 1), z (C.next^[j] k) = 0 := by
      refine (Finset.sum_bij (fun j _ => C.next^[j] k) (fun j _ => ?_) (fun i hi j hj h => ?_)
        (fun e he => ?_) fun j _ => rfl).trans (hz k)
      · simpa using sameRegion_iterate_next j k
      · rw [Finset.mem_range] at hi hj
        exact iterate_injOn_Iio_minimalPeriod (hper ▸ hi : i < minimalPeriod C.next k)
          (hper ▸ hj : j < minimalPeriod C.next k) h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨j, hj, rfl⟩ := exists_iterate_next_eq he
        exact ⟨j, Finset.mem_range.2 (hper ▸ hj), rfl⟩
    rw [Finset.sum_range_succ, hd] at hsum
    exact hsum.symm

open scoped Classical in
/-- **On the sphere of a cell closed values are differences at the tails.** -/
theorem IsSpherical.exists_cellPotential [Finite G] (hC : C.IsSpherical) {z : Fin C.size → G}
    (hflip : ∀ d, z (C.flip d) = -z d) (hz : ∀ d, ∑ e with C.SameRegion d e, z e = 0) :
    ∃ p : Fin C.size → G, (∀ d, p (C.rot d) = p d) ∧ ∀ d, p (C.flip d) = p d + z d := by
  obtain ⟨h, hh⟩ := exists_rimPotential hz
  let c : Fin C.size × Bool → G := fun x => if x.2 then -z x.1 else z x.1
  have hcoch : IsCochain C.cellEnd C.cellMate c := by
    constructor <;> rintro ⟨d, _ | _⟩ <;> simp [c, hflip]
  have hclosed : FlagSurface.IsClosed C.cellEnd C.cellCorner c := by
    refine FlagSurface.isClosed_of_exists
      (P := fun x => if x.2 then h (C.next x.1) else h x.1) ?_ ?_
    · rintro ⟨d, _ | _⟩ <;>
        simp [-next_apply]
    · rintro ⟨d, _ | _⟩ <;> simp [c, hh, -next_apply]
  obtain ⟨P, hP₁, hP₂, hP₀⟩ :=
    hC.cellSurface.exists_potential C.isFlagSurface_cell hcoch hclosed
  have hhead : ∀ d, P (d, true) = P (C.flip d, false) := fun d => by
    have := hP₂ (d, true)
    rwa [cellMate_apply, Bool.not_true, eq_comm] at this
  refine ⟨fun d => P (d, false), fun d => ?_, fun d => ?_⟩ <;> dsimp only
  · have h₁ := hP₁ (C.flip d, true)
    rw [cellCorner_true, next_flip] at h₁
    rw [h₁, hhead, C.flip_flip]
  · have h₀ := hP₀ (d, false)
    simp only [c, Bool.false_eq_true, ↓reduceIte, cellEnd_apply, Bool.not_false] at h₀
    rw [← hhead, h₀]
    abel

end NormalSurfaces.Knottedness.PatternedComplex
