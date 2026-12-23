/-
The outer set as the union of the central regions and the fibres.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CellPoints
import Canon.Lemmas.NormalSurfaces.Crushing.OuterSet

/-!
# The outer set in cells

For coordinates with all links the outer set is the union of the central regions and of the
bundle of fibres between parallel discs and along the sides.  The ends of the fibres are the
points of the bundle on the boundary of the outer set.

## Main definitions and results

* `NormalSurfaces.crushFibres`: the fibres for coordinates with links.
* `NormalSurfaces.IsFlatCoordinates.outerSet_eq_union`: the cover.
* `NormalSurfaces.IsFlatCoordinates.endSet_crushFibres`: the ends.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {η ε : ℝ}

/-- With links every corner has a triangle. -/
theorem one_le_triangles_withLinks (t : τ) (a : Fin 4) : 1 ≤ triangles (withLinks x) t a := by
  rw [triangles_withLinks]
  omega

variable (hx : IsFlatCoordinates g x) (hc : IsSquareChoice (withLinks x) q)
  (hm : IsMargin (withLinks x) η ε)

/-- The fibres between parallel discs and along the sides of the central regions, the links
included. -/
def crushFibres : FibreFamily g (ParallelCell (withLinks x) ⊕ RimLabel τ) :=
  flatFibres hx.addLinks hc hm one_le_triangles_withLinks

/-- A point of a fibre cell is outer, and on a slab exactly as an end. -/
theorem IsFlatCoordinates.outer_of_mem_crushFibres {i : ParallelCell (withLinks x) ⊕ RimLabel τ}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ (crushFibres hx hc hm).carrier i) :
    IsOuterPoint x η ((crushFibres hx hc hm).tet i) y ∧
      (y ∈ flatBand (withLinks x) ((crushFibres hx hc hm).tet i) {r | |r| = η} ↔
        y = (crushFibres hx hc hm).bottom i y ∨ y = (crushFibres hx hc hm).top i y) := by
  have hη := hm.eta_pos
  have hη' := hm.eta_lt
  rcases i with P | L
  · have hy' : y ∈ parallelSet η P := hy
    refine ⟨⟨fun a => ?_, hx.addLinks.notMem_flatBand_of_mem_parallelSet hη hη' hy'⟩,
      hx.addLinks.mem_flatBand_abs_iff_of_mem_parallelSet hη hη' hy'⟩
    show 1 - η < cornerLevel (withLinks x) P.1 a y
    linarith [hx.addLinks.le_cornerLevel_of_mem_parallelSet hy' a]
  · have hy' : y ∈ sideRegion (withLinks x) q η ε L := hy
    have hC := hx.addLinks.central_of_mem_sideRegion hc hm hy'
    refine ⟨⟨fun a => ?_, hC.notMem_flatBand⟩,
      hx.addLinks.mem_flatBand_abs_iff_of_mem_sideRegion hc hm one_le_triangles_withLinks hy'⟩
    show 1 - η < cornerLevel (withLinks x) L.1 a y
    have : (1 : ℝ) ≤ triangles (withLinks x) L.1 a :=
      Nat.one_le_cast.2 (one_le_triangles_withLinks _ _)
    linarith [hC.1 a]

/-- The fibres lie in the outer set. -/
theorem IsFlatCoordinates.bundle_crushFibres_subset :
    (crushFibres hx hc hm).bundle ⊆ outerSet g x η := by
  rintro _ ⟨i, y, hy, rfl⟩
  exact (hx.mk_mem_outerSet_iff hm.eta_pos hm.eta_lt).2 (hx.outer_of_mem_crushFibres hc hm hy).1

include hx hc in
/-- The central regions lie in the outer set. -/
theorem IsFlatCoordinates.centralRegion_subset_outerSet (hη : 0 < η) (hη' : η < 1 / 2) :
    centralRegion (withLinks x) η ε g q ⊆ outerSet g x η := by
  simp only [centralRegion, iUnion_subset_iff, image_subset_iff]
  intro t y hy
  have hC := hx.addLinks.isCentralPoint_of_mem_centralCells hc hy
  refine (hx.mk_mem_outerSet_iff hη hη').2 ⟨fun a => ?_, hC.notMem_flatBand⟩
  have : (1 : ℝ) ≤ triangles (withLinks x) t a :=
    Nat.one_le_cast.2 (one_le_triangles_withLinks t a)
  linarith [hC.1 a]

/-- **The outer set is the central regions and the fibres.** -/
theorem IsFlatCoordinates.outerSet_eq_union :
    outerSet g x η = centralRegion (withLinks x) η ε g q ∪ (crushFibres hx hc hm).bundle := by
  refine Subset.antisymm (fun z => Quot.inductionOn z fun p h => ?_)
    (union_subset (hx.centralRegion_subset_outerSet hc hm.eta_pos hm.eta_lt)
      (hx.bundle_crushFibres_subset hc hm))
  obtain ⟨t, y⟩ := p
  obtain ⟨hball, hband⟩ := h t y rfl
  rw [show {r : ℝ | |r| < η} = Ioo (-η) η from Set.ext fun r => by
    rw [mem_ofPred_eq, mem_Ioo, abs_lt]] at hband
  rcases exists_parallelCell hm.eta_lt hball hband with ⟨P, rfl, hP⟩ | hC
  · exact .inr ⟨.inl P, y, hP, rfl⟩
  · rcases hc.mem_centralCells_or_exists_side (ε := ε) hC with h | ⟨L, rfl, hL, -⟩
    · exact .inl (mem_iUnion.2 ⟨t, y, h, rfl⟩)
    · exact .inr ⟨.inr L, y, hL, rfl⟩

/-- **The ends of the fibres are the points of the bundle on the boundary of the outer set.** -/
theorem IsFlatCoordinates.endSet_crushFibres :
    (crushFibres hx hc hm).endSet = (crushFibres hx hc hm).bundle ∩ outerBoundary g x η := by
  set F := crushFibres hx hc hm
  have hη := hm.eta_pos
  have hη' := hm.eta_lt
  have hend : ∀ i, ∀ y ∈ F.carrier i, ∀ s : unitInterval, (s = 0 ∨ s = 1) →
      F.fibre i y s ∈ F.bundle ∩ outerBoundary g x η := by
    intro i y hy s hs
    have hz := F.segPoint_mem i y hy s
    have hB : F.fibre i y s ∈ F.bundle := ⟨i, _, hz, rfl⟩
    refine ⟨hB, hx.bundle_crushFibres_subset hc hm hB, mem_iUnion.2 ⟨F.tet i, _, ?_, rfl⟩⟩
    refine (hx.outer_of_mem_crushFibres hc hm hz).2.2 ?_
    rcases hs with rfl | rfl
    · exact .inl (by rw [F.bottom_segPoint i y hy, segPoint_zero])
    · exact .inr (by rw [F.top_segPoint i y hy, segPoint_one])
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, y, hy, rfl | rfl⟩
    exacts [hend i y hy 0 (.inl rfl), hend i y hy 1 (.inr rfl)]
  · rintro _ ⟨⟨i, y, hy, rfl⟩, -, hb⟩
    have hb' : y ∈ flatBand (withLinks x) (F.tet i) {r | |r| = η} :=
      (hx.addLinks.tetrahedronPart_flatSlab (R := {r | |r| = η})
        (fun r hr => show |-r| = η by rwa [abs_neg])
        (fun r hr => (show |r| = η from hr).trans_lt hη') (F.tet i)).subset hb
    refine ⟨i, y, hy, ?_⟩
    rcases (hx.outer_of_mem_crushFibres hc hm hy).2.1 hb' with e | e
    · left
      show toSpace g _ _ = _
      rw [segPoint_zero, ← e]
    · right
      show toSpace g _ _ = _
      rw [segPoint_one, ← e]

end NormalSurfaces
