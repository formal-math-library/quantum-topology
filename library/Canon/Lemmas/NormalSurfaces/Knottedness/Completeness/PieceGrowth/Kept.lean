/-
The kept cells from prisms.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CollapsePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.BesidePrisms
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Measure
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismPieces

/-!
# The kept cells from prisms

When the cells over the end lakes are collapsed, each kept cell outside the product part that
comes from a prism is a prism without a new lake as an end, and so is one of a set of cells that
obeys the rules on children.

## Main results

* `Pattern.not_isBesidePrism_of_mem_keptDarts`.
* `Pattern.exists_keptPieces`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset

open scoped Classical

variable {C : PatternedComplex} {P : C.Pattern} (hP : P.IsNormal) (hC : C.IsSpherical)
  {rs : List (C.cut P).CapRecord}
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
include hP hC hrs hend

/-- **A kept cell outside the product part has no new lake as an end.** -/
theorem not_isBesidePrism_of_mem_keptDarts {u : Fin (C.cut P).size}
    (hu : u ∈ (C.cut P).keptDarts rs)
    (hp : u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ¬ P.IsBesidePrism ((cutEquiv P).symm u) := fun h => by
  refine h.notMem_keptDarts hP hC (fun r hr => (hrs.collapsible r hr).closed.1)
    (fun r hr => (hrs.collapsible r hr).closed.2) hend ?_ ?_ <;>
    rwa [Equiv.apply_symm_apply]

/-- **The kept cells from prisms**: prism cells from prisms outside the product part without a new
lake as an end, with every kept such cell among them. -/
theorem exists_keptPieces (hV : C.IsVertexCapped) (hB : C.IsBridgeless) :
    ∃ s : Finset (Fin (C.cut P).size), s ⊆ (C.cut P).pieceCells ∧
      (∀ e ∈ s, ¬ C.IsCore (P.origin ((cutEquiv P).symm e)) ∧
        e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        ¬ P.IsBesidePrism ((cutEquiv P).symm e)) ∧
      ∀ u ∈ (C.cut P).keptDarts rs,
        u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
        ¬ C.IsCore (P.origin ((cutEquiv P).symm u)) → ∃ e ∈ s, (C.cut P).cellSetoid u e := by
  refine ⟨{e ∈ (C.cut P).pieceCells | ¬ C.IsCore (P.origin ((cutEquiv P).symm e)) ∧
      e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      ¬ P.IsBesidePrism ((cutEquiv P).symm e)}, filter_subset _ _,
    fun e he => (mem_filter.1 he).2, fun u hu hp hn => ?_⟩
  have hset := (isBundleClosed_parallelGaps (P := P)).isProductSet
    fun d i j h => eq_of_heq (Sigma.mk.inj (hP.eq_of_sameCurve h rfl)).2
  set R := (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
  have hrot : ∀ x, (C.cut P).rot x ∈ R ↔ x ∈ R := fun x =>
    ⟨fun h => (C.cut P).rot_rot_rot x ▸ rot_mem_productDarts (rot_mem_productDarts h),
      rot_mem_productDarts⟩
  have hcell : ∀ x y, (C.cut P).cellSetoid x y → (x ∈ R ↔ y ∈ R) := fun x y h => by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (hrot x).symm
      · rw [← hrot ((C.cut P).flip x), ← next_apply, hset.next_mem_productDarts_iff]
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective u
  rw [Equiv.symm_apply_apply] at hn
  have hprism : ¬ (C.cut P).IsCore (cutEquiv P u) :=
    not_not.2 (hP.isPrismCell_cut hC (hC.cut P) hV hB (not_not.1 hn))
  obtain ⟨e, he, hue⟩ := exists_mem_cellReps (p := fun d => ¬ (C.cut P).IsCore d)
    (fun a a' haa' ha ha' => ha (ha'.congr (Setoid.symm' _ haa'))) hprism
  obtain ⟨e, rfl⟩ := (cutEquiv P).surjective e
  have hue' : P.SameCutCell u e := hue
  refine ⟨_, mem_filter.2 ⟨he, ?_⟩, hue⟩
  rw [Equiv.symm_apply_apply]
  refine ⟨fun h => hn (h.congr (Setoid.symm' _ hue'.cellSetoid_origin)), fun h => hp ?_,
    fun h => ?_⟩
  · exact ((hcell _ _ hue).2 h)
  · refine not_isBesidePrism_of_mem_keptDarts hP hC hrs hend hu hp ?_
    rw [Equiv.symm_apply_apply]
    exact h.congr hue'.symm

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
