/-
Classes of straight paths in subsets of normed spaces, and their classes at a base point.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Straight paths up to homotopy

A segment inside a set is a path there, and inside a convex part of the set two segments in a row
are homotopic to the third. Joined to a base point, classes of paths become elements of the
fundamental group, and classes in a row become products.

## Main definitions

* `segmentPath`, `segmentClass`: a segment inside a set, and its class.
* `basedLoop`: the class of a path at a base point.
-/

open Set

namespace NormalSurfaces.Knottedness

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x y z : E}

/-- The segment between two points of a set that contains it, as a path there. -/
def segmentPath (h : segment ℝ x y ⊆ S) :
    Path (⟨x, h (left_mem_segment ℝ x y)⟩ : S) ⟨y, h (right_mem_segment ℝ x y)⟩ where
  toFun t := ⟨Path.segment x y t, h (Path.range_segment x y ▸ mem_range_self t)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Path.segment x y).source
  target' := Subtype.ext (Path.segment x y).target

/-- The class of the segment between two points of a set that contains it. -/
def segmentClass (h : segment ℝ x y ⊆ S) :
    Path.Homotopic.Quotient (⟨x, h (left_mem_segment ℝ x y)⟩ : S)
      ⟨y, h (right_mem_segment ℝ x y)⟩ :=
  .mk (segmentPath h)

/-- The class of a segment in a larger set. -/
theorem map_segmentClass {S' : Set E} (h : segment ℝ x y ⊆ S) (hS : S ⊆ S') :
    (segmentClass h).map ⟨inclusion hS, continuous_inclusion hS⟩ = segmentClass (h.trans hS) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- In a convex part of a set segments in a row are homotopic to the segment of their ends. -/
theorem segmentClass_trans {C : Set E} (hC : Convex ℝ C) (hCS : C ⊆ S) (hx : x ∈ C) (hy : y ∈ C)
    (hz : z ∈ C) :
    (segmentClass ((hC.segment_subset hx hy).trans hCS)).trans
        (segmentClass ((hC.segment_subset hy hz).trans hCS)) =
      segmentClass ((hC.segment_subset hx hz).trans hCS) := by
  have := hC.contractibleSpace ⟨x, hx⟩
  rw [← map_segmentClass (hC.segment_subset hx hy) hCS,
    ← map_segmentClass (hC.segment_subset hy hz) hCS,
    ← map_segmentClass (hC.segment_subset hx hz) hCS]
  simp only [segmentClass, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, continuous_inclusion hCS⟩)

end Segment

section Based

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) {x y z : X}

/-- The class of a path carried to a base point along chosen paths. -/
noncomputable def basedLoop (q : Path.Homotopic.Quotient x y) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)).trans
      (q.trans (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm))

/-- Paths in a row give products. -/
theorem basedLoop_trans (q : Path.Homotopic.Quotient x y) (q' : Path.Homotopic.Quotient y z) :
    basedLoop x₀ (q.trans q') = basedLoop x₀ q' * basedLoop x₀ q := by
  rw [FundamentalGroup.mul_def]
  simp only [basedLoop, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The constant path gives the unit. -/
theorem basedLoop_refl : basedLoop x₀ (Path.Homotopic.Quotient.refl x) = 1 := by
  rw [basedLoop, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Only the trivial loop gives the unit. -/
theorem eq_refl_of_basedLoop_eq_one {q : Path.Homotopic.Quotient x x} (h : basedLoop x₀ q = 1) :
    q = .refl x := by
  set g := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x) with hg
  rw [basedLoop, FundamentalGroup.one_def, ← hg] at h
  have h' := congrArg (fun r => g.symm.trans ((FundamentalGroup.toPath r).trans g)) h
  simpa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc q] using h'

end Based

end NormalSurfaces.Knottedness
