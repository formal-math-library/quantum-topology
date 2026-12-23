/-
The cut of a mirror surface and the labels of its regions.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The cut of a mirror surface

A mirror surface in a compact manifold is collared.  Its labels give an equivariant map of the
regions to the vertices, and the regions on the two sides of a wall go to ends of the edge of the
wall.  So when they go to different vertices the map carries edges to edges.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.exists_cut`: the collared surface.
* `LowDimensionalTopology.Chambers.MirrorSurface.regionLabel_side_mem`: the sides of a wall.
* `LowDimensionalTopology.Chambers.MirrorSurface.regionLabel_adj`: edges go to edges.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon (Labelling Piece TwoSidedCut manifoldBoundary)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- A mirror surface in a compact manifold is a collared set. -/
theorem exists_cut [T2Space M] [CompactSpace M] (S : MirrorSurface T B) :
    ∃ C : TwoSidedCut M, C.surface = S.surface ∧
      ∀ (s : C.surface) (t : ℝ),
        C.collar (s, t) ∈ manifoldBoundary 3 M ↔ (s : M) ∈ manifoldBoundary 3 M := by
  obtain ⟨hcl, U, f, hU, hf, hSf, hreg⟩ := S.isSurface
  obtain ⟨-, -, c, -, hc, -, -, -, -, hmid, hcb⟩ :=
    Canon.IsSmoothTwoSidedSurface.exists_productNeighbourhood hcl hU hf hSf hreg
  let e : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have he : e 0 = ⟨0, by simp⟩ := Subtype.ext <| by
    show ((orderIsoIooNegOneOne ℝ) 0 : ℝ) = 0
    simp [orderIsoIooNegOneOne, codRestrict]
  refine ⟨{
    surface := S.surface
    collar := fun z => c (z.1, e z.2)
    isCompact := hcl.isCompact
    isOpenEmbedding := hc.comp ((Homeomorph.refl _).prodCongr e).isOpenEmbedding
    collar_zero := fun s => by simp only; rw [he]; exact hmid s }, rfl, fun s t => ?_⟩
  rw [Canon.manifoldBoundary_eq_boundary]
  exact hcb s (e t)

variable (S : MirrorSurface T B) (C : TwoSidedCut M)

/-- The label of a region. -/
def regionLabel (hC : C.surface = S.surface) : Piece x₀ C.surfaceᶜ → V :=
  Piece.lift (S.label.restrict (compl_subset_compl.2 hC.symm.subset))

/-- The label of the region of a path class. -/
theorem regionLabel_of (hC : C.surface = S.surface) {x : M} (hx : x ∈ C.surfaceᶜ)
    (p : Path.Homotopic.Quotient x₀ x) :
    S.regionLabel C hC (Piece.of hx p) = S.label.toFun x (hC ▸ hx) p :=
  rfl

/-- Loops move the labels of regions. -/
theorem regionLabel_smul (hC : C.surface = S.surface) (g : FundamentalGroup M x₀)
    (P : Piece x₀ C.surfaceᶜ) : S.regionLabel C hC (g • P) = g • S.regionLabel C hC P :=
  Piece.lift_smul _ g P

/-- The regions on the sides of a wall go to ends of its edge. -/
theorem regionLabel_side_mem (hC : C.surface = S.surface) {a : ℝ} (ha : a ≠ 0) {x : M}
    (hx : x ∈ C.surface) (p : Path.Homotopic.Quotient x₀ x) :
    S.regionLabel C hC (C.side ha (Piece.of hx p)) = (S.edge.toFun x (hC ▸ hx) p).1 ∨
      S.regionLabel C hC (C.side ha (Piece.of hx p)) = (S.edge.toFun x (hC ▸ hx) p).2 := by
  obtain ⟨O, hO, hxO, hnear⟩ := S.near x (hC ▸ hx) p
  have hline : Continuous fun t : ℝ => C.collar (⟨x, hx⟩, t) :=
    C.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hline) 0
    (show C.collar (⟨x, hx⟩, 0) ∈ O by rw [C.collar_zero]; exact hxO)
  obtain ⟨t, ht, hat, htr⟩ : ∃ t : ℝ, t ≠ 0 ∧ 0 < a * t ∧ |t| < r := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-(r / 2), by linarith, by nlinarith, by rw [abs_of_neg] <;> linarith⟩
    · exact ⟨r / 2, by linarith, by nlinarith, by rw [abs_of_pos] <;> linarith⟩
  rw [C.side_of_out ha ht hat ⟨x, hx⟩ p, regionLabel_of, C.out_eq]
  refine hnear _ _ _ fun u => hball ?_
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, Path.segment_apply,
    AffineMap.lineMap_apply_ring', sub_zero,
    add_zero, abs_mul, abs_of_nonneg u.2.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) u.2.2) htr

/-- When the two sides of every wall go to different vertices, edges go to edges. -/
theorem regionLabel_adj (hC : C.surface = S.surface) {e : Piece x₀ C.surface}
    (he : S.regionLabel C hC (C.minus e) ≠ S.regionLabel C hC (C.plus e)) :
    T.Adj (S.regionLabel C hC (C.minus e)) (S.regionLabel C hC (C.plus e)) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  have h := S.edge_adj x (hC ▸ hx) p
  rcases S.regionLabel_side_mem C hC (neg_ne_zero.2 one_ne_zero) hx p with h1 | h1 <;>
    rcases S.regionLabel_side_mem C hC one_ne_zero hx p with h2 | h2 <;>
    simp only [TwoSidedCut.minus, TwoSidedCut.plus, h1, h2] at he ⊢
  exacts [absurd rfl he, h, h.symm, absurd rfl he]

end MirrorSurface

end LowDimensionalTopology.Chambers

end
