import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Thickened graphs

A thickened graph in a space is read from a height with values in the unit interval: the points
of height less than one are covered by the open stars of the nodes, two stars meet only in the
tube of the edge that joins the two nodes, and in the coordinates of a tube the height is the
radius. Two thickened graphs are dual when their heights add up to one.

## Main definitions

* `Canon.GraphThickening`: thickened graphs;
* `Canon.GraphThickening.IsSubordinate`: every star is small in a smooth manifold;
* `Canon.GraphThickening.map`: their images under homeomorphisms.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A thickened finite simple graph with a height. -/
structure GraphThickening (X : Type*) [TopologicalSpace X] where
  /-- The height: zero on the graph. -/
  height : C(X, ℝ)
  height_mem : ∀ x, height x ∈ Icc (0 : ℝ) 1
  /-- The number of nodes. -/
  nodeCount : ℕ
  /-- The number of edges. -/
  edgeCount : ℕ
  /-- The first end of an edge. -/
  src : Fin edgeCount → Fin nodeCount
  /-- The second end of an edge. -/
  tgt : Fin edgeCount → Fin nodeCount
  src_ne_tgt : ∀ i, src i ≠ tgt i
  ends_injective : ∀ i j, ({src i, tgt i} : Set (Fin nodeCount)) = {src j, tgt j} → i = j
  /-- The open star of a node. -/
  star : Fin nodeCount → Set X
  isOpen_star : ∀ v, IsOpen (star v)
  iUnion_star : ⋃ v, star v = height ⁻¹' Iio 1
  isPathConnected_level : ∀ v, IsPathConnected (star v ∩ height ⁻¹' {1 / 2})
  /-- The tube of an edge, in coordinates of the disc and of the unit interval. -/
  tube : Fin edgeCount → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) X
  source_tube : ∀ i, (tube i).source = ball 0 1 ×ˢ Ioo 0 1
  height_tube : ∀ i, ∀ p ∈ (tube i).source, height (tube i p) = ‖p.1‖
  star_inter : ∀ v w, v ≠ w → ∀ x, x ∈ star v ∩ star w ↔
    ∃ i, ({src i, tgt i} : Set (Fin nodeCount)) = {v, w} ∧ x ∈ (tube i).target
  disjoint_tube : Pairwise fun i j => Disjoint (tube i).target (tube j).target
  /-- The coordinate along an edge, on the stars of its ends. -/
  progress : Fin edgeCount → X → ℝ
  continuousOn_progress : ∀ i, ContinuousOn (progress i) (star (src i) ∪ star (tgt i))
  progress_tube : ∀ i, ∀ p ∈ (tube i).source, progress i (tube i p) = p.2
  progress_src : ∀ i, ∀ x ∈ star (src i) \ (tube i).target, progress i x = 0
  progress_tgt : ∀ i, ∀ x ∈ star (tgt i) \ (tube i).target, progress i x = 1

namespace GraphThickening

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A slice of a tube, halfway along its edge. -/
def midSlice (T : GraphThickening X) (i : Fin T.edgeCount) : Set X :=
  T.tube i '' ball 0 1 ×ˢ {1 / 2}

/-- Every star lies in a smooth chart onto the whole space that misses a point of height one. -/
def IsSubordinate [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (T : GraphThickening X) : Prop :=
  ∀ v, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X,
    φ.target = univ ∧ T.star v ⊆ φ.source ∧ ∃ x ∉ φ.source, T.height x = 1

/-- The image of a thickened graph under a homeomorphism. -/
def map (T : GraphThickening X) (h : X ≃ₜ Y) : GraphThickening Y where
  height := T.height.comp ⟨h.symm, h.symm.continuous⟩
  height_mem y := T.height_mem _
  nodeCount := T.nodeCount
  edgeCount := T.edgeCount
  src := T.src
  tgt := T.tgt
  src_ne_tgt := T.src_ne_tgt
  ends_injective := T.ends_injective
  star v := h '' T.star v
  isOpen_star v := h.isOpenMap _ (T.isOpen_star v)
  iUnion_star := by
    rw [← image_iUnion, T.iUnion_star, h.image_eq_preimage_symm]
    rfl
  isPathConnected_level v := by
    have := (T.isPathConnected_level v).image h.continuous
    rwa [h.image_eq_preimage_symm, preimage_inter, ← h.image_eq_preimage_symm] at this
  tube i := (T.tube i).trans h.toOpenPartialHomeomorph
  source_tube i := by simp [T.source_tube]
  height_tube i p hp := by
    change T.height (h.symm (h (T.tube i p))) = _
    rw [h.symm_apply_apply]
    exact T.height_tube i p (by simpa using hp)
  star_inter v w hvw y := by
    obtain ⟨x, rfl⟩ := h.surjective y
    simpa using T.star_inter v w hvw x
  disjoint_tube i j hij := by
    simpa using (T.disjoint_tube hij).preimage h.symm
  progress i y := T.progress i (h.symm y)
  continuousOn_progress i := by
    refine (T.continuousOn_progress i).comp h.symm.continuous.continuousOn ?_
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> simp [hx]
  progress_tube i p hp := by
    change T.progress i (h.symm (h (T.tube i p))) = _
    rw [h.symm_apply_apply]
    exact T.progress_tube i p (by simpa using hp)
  progress_src i y hy := by
    obtain ⟨⟨x, hx, rfl⟩, hy⟩ := hy
    simpa using T.progress_src i x ⟨hx, by simpa using hy⟩
  progress_tgt i y hy := by
    obtain ⟨⟨x, hx, rfl⟩, hy⟩ := hy
    simpa using T.progress_tgt i x ⟨hx, by simpa using hy⟩

end GraphThickening

end Canon
