/-
Components of polyhedra of space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Mathlib.Analysis.Convex.PathConnected

/-!
# Components of polyhedra

A component of a union of finitely many simplices is the union of those in it, so it is a
polyhedron, its complement in the polyhedron is closed, and its frontier is the part of the
frontier of the polyhedron in it.  Maps chosen component by component make one map.

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.connectedComponentIn`
* `LowDimensionalTopology.Tower.IsPolyhedronWith.frontier_connectedComponentIn`
* `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_componentwise`
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

namespace IsPolyhedronWith

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}

/-- A component is a polyhedron with no more simplices. -/
theorem connectedComponentIn (hX : IsPolyhedronWith t X) (hx : x ∈ X) :
    IsPolyhedronWith t (connectedComponentIn X x) := by
  classical
  obtain ⟨s, hs, T, rfl⟩ := hX
  set C := _root_.connectedComponentIn (⋃ i, convexHull ℝ (range (T i))) x
  refine ⟨s, hs, fun i => if convexHull ℝ (range (T i)) ⊆ C then T i else fun _ => x,
    subset_antisymm (fun y hy => ?_) (iUnion_subset fun i => ?_)⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    have hsub : convexHull ℝ (range (T i)) ⊆ C := by
      show _ ⊆ _root_.connectedComponentIn _ x
      rw [connectedComponentIn_eq hy]
      exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hi
        (subset_iUnion (fun j => convexHull ℝ (range (T j))) i)
    exact mem_iUnion.2 ⟨i, by simp [hsub, hi]⟩
  · by_cases h : convexHull ℝ (range (T i)) ⊆ C
    · simp [h]
    · simp [h, C, mem_connectedComponentIn hx]

/-- The rest of the polyhedron is closed. -/
theorem isClosed_diff_connectedComponentIn (hX : IsPolyhedronWith t X)
    (x : EuclideanSpace ℝ (Fin 3)) :
    IsClosed (X \ _root_.connectedComponentIn X x) := by
  classical
  obtain ⟨s, -, T, rfl⟩ := hX
  set C := _root_.connectedComponentIn (⋃ i, convexHull ℝ (range (T i))) x
  suffices (⋃ i, convexHull ℝ (range (T i))) \ C =
      ⋃ i : {i // Disjoint (convexHull ℝ (range (T i))) C}, convexHull ℝ (range (T i.1)) by
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      ((finite_range _).isCompact_convexHull ℝ).isClosed
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy.1
    refine mem_iUnion.2 ⟨⟨i, disjoint_left.2 fun z hz hzC => hy.2 ?_⟩, hi⟩
    show y ∈ _root_.connectedComponentIn _ x
    rw [connectedComponentIn_eq hzC]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hz
      (subset_iUnion (fun j => convexHull ℝ (range (T j))) i) hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨mem_iUnion.2 ⟨i.1, hi⟩, fun h => disjoint_left.1 i.2 hi h⟩

/-- The frontier of a component is the frontier of the polyhedron in it. -/
theorem frontier_connectedComponentIn (hX : IsPolyhedronWith t X) (hx : x ∈ X) :
    frontier (_root_.connectedComponentIn X x) =
      frontier X ∩ _root_.connectedComponentIn X x := by
  have hC := (hX.connectedComponentIn hx).isClosed
  rw [hC.frontier_eq, hX.isClosed.frontier_eq]
  ext y
  refine ⟨fun hy => ⟨⟨connectedComponentIn_subset _ _ hy.1, fun hi => hy.2 ?_⟩, hy.1⟩,
    fun hy => ⟨hy.2, fun hi => hy.1.2 (interior_mono (connectedComponentIn_subset _ _) hi)⟩⟩
  refine mem_interior.2 ⟨interior X ∩ (X \ _root_.connectedComponentIn X x)ᶜ, fun z hz => ?_,
    isOpen_interior.inter (hX.isClosed_diff_connectedComponentIn x).isOpen_compl,
    hi, fun h => h.2 hy.1⟩
  exact by_contra fun h => hz.2 ⟨interior_subset hz.1, h⟩

/-- **Maps of the components make one map.**  The pieces add over at most `t` components. -/
theorem exists_componentwise {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℕ}
    (hX : IsPolyhedronWith t X)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W)
    (hf : ∀ x ∈ X, ∀ y ∈ X, _root_.connectedComponentIn X x = _root_.connectedComponentIn X y →
      f x = f y)
    (hK : ∀ x ∈ X, HasPiecesOn K (f x) (_root_.connectedComponentIn X x))
    (hc : ∀ x ∈ X, ContinuousOn (f x) (_root_.connectedComponentIn X x)) :
    ∃ F, HasPiecesOn (t * K) F X ∧ ContinuousOn F X ∧
      ∀ x ∈ X, EqOn F (f x) (_root_.connectedComponentIn X x) := by
  classical
  obtain ⟨s, hs, T, hT⟩ := id hX
  have hmem : ∀ i, T i 0 ∈ X := fun i =>
    hT ▸ mem_iUnion.2 ⟨i, subset_convexHull ℝ _ (mem_range_self 0)⟩
  have heq : ∀ x ∈ X, EqOn (fun y => f y y) (f x) (_root_.connectedComponentIn X x) :=
    fun x hx y hy =>
      congrFun (hf y (connectedComponentIn_subset _ _ hy) x hx (connectedComponentIn_eq hy).symm) y
  have hcov : X = ⋃ i, _root_.connectedComponentIn X (T i 0) := by
    refine subset_antisymm (fun y hy => ?_) (iUnion_subset fun i => connectedComponentIn_subset _ _)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hT.subset hy)
    exact mem_iUnion.2 ⟨i, (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
      (subset_convexHull ℝ _ (mem_range_self 0))
      ((subset_iUnion (fun j => convexHull ℝ (range (T j))) i).trans hT.symm.subset) hi⟩
  refine ⟨fun y => f y y, ?_, ?_, heq⟩
  · choose A hA using fun i => (hK _ (hmem i)).congr (heq _ (hmem i)).symm
    refine ⟨fun j => if h : (finProdFinEquiv.symm j).1.1 < s then
      A ⟨_, h⟩ (finProdFinEquiv.symm j).2 else AffineMap.const ℝ _ 0, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.subset hy)
    obtain ⟨j, hj⟩ := hA i y hi
    exact ⟨finProdFinEquiv (⟨i, i.isLt.trans_le hs⟩, j), by simpa [i.isLt] using hj⟩
  · rw [hcov]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => (hX.connectedComponentIn (hmem i)).isClosed)
      fun i => (hc _ (hmem i)).congr (heq _ (hmem i))

end IsPolyhedronWith

end LowDimensionalTopology.Tower
