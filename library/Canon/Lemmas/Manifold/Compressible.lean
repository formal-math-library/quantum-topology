/-
Manifolds that can be moved into a compact part.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Compressible manifolds

A manifold is compressible if a smooth map homotopic to the identity moves it into a compact part.
Compact manifolds are compressible, and so is the complement of a point in a compact manifold.

## Main definition

* `Manifold.IsCompressible`
-/

open Set
open scoped Manifold ContDiff

/-- The manifold can be moved into a compact part by a smooth map homotopic to the identity. -/
class Manifold.IsCompressible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Prop where
  /-- The map and the compact part. -/
  exists_map : ∃ (r : C(M, M)) (K : Set M), ContMDiff I I ∞ r ∧ (ContinuousMap.id M).Homotopic r ∧
    IsCompact K ∧ ∀ x, r x ∈ K

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] : Manifold.IsCompressible I M :=
  ⟨.id M, univ, contMDiff_id, .refl _, isCompact_univ, mem_univ⟩
