import Canon.Lemmas.SingularHomology.DetectionChart
import Canon.Lemmas.SingularHomology.DetectionPropagation

/-!
# Detection of top-dimensional homology classes of compact manifolds with boundary

Let `Y` be a compact connected Hausdorff space in which every point has an open neighbourhood
with an open embedding into the closed half space of `ℝⁿ` (a compact connected topological
`n`-manifold with boundary), and let `R` be a commutative ring.  A class of `H_n(Y; R)` whose
image in the local homology `H_n(Y, Y ∖ x; R)` at one point `x` vanishes is zero; and if some
chart sends some point to the boundary hyperplane, then `H_n(Y; R) = 0`.

The propagation of vanishing from one point to all points, which needs no compactness, is in
`Canon.Lemmas.SingularHomology.DetectionPropagation`; this file adds the detection of a class by
all its local images, which holds for the compact subsets of any manifold with boundary.

## Main results

* `AlgebraicTopology.vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts`: for every
  compact subset `A` of a Hausdorff space with such charts, `H_i(Y | A; R) = 0` for `i > n` and
  the classes of `H_n(Y | A; R)` are detected by the points of `A`.
* `AlgebraicTopology.eq_zero_of_forall_fromAbsolute_compl_singleton_eq_zero`: a class of
  `H_n(Y; R)`, `Y` compact, whose images in all local homology groups vanish is zero.
* `AlgebraicTopology.eq_zero_of_fromAbsolute_compl_singleton_eq_zero`: injectivity of
  `H_n(Y; R) → H_n(Y, Y ∖ x; R)` for compact connected `Y`.
* `AlgebraicTopology.subsingleton_homology_univ_of_boundary_point`: `H_n(Y; R) = 0` for a
  compact connected manifold with non-empty boundary.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y] [T2Space Y] {n : ℕ}
  [NeZero n]

/-- **Compact subsets of a manifold with boundary.**  Let `Y` be a Hausdorff space in which every
point has an open neighbourhood with an open embedding into the closed half space of `ℝⁿ`.  For
every compact subset `A` of `Y` the homology `H_i(Y | A; R)` vanishes for `i > n`, and a class of
`H_n(Y | A; R)` whose restrictions to all points of `A` vanish is zero. -/
theorem vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ)
    {A : Set Y} (hA : IsCompact A) : VanishesAlongAbove R n A ∧ IsDetectedAlong R n A := by
  refine vanishesAlongAbove_and_isDetectedAlong_of_isCompact R (fun y => ?_) hA
  obtain ⟨U, φ, hU, hyU, hφ⟩ := hY y
  obtain ⟨N, hN, hNy, -⟩ := exists_mem_chartConvexPieces_mem_nhds hU hφ ⟨y, hyU⟩ isOpen_univ
    (mem_univ _)
  exact ⟨N, hNy, (isCompact_of_mem_chartConvexPieces hφ hN).isClosed, fun A hAN hAc =>
    vanishesAlongAbove_and_isDetectedAlong_of_subset_chart R hU hφ hAc
      (hAN.trans (subset_of_mem_chartConvexPieces hN))⟩

/-- A class of `H_n(Y; R)` of a compact manifold with boundary `Y` whose images in all the local
homology groups `H_n(Y, Y ∖ y; R)` vanish is zero. -/
theorem eq_zero_of_forall_fromAbsolute_compl_singleton_eq_zero [CompactSpace Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ)
    (z : (singularChainComplexB R (univ : Set Y)).homology n)
    (hz : ∀ y : Y,
      (relativeHomology.fromAbsolute R (univ : Set Y) {y}ᶜ (subset_univ _) n).hom z = 0) :
    z = 0 := by
  have hD := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hY
    (isCompact_univ (X := Y))).2
  have hempty : IsEmpty ↥((univ : Set Y)ᶜ) := by
    rw [compl_univ]
    infer_instance
  have hbij := relativeHomology.bijective_fromAbsolute_of_isEmpty R
    (subset_univ ((univ : Set Y)ᶜ)) n
  refine hbij.1 (Eq.trans (hD _ fun y hy => ?_) (map_zero _).symm)
  have h := congrArg (fun f => f.hom z) (relativeHomology.fromAbsolute_comp_map_id R
    (subset_univ ((univ : Set Y)ᶜ)) (subset_univ ({y}ᶜ : Set Y)) (mapsTo_id _)
    (fun _ hx => compl_subset_compl.2 (singleton_subset_iff.2 hy) hx) n)
  exact h.trans (hz y)

/-- **Detection of the top homology of a compact connected manifold with boundary.**  Let `Y` be
a compact connected Hausdorff space in which every point has an open neighbourhood with an open
embedding into the closed half space of `ℝⁿ`, `n ≥ 1`.  A class of `H_n(Y; R)` whose image in
the local homology `H_n(Y, Y ∖ x; R)` at one point `x` vanishes is zero. -/
theorem eq_zero_of_fromAbsolute_compl_singleton_eq_zero [CompactSpace Y] [ConnectedSpace Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ)
    (x : Y) (z : (singularChainComplexB R (univ : Set Y)).homology n)
    (hz : (relativeHomology.fromAbsolute R (univ : Set Y) {x}ᶜ (subset_univ _) n).hom z = 0) :
    z = 0 :=
  eq_zero_of_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds R
    (fun y => exists_mem_nhds_forall_map_eq_zero_imp R hY y n)
    (eq_zero_of_forall_fromAbsolute_compl_singleton_eq_zero R hY) x z hz

/-- **The top homology of a compact connected manifold with non-empty boundary vanishes.**  Let
`Y` be a compact connected Hausdorff space in which every point has an open neighbourhood with an
open embedding into the closed half space of `ℝⁿ`, `n ≥ 1`.  If some such chart sends some point
to the boundary hyperplane, then `H_n(Y; R) = 0`. -/
theorem subsingleton_homology_univ_of_boundary_point [CompactSpace Y] [ConnectedSpace Y]
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ)
    (hb : ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n) (y : U),
      IsOpen U ∧ Topology.IsOpenEmbedding φ ∧ (φ y).1 0 = 0) :
    Subsingleton ((singularChainComplexB R (univ : Set Y)).homology n) := by
  obtain ⟨U, φ, y, hU, hφ, hy⟩ := hb
  exact subsingleton_homology_univ_of_isZero_compl_singleton R
    (fun y => exists_mem_nhds_forall_map_eq_zero_imp R hY y n)
    (eq_zero_of_forall_fromAbsolute_compl_singleton_eq_zero R hY)
    (relativeHomology.isZero_compl_singleton_of_boundary R hU φ hφ y hy n)

end AlgebraicTopology
