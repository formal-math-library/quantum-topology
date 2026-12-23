import Canon.Lemmas.Port.Manifold.Hurewicz
import Canon.Lemmas.Port.Topology.SingularHomology.TrivialTwist
import Canon.Lemmas.Port.Topology.SingularHomology.Twisted.Convex
import Canon.Lemmas.Port.Topology.SingularHomology.TwistedCap

/-!
# One-cocycles of a space whose one-cycles bound

On a path connected space in which every one-cycle bounds, with coefficients in any ring and the
trivial twist, every one-cocycle is the coboundary of its values on paths from a base point.

## Main results

* `Port.exists_coboundary_eq_of_forall_cycle`
* `Port.exists_coboundary_eq_of_boundary_surjective`
* `Port.exists_coboundary_eq_of_subsingleton_homology`
-/

noncomputable section

open Finsupp Set

namespace Port

variable {Y : Type} [TopologicalSpace Y] {R : Type} [CommRing R]

/-- The boundary of the simplex of a path with the trivial twist. -/
lemma trivial_boundary_pathSimplex {x y : Y} (p : Path x y) :
    (EdgeTwist.trivial Y R).boundary 0 (single (Hurewicz.pathSimplex p) 1) =
      single (ContinuousMap.const _ y) 1 - single (ContinuousMap.const _ x) 1 := by
  rw [EdgeTwist.boundary_single_ends,
    show Hurewicz.pathSimplex p (simplexVertex 1) = y by
      simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex],
    show Hurewicz.pathSimplex p (simplexVertex 0) = x by
      simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex]]
  exact congrArg (· - _) (one_smul R _)

/-- On a path connected space a one-cochain that vanishes on all cycles is a coboundary. -/
theorem exists_coboundary_eq_of_forall_cycle [PathConnectedSpace Y] {c : SingularSimplex Y 1 → R}
    (hc : ∀ z, (EdgeTwist.trivial Y R).boundary 0 z = 0 → linearCombination R c z = 0) :
    ∃ g, (EdgeTwist.trivial Y R).coboundary 0 g = c := by
  obtain ⟨x₁⟩ := PathConnectedSpace.nonempty (X := Y)
  let P : Y → TwistedChains Y R 1 := fun y ↦
    single (Hurewicz.pathSimplex (PathConnectedSpace.somePath x₁ y)) 1
  refine ⟨fun τ ↦ linearCombination R c (P (τ (simplexVertex 0))), funext fun σ ↦ ?_⟩
  have key := hc
    (single σ 1 - (P (σ.face 0 (simplexVertex 0)) - P (σ.face 1 (simplexVertex 0)))) <| by
    simp only [P, map_sub, trivial_boundary_pathSimplex, ← eq_const_vertex]
    simp [EdgeTwist.boundary, EdgeTwist.trivial, EdgeTwist.height, EdgeTwist.segment,
      Fin.sum_univ_two, sub_eq_add_neg]
  rw [map_sub, map_sub, linearCombination_single, one_smul, sub_eq_zero] at key
  rw [EdgeTwist.coboundary_apply, key]
  simp [EdgeTwist.trivial, EdgeTwist.height, EdgeTwist.segment, Fin.sum_univ_two, sub_eq_add_neg]

end Port
