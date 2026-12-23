import Canon.Lemmas.SingularHomology.DetectionInterior

/-!
# Locally injective restrictions on a manifold with boundary

Let `Y` be a Hausdorff space with charts in the closed half space of `ℝⁿ`: every point has an
open neighbourhood with an open embedding into `EuclideanHalfSpace n`.  With coefficients in any
commutative ring, every point of `Y` has a neighbourhood `A` from which the local groups of the
points of `A` are reached injectively.  This is the local input of the propagation of vanishing
of the local classes of a class of `H_n(Y; R)` along a connected space
(`AlgebraicTopology.forall_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds`).  No
compactness is assumed.

## Main results

* `AlgebraicTopology.exists_mem_nhds_forall_map_eq_zero_imp`: every point of `Y` has a
  neighbourhood `A` with injective restrictions `H_i(Y | A; R) → H_i(Y | y'; R)`, `y' ∈ A`.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y] [T2Space Y] {n : ℕ}
  [NeZero n]

/-- **Locally injective restrictions.**  In a Hausdorff space with charts in the closed half space
of `ℝⁿ`, every point `y` has a neighbourhood `A` such that for every point `y'` of `A` the map
`H_i(Y, Y ∖ A; R) → H_i(Y, Y ∖ y'; R)` is injective: a small closed ball of a chart if the chart
sends `y` off the boundary hyperplane, where the map is an isomorphism, and a small closed half
ball otherwise, where `H_i(Y, Y ∖ A; R) = 0`. -/
theorem exists_mem_nhds_forall_map_eq_zero_imp
    (hY : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ) (y : Y) (i : ℕ) :
    ∃ A ∈ 𝓝 y, ∀ w : relativeHomology R (univ : Set Y) Aᶜ (subset_univ _) i,
      ∀ y' ∈ A, ∀ hm : Set.MapsTo (ContinuousMap.id Y) Aᶜ {y'}ᶜ,
        (relativeHomology.map R (ContinuousMap.id Y) (subset_univ Aᶜ) (subset_univ {y'}ᶜ)
          (mapsTo_univ _ _) hm i).hom w = 0 → w = 0 := by
  obtain ⟨U, φ, hU, hyU, hφ⟩ := hY y
  rcases (φ ⟨y, hyU⟩).2.eq_or_lt with h | h
  · obtain ⟨A, hA, -, hz⟩ := exists_mem_nhds_isZero_compl_of_boundary R hU φ hφ ⟨y, hyU⟩ h.symm
    refine ⟨A, hA, fun w _ _ _ _ => ?_⟩
    have := ModuleCat.isZero_iff_subsingleton.1 (hz i)
    exact Subsingleton.elim _ _
  · obtain ⟨A, hA, -, hiso⟩ := exists_mem_nhds_isIso_restrict_of_interior R hU φ hφ ⟨y, hyU⟩ h
    refine ⟨A, hA, fun w y' hy' hm hw => ?_⟩
    have := hiso y' hy' i
    have hinj : Function.Injective (homologyAlong.restrict R (singleton_subset_iff.2 hy') i).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    exact hinj (hw.trans (map_zero _).symm)

end AlgebraicTopology
