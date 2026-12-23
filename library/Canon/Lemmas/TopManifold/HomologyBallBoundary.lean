/-
A compact manifold with boundary that has the homology of a point has a boundary point.
-/
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.SingularHomology.HomologyOfPoint
import Canon.Lemmas.TopManifold.Basic

/-!
# The boundary of a homology ball is not empty

Let `X` be a compact Hausdorff manifold with boundary of dimension `n ≥ 1` that has the integral
homology of a point.  Then `X` has a boundary point.  Indeed, a compact manifold without boundary
whose first homology vanishes is orientable, and a fundamental chain of the whole manifold is a
cycle of degree `n` that is not a boundary, since it generates the local homology at every point;
so the homology of degree `n` does not vanish.

## Main results

* `TopManifold.boundary_nonempty_of_hasHomologyOfPoint`: the boundary is not empty.
-/

open scoped Manifold
open AlgebraicTopology CategoryTheory

namespace TopManifold

/-- **The boundary of a homology ball is not empty.**  A nonempty compact Hausdorff manifold
with boundary of dimension `n ≥ 1` with the integral homology of a point has a boundary point:
a closed manifold with vanishing first homology is orientable and carries a fundamental cycle,
which is not a boundary. -/
theorem boundary_nonempty_of_hasHomologyOfPoint {n : ℕ} [NeZero n] {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] (h : HasHomologyOfPoint ℤ X) :
    ((𝓡∂ n).boundary X).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← boundary_eq_modelBoundary] at hempty
  -- every point has a chart with values in `ℝⁿ`
  have hM := (IsTopologicalManifold.of_chartedSpace (n := n) (X := X)).boundary_eq_empty_iff.1
    hempty
  have hn : n ≠ 0 := NeZero.ne n
  have hpc : PathConnectedSpace X :=
    pathConnectedSpace_iff_univ.2 h.isAcyclic_univ.1
  -- the first homology vanishes, so there is an orientation
  obtain ⟨O, hO⟩ := exists_isOrientation_of_subsingleton_homology hn hM
    (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    (ModuleCat.subsingleton_of_isZero (h.isZero_singularHomologyFunctor one_ne_zero))
  -- a fundamental chain of the whole manifold is a cycle
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := X))
  have hcyc : singularChainBoundary X n z = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz.1 hz.1
  -- the homology of degree `n` vanishes, so this cycle is a boundary
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hsub : Subsingleton ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homology (m + 1)) :=
    have : Subsingleton (singularHomology ℤ (m + 1) Unit) :=
      subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Nat.succ_ne_zero m) Unit
    ((h (m + 1)).some.toEquiv.subsingleton :)
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology m hsub hcyc
  -- but a fundamental chain is not homologous to zero
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hrel : HomologousRel ({x} : Set X)ᶜ ((1 : ℤ) • z) 0 :=
    ⟨-b, 0, Submodule.zero_mem _, by rw [map_neg, hb]; simp⟩
  exact one_ne_zero (hO.eq_zero_of_homologousRel_zsmul hn (hz.2 x (Set.mem_univ x)) hrel)

end TopManifold
