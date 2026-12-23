/-
The top homology modulo 2 of a closed connected manifold.
-/
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.FundamentalClassClosed

/-!
# The top homology modulo 2 of a closed connected manifold

Over `ℤ/2` every manifold is oriented, so a closed manifold of dimension `n ≥ 1` has a fundamental
class in `H_n(M; ℤ/2)`.  When the manifold is connected a class is determined by its image in the
local homology at one point, so this group has dimension one.

## Main results

* `TopManifold.finrank_singularHomology_top_zmod_two`
-/

open AlgebraicTopology Set Topology

namespace TopManifold

/-- The homology `H_n(M; ℤ/2)` of a closed connected manifold `M` of dimension `n ≥ 1`, orientable
or not, has dimension `1`. -/
theorem finrank_singularHomology_top_zmod_two {M : Type} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [ConnectedSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] :
    Module.finrank (ZMod 2) (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) = 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (n + 1))) M
  have hsub : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  obtain ⟨μ⟩ := ROrientation.nonempty_of_subsingleton_units (R := ZMod 2) (n := n + 1) (M := M)
    fun x => ⟨chartAt (EuclideanSpace ℝ (Fin (n + 1))) x, mem_chart_source _ x⟩
  obtain ⟨z, hz⟩ := exists_homology_fromAbsolute_eq .of_chartedSpace_euclideanSpace μ
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source (ZMod 2)
    (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
  have hspan := (span_singleton_eq_top_iff_bijective_smul h₀ _).1 (μ.toFun x).span_eq_top
  have e : (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (n + 1)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) ≃ₗ[ZMod 2]
      (singularChainComplexB (ZMod 2) (univ : Set M)).homology (n + 1) :=
    (singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of (ZMod 2) (ZMod 2))
      (B := ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv.symm (n + 1) M).trans
        (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
          (n + 1) (Homeomorph.Set.univ M)).symm
  rw [e.finrank_eq]
  refine finrank_eq_one z (fun h => ?_) fun ξ => ?_
  · have h1 := hz x
    rw [h, map_zero] at h1
    exact zero_ne_one (hspan.1 (a₁ := (0 : ZMod 2)) (a₂ := 1) (by simp [← h1]))
  · obtain ⟨r, hr⟩ := hspan.2
      ((relativeHomology.fromAbsolute (ZMod 2) (univ : Set M) {x}ᶜ (subset_univ _) (n + 1)).hom ξ)
    refine ⟨r, sub_eq_zero.1 (eq_zero_of_fromAbsolute_compl_singleton_eq_zero (ZMod 2)
      (Manifold.exists_chart_halfSpace (d := n)) x _ ?_)⟩
    rw [map_sub, map_smul, hz x]
    exact sub_eq_zero.2 hr

end TopManifold
