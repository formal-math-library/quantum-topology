import Canon.Lemmas.SimplyConnectedFour.Proofs.Forms.Surjective
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Manifold.OrientedBoundary

/-!
# The form of a four-manifold bounded by a homology sphere is unimodular

For a compact oriented four-manifold without first homology whose boundary has no homology in
degrees one and two, the intersection form is symmetric and its map to the dual group is
bijective.  An integral homology sphere is such a boundary.

## Main results

* `SimplyConnectedFour.Forms.form_bijective`, `SimplyConnectedFour.Forms.form_symm`.
* `SimplyConnectedFour.Forms.exists_unimodular_form_of_homologySphere`.
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour.Forms

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X}
  {M : Type} [TopologicalSpace M] [PathConnectedSpace M] {i : C(M, X)}
  {Q : LinearMap.BilinForm ℤ (H₂ X)}

/-- The value of the form is that of a cocycle dual to the first class on the second. -/
theorem form_apply (hQ : Manifold.IsHomologyIntersectionForm o Q) {μ : singularChain X (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle o μ)
    {α : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2} {x : H₂ X}
    (hα : Manifold.IsHomologyIntersectionForm.IsCapClass μ α.1 x) (y : H₂ X) :
    Q x y = singularCocycleEval ℤ 2 ⟨α.1, α.2.2⟩ y :=
  hQ.apply_eq_singularCocycleEval
    (fun _ _ h h' => Manifold.IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace h h') hμ hα y

/-- The form is symmetric. -/
theorem form_symm (hi : Topology.IsEmbedding i) (hr : Set.range i = (𝓡∂ 4).boundary X)
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    (hQ : Manifold.IsHomologyIntersectionForm o Q) (x y : H₂ X) : Q x y = Q y x := by
  obtain ⟨μ, hμ, hsurj⟩ := hQ.1
  obtain ⟨α, hα⟩ := exists_isCapClass hi hr h1 h2 hμ x
  obtain ⟨β, hβ⟩ := exists_isCapClass hi hr h1 h2 hμ y
  rw [hQ.2 μ α β x y hμ hα hβ, hQ.2 μ β α y x hμ hβ hα,
    Manifold.linearCombination_cochainCup_comm_of_mem_relativeCocycles hμ.2.1 α.2 β.2]
  norm_num

/-- **Unimodularity**: without first homology the form identifies second homology with its
dual. -/
theorem form_bijective [PathConnectedSpace X] (hi : Topology.IsEmbedding i)
    (hr : Set.range i = (𝓡∂ 4).boundary X)
    (h1 : Subsingleton ((singularChainsOver ℤ M).homology 1)) (h2 : Subsingleton (H₂ M))
    (hH : Subsingleton ((singularChainsOver ℤ X).homology 1))
    (hQ : Manifold.IsHomologyIntersectionForm o Q) : Function.Bijective Q := by
  obtain ⟨μ, hμ, -⟩ := hQ.1
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨α, hα⟩ := exists_isCapClass hi hr h1 h2 hμ x
    have h0 : singularCohomologyB.kronecker ℤ X ℤ 2
        (Submodule.Quotient.mk ⟨α.1, α.2.2⟩) = 0 := LinearMap.ext fun y => by
      refine (form_apply hQ hμ hα y).symm.trans ?_
      rw [hx]
    rw [← map_zero (singularCohomologyB.kronecker ℤ X ℤ 2)] at h0
    obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      ((singularCohomologyB.kronecker_two_bijective ℤ X ℤ hH).1 h0))
    have hα0 : singularChainBoundary X 2 (capChain 2 2 (2 + 2) α.1 μ) = 0 :=
      singularChainBoundary_capChain_of_mem_relativeCocycles 2 2 (2 + 2) rfl α.2 hμ.2.1
    -- the cap class is carried by the boundary, where it bounds
    have hd : singularChainBoundary X 3 (capChain 3 1 (2 + 2) ψ μ) =
        capChain 2 1 3 ψ (singularChainBoundary X (2 + 2) μ) - capChain 2 2 (2 + 2) α.1 μ := by
      rw [show singularChainBoundary X 3 (capChain 3 1 (2 + 2) ψ μ) = _ from
        singularChainBoundary_capChain 2 1 (2 + 2) rfl ψ μ, hψ]
      simp [sub_eq_add_neg]
    obtain ⟨z, hz⟩ := exists_singularChainPush_eq_of_isEmbedding hi (hr.symm ▸ hμ.2.1)
    have hb : singularChainPush 2 i (capChain 2 1 3 (singularCochainMap ℤ ℤ 1 i ψ) z) =
        capChain 2 1 3 ψ (singularChainBoundary X (2 + 2) μ) := by
      rw [← capChain_singularChainPush, hz]
    have hbc : singularChainBoundary M 2 (capChain 2 1 3 (singularCochainMap ℤ ℤ 1 i ψ) z) = 0 :=
      singularChainPush_injective 1 hi.injective (by
        refine (singularChainBoundary_singularChainPush 2 i _).symm.trans ?_
        rw [hb, ← sub_eq_zero.1 (show capChain 2 1 3 ψ (singularChainBoundary X (2 + 2) μ) -
          (singularChainBoundary X 3 (capChain 3 1 (2 + 2) ψ μ) +
            capChain 2 2 (2 + 2) α.1 μ) = 0 by rw [hd]; abel) |>.symm, map_zero, map_add,
          singularChainBoundary_singularChainBoundary, hα0, add_zero])
    obtain ⟨a, ha⟩ := exists_boundary_eq_of_subsingleton h2 hbc
    have hzero : ∃ w, singularChainBoundary X 3 w = capChain 2 2 (2 + 2) α.1 μ - 0 := by
      refine ⟨singularChainPush 3 i a - capChain 3 1 (2 + 2) ψ μ, ?_⟩
      rw [map_sub, singularChainBoundary_singularChainPush 3 i a, ha, hb, hd]
      abel
    rw [hα.eq_cycleClass, (cycleClass_symm_eq_iff _ 0 hα0 (map_zero _)).2 hzero,
      map_zero (singularChainLinearEquivFinsupp ℤ X 2).symm]
    exact cycleClass_zero ℤ 2
  · intro f
    obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq f
    obtain ⟨g, hg⟩ := exists_relativeCocycle_sub_eq_coboundary hi hr h1 h2
      (mem_singularCocycles.1 φ.2)
    obtain ⟨x, hx⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass (p := 2) hg hμ.2.1
    refine ⟨x, LinearMap.ext fun y => (form_apply hQ hμ (α := ⟨_, hg⟩) hx y).trans ?_⟩
    have he : (Submodule.Quotient.mk ⟨_, hg.2⟩ : singularCohomologyB ℤ X ℤ 2) =
        Submodule.Quotient.mk φ := by
      refine (Submodule.Quotient.eq _).2 (mem_singularCoboundaries_succ_iff.2 ⟨-g, ?_⟩)
      simp
    exact (LinearMap.congr_fun (congrArg (singularCohomologyB.kronecker ℤ X ℤ 2) he) y).trans
      (LinearMap.congr_fun hφ y)

/-- An integral homology three-sphere has no second homology. -/
theorem subsingleton_H₂_of_homologySphere {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N) (oN : Manifold.Orientation (𝓡 3) N) :
    Subsingleton (H₂ N) := by
  obtain ⟨e⟩ := hN.hasHomologyOfSphere oN 2
  have : Subsingleton (singularHomology ℤ 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    subsingleton_singularHomology_sphere two_ne_zero (by norm_num)
  exact e.toEquiv.subsingleton

/-- **The form of a simply connected four-manifold bounded by an integral homology sphere**:
it exists, is unique, symmetric and unimodular. -/
theorem exists_unimodular_form_of_homologySphere [SimplyConnectedSpace X] {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {oN : Manifold.Orientation (𝓡 3) N} {j : N → X} (hj : oN.IsBoundary j o)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N) :
    ∃ P : LinearMap.BilinForm ℤ (H₂ X), Manifold.IsHomologyIntersectionForm o P ∧
      (∀ P', Manifold.IsHomologyIntersectionForm o P' → P' = P) ∧
      (∀ x y, P x y = P y x) ∧ Function.Bijective P := by
  obtain ⟨hsm, hemb, hr, -⟩ := hj
  have := hN.2.1
  have := hN.2.2.1
  have := hN.2.2.2.2.1
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  have h1 : Subsingleton ((singularChainsOver ℤ N).homology 1) := hN.2.2.2.2.2
  have h2 := subsingleton_H₂_of_homologySphere hN oN
  have hH : Subsingleton ((singularChainsOver ℤ X).homology 1) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  let i : C(N, X) := ⟨j, hsm.continuous⟩
  obtain ⟨P, hP, huniq⟩ := existsUnique_form (i := i) hemb hr h1 h2 o
  exact ⟨P, hP, huniq, form_symm (i := i) hemb hr h1 h2 hP,
    form_bijective (i := i) hemb hr h1 h2 hH hP⟩

end SimplyConnectedFour.Forms
