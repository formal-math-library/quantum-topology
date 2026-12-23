/-
The degree of the zero surgery along the lift detects its first homology up to torsion.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.CommonSurgery
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.CassonGordon.Bordism.CoverValues

/-!
# The degree of the surgery along the lift

The first homology of the zero surgery along the lift is that of the branched cover, which is
finite, plus the multiples of the meridian.  So a degree which is one on the meridian vanishes
only on classes of finite order, and so does the degree read by a cocycle of a filling that
agrees with it on loops.

## Main results

* `FarTopology.CG.exists_zsmul_eq_zero_of_degree_eq_zero`.
* `FarTopology.CG.exists_zsmul_eq_boundary_of_degree_eq_zero`: on cycles, through a filling.
-/

open CategoryTheory AlgebraicTopology SingularSimplex Metric SingularHomology
open Knot.IsZeroSurgeryOfLift Knot.CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
  {d : integralH1 N →+ ℤ}

/-- **Classes of degree zero have finite order.** -/
theorem exists_zsmul_eq_zero_of_degree_eq_zero (hn : IsPrimePow n)
    (hc : Knot.IsSmoothCyclicBranchedCover n K o p) (hN : Knot.IsLiftMeridian K o p oN f μ)
    (hd : d μ = 1) {y : integralH1 N} (hy : d y = 0) : ∃ k : ℤ, k ≠ 0 ∧ k • y = 0 := by
  obtain ⟨Φ, hΦμ, -⟩ := hc.exists_addEquiv_zeroSurgery hN
  obtain ⟨-, -, -, -, -, hfin⟩ := hc.isRationalHomologySphere hn
  have : Finite (integralH1 M) := hfin
  obtain ⟨k, hk, hkx⟩ : ∃ k : ℤ, k ≠ 0 ∧ k • (Φ y).1 = 0 :=
    ⟨addOrderOf (Φ y).1, by exact_mod_cast (addOrderOf_pos (Φ y).1).ne', by
      rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  have hky : k • y = (k * (Φ y).2) • μ := Φ.injective <| by
    rw [map_zsmul, map_zsmul, hΦμ]
    exact Prod.ext (hkx.trans (zsmul_zero _).symm) (by simp [mul_comm])
  have h1 := congrArg d hky
  rw [map_zsmul, map_zsmul, hy, hd, smul_zero, smul_eq_mul, mul_one] at h1
  exact ⟨k, hk, by rw [hky, ← h1, zero_zsmul]⟩

/-- **Cycles on which a filling reads degree zero bound up to a multiple.** -/
theorem exists_zsmul_eq_boundary_of_degree_eq_zero (hn : IsPrimePow n)
    (hc : Knot.IsSmoothCyclicBranchedCover n K o p) (hN : Knot.IsLiftMeridian K o p oN f μ)
    (hd : d μ = 1) [PathConnectedSpace N] {C : Type} [TopologicalSpace C]
    {b : singularCochain C ℤ 1} (hb : b ∈ singularCocyclesB ℤ C ℤ 1) {iC : C(N, C)}
    (hbd : ∀ (x : N) (γ : Path x x),
      d (chainClass (Finsupp.single (ofPath γ) 1)) = b (singularSimplexMap 1 iC (ofPath γ)))
    (c : singularChain N 1) (hcy : singularChainBoundary N 1 c = 0)
    (h0 : Finsupp.linearCombination ℤ b (singularChainPush 1 iC c) = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ w, k • c = singularChainBoundary N 2 w := by
  obtain ⟨β, hβ⟩ := exists_hom_chainClass hb
  have key : ∀ y : integralH1 N, d y = β (integralH1.map iC y) := by
    intro y
    obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ)
      (Classical.arbitrary N) y
    induction q using Additive.rec with | ofMul q =>
    induction q using Quotient.inductionOn with | h γ =>
    refine (congrArg d (chainClass_ofPath γ).symm).trans ((hbd _ γ).trans ?_)
    refine Eq.trans ?_ (congrArg (fun z => β (integralH1.map iC z)) (chainClass_ofPath γ))
    rw [map_chainClass_eq iC (singularChainBoundary_ofPath γ),
      hβ (chainImage iC (Finsupp.single (ofPath γ) 1))
        ((singularChainBoundary_singularChainPush 1 iC _).trans
          (by rw [singularChainBoundary_ofPath γ, map_zero])),
      chainImage, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul]
  have hdc : d (chainClass c) = 0 := by
    rw [key, map_chainClass_eq iC hcy, hβ (chainImage iC c)
      ((singularChainBoundary_singularChainPush 1 iC c).trans (by rw [hcy, map_zero]))]
    exact h0
  obtain ⟨k, hk, hky⟩ := exists_zsmul_eq_zero_of_degree_eq_zero hn hc hN hd hdc
  refine ⟨k, hk, ?_⟩
  obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff (k • c) (0 : singularChain N 1)
    (by rw [map_zsmul, hcy, smul_zero]) (map_zero _)).1 (by
      rw [map_zsmul, map_zero, cycleClass_zero ℤ (K := singularChainComplexB ℤ N) 1]
      exact (cycleClass_zsmul (singularChainComplexB ℤ N) 1 k _
        (isCycle_singularChainLinearEquivFinsupp_symm c hcy)).2.trans hky)
  exact ⟨w, by rw [hw, sub_zero]⟩

end FarTopology.CG

end
