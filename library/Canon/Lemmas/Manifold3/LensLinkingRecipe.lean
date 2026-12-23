/-
A chain of the lens space L(4, 1) bounding a multiple of the generating cycle.
-/
import Canon.Lemmas.Manifold3.LensLinking
import Canon.Lemmas.AlgebraicTopology.LinkingRecipe

/-!
# A bounding chain in the lens space `L(4, 1)`

The cap product of the carry cocycle with the fundamental cycle of the lens space `L(4, 1)` is a
`1`-cycle `c` whose class has order four.  A non-zero multiple `n · c` bounds a `2`-chain `F`,
and the carry takes on `F` the value `n/4` modulo `n`: the rational number `carry(F) / n` is
`1/4` modulo `ℤ`.

## Main result

* `Manifold3.exists_chain_quarterCarry`: the cycle `c`, the integer `n`, the chain `F` and the
  value `1/4`.
-/

open CategoryTheory AlgebraicTopology

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- In the lens space `L(4, 1)` there are a `1`-cycle `c`, the cap product of the carry with the
fundamental cycle, whose class has order four, a non-zero integer `n` and a `2`-chain `F` with
boundary `n · c`, such that the value of the carry on `F`, divided by `n`, is `1/4` modulo
`ℤ`. -/
theorem exists_chain_quarterCarry :
    ∃ (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).cycles 1) (n : ℤ)
      (F : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).X 2),
      (∀ φ : singularCochain (SphereQuotient Quaternion.quarterSubgroup) ℤ 1,
        singularChainEval ℤ 1 φ
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
                (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).iCycles 1).hom c) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℤ ℤ) 1 2 φ quarterCarry) (lensChain stdVec)) ∧
      (∀ k : ℕ, 0 < k → k < 4 →
        k • (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).homologyπ 1).hom c) ≠
          0) ∧
      n ≠ 0 ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).d 2 1).hom F =
        n • ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).iCycles 1).hom c ∧
      (((singularChainEval ℤ 2 quarterCarry F : ℤ) / n : ℚ) : AddCircle (1 : ℚ)) =
        ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨c, hc, hord⟩ := exists_cycles_capChain_quarterCarry
  have hfin := SphereQuotient.finite_homology_one Quaternion.quarterSubgroup
  have hfo : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)), IsOfFinAddOrder x :=
    fun x => isOfFinAddOrder_of_finite x
  obtain ⟨n, hn0, hn⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1
    (hfo (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).homologyπ 1).hom c))
  obtain ⟨F, hF⟩ := exists_d_eq_zsmul_iCycles c n hn
  refine ⟨c, n, F, hc, hord, hn0, hF, ?_⟩
  have h1 := intCast_singularChainEval_eq_mul quarterCarry quarterCochain
    singularCoboundary_quarterCochain F _ n hF
  have h2 := singularChainEval_comp_addMonoidHom
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) quarterCochain
    (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))).iCycles 1).hom c)
  have h3 := singularChainEval_eq_linearCombination_cochainCup quarterCarry (lensChain stdVec) _
    hc (fun σ => ((quarterCochain σ : ℚ) : AddCircle (1 : ℚ)))
  rw [linearCombination_cochainCup_quarterCochain_quarterCarry] at h3
  rw [h1, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn0)]
  exact h2.symm.trans h3

end Manifold3
