/-
The coefficients of a singular chain on the singular simplices.
-/
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Coefficients of singular chains

The singular chains with coefficients in a commutative ring `R` are the finitely supported
`R`-valued functions on the singular simplices
(`AlgebraicTopology.singularChainLinearEquivFinsupp`).  This file reads the chain of one simplex,
the expansion of a chain and of the value of a linear map on it, and the chains of a subset in
these terms.

## Main results

* `AlgebraicTopology.singularChainLinearEquivFinsupp_ofSimplex`: the chain of a singular simplex
  `s` is the function with the single value `1` at `s`.
* `AlgebraicTopology.singularChain_eq_sum_smul_ofSimplex`: a chain is the sum of its coefficients
  times the chains of the simplices.
* `AlgebraicTopology.linearMap_singularChain_eq_sum`: the value of a linear map on a chain.
* `AlgebraicTopology.exists_linearMap_ofSimplex`: a weight on the simplices extends to a linear
  map on chains.
* `AlgebraicTopology.forall_mem_of_mem_support_inclusionChainMap`: the simplices of a chain of a
  subset `B`, seen in a larger subset `A`, lie in `B`.
* `AlgebraicTopology.exists_sub_eq_d_add_inclusionChainMap`: two chains of `A` which are cycles
  modulo `B` with the same class differ by a boundary and a chain of `B`.
-/

open CategoryTheory Opposite Simplicial

universe u v w

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ)

/-- The chain of a singular simplex `s` corresponds to the function with the single value `1`
at `s`. -/
theorem singularChainLinearEquivFinsupp_ofSimplex (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainLinearEquivFinsupp R X n (singularChainComplexB.ofSimplex R n s) =
      Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm s) 1 :=
  singularChainLinearEquivFinsupp_singularSimplexChain R _

/-- A singular chain is the sum, over the singular simplices `σ` of its support, of its
coefficient at `σ` times the chain of `σ`. -/
theorem singularChain_eq_sum_smul_ofSimplex (c : (singularChainComplexB R X).X n) :
    c = (singularChainLinearEquivFinsupp R X n c).sum fun σ r =>
      r • singularChainComplexB.ofSimplex R n (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ) := by
  apply (singularChainLinearEquivFinsupp R X n).injective
  rw [Finsupp.sum, map_sum]
  conv_lhs => rw [← Finsupp.sum_single (singularChainLinearEquivFinsupp R X n c), Finsupp.sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, singularChainLinearEquivFinsupp_ofSimplex, Equiv.symm_apply_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The value of a linear map on a singular chain is the sum, over the singular simplices `σ`
of the chain, of the coefficient at `σ` times the value on the chain of `σ`. -/
theorem linearMap_singularChain_eq_sum {N : Type w} [AddCommGroup N] [Module R N]
    (φ : (singularChainComplexB R X).X n →ₗ[R] N) (c : (singularChainComplexB R X).X n) :
    φ c = (singularChainLinearEquivFinsupp R X n c).sum fun σ r =>
      r • φ (singularChainComplexB.ofSimplex R n
        (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ)) := by
  conv_lhs => rw [singularChain_eq_sum_smul_ofSimplex R n c]
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ => map_smul _ _ _

/-- Every weight on the singular simplices, with values in an `R`-module, extends to a linear
map on the singular chains with coefficients in `R`. -/
theorem exists_linearMap_ofSimplex {N : Type w} [AddCommGroup N] [Module R N]
    (w : C(stdSimplex ℝ (Fin (n + 1)), X) → N) :
    ∃ φ : (singularChainComplexB R X).X n →ₗ[R] N,
      ∀ s, φ (singularChainComplexB.ofSimplex R n s) = w s := by
  refine ⟨(Finsupp.lsum R fun σ => LinearMap.toSpanSingleton R N
      (w (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ))).comp
    (singularChainLinearEquivFinsupp R X n).toLinearMap, fun s => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, singularChainLinearEquivFinsupp_ofSimplex]
  simp

/-- Every singular simplex in the support of the image in `A` of a chain of a subset `B` of `A`
lies in `B`. -/
theorem forall_mem_of_mem_support_inclusionChainMap (A B : Set X) (h : B ⊆ A)
    (b : (singularChainComplexB R B).X n) (σ : (TopCat.toSSet.obj (TopCat.of A)) _⦋n⦌)
    (hσ : σ ∈ (singularChainLinearEquivFinsupp R A n
      (((inclusionChainMap R A B h).f n).hom b)).support)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ((TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌) σ t : A) : X) ∈ B := by
  classical
  rw [singularChain_eq_sum_smul_ofSimplex R n b, Finsupp.sum, map_sum, map_sum] at hσ
  obtain ⟨τ, -, hτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hσ)
  rw [map_smul, map_smul] at hτ
  have hτ' := Finsupp.support_smul hτ
  have e : ((inclusionChainMap R A B h).f n).hom (singularChainComplexB.ofSimplex R n
      (TopCat.toSSetObjEquiv (TopCat.of B) (op ⦋n⦌) τ)) =
      singularChainComplexB.ofSimplex R n
        ((restrictPair (ContinuousMap.id X) (fun _ hx => h hx : Set.MapsTo _ B A)).comp
          (TopCat.toSSetObjEquiv (TopCat.of B) (op ⦋n⦌) τ)) :=
    singularChainComplexB.map_ofSimplex R _ _
  rw [e, singularChainLinearEquivFinsupp_ofSimplex] at hτ'
  have hσ' := Finsupp.support_single_subset hτ'
  rw [Finset.mem_singleton] at hσ'
  rw [hσ', Equiv.apply_symm_apply]
  exact (TopCat.toSSetObjEquiv (TopCat.of B) (op ⦋n⦌) τ t).2

/-- Two chains of `A` that are cycles modulo `B` and have the same class in `H_n(A, B; R)`
differ by the boundary of a chain of `A` plus a chain of `B`. -/
theorem exists_sub_eq_d_add_inclusionChainMap (A B : Set X) (h : B ⊆ A)
    (c c' : (singularChainComplexB R A).X n)
    (hc : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom c))
    (hc' : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom c'))
    (hcc' : cycleClass R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom c) =
      cycleClass R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom c')) :
    ∃ (e : (singularChainComplexB R A).X (n + 1)) (b : (singularChainComplexB R B).X n),
      c - c' = ((singularChainComplexB R A).d (n + 1) n).hom e +
        ((inclusionChainMap R A B h).f n).hom b := by
  have h0 : cycleClass R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom c -
        ((toRelativeChainComplex R A B h).f n).hom c') = 0 := by
    rw [cycleClass_sub R n _ _ hc hc', hcc', sub_self]
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero R n _ (hc.sub R n hc') h0
  obtain ⟨e, rfl⟩ := toRelativeChainComplex_f_surjective A B h (n + 1) R y
  have hcomm : ((toRelativeChainComplex R A B h).f n).hom
      (((singularChainComplexB R A).d (n + 1) n).hom e) =
      ((relativeChainComplex R A B h).d (n + 1) n).hom
        (((toRelativeChainComplex R A B h).f (n + 1)).hom e) :=
    congrArg (fun f => f.hom e) ((toRelativeChainComplex R A B h).comm (n + 1) n).symm
  have hk : c - c' - ((singularChainComplexB R A).d (n + 1) n).hom e ∈
      LinearMap.ker ((toRelativeChainComplex R A B h).f n).hom := by
    rw [LinearMap.mem_ker, map_sub, map_sub, hcomm, hy, sub_self]
  rw [← range_inclusionChainMap_f] at hk
  obtain ⟨b, hb⟩ := hk
  exact ⟨e, b, by rw [hb]; abel⟩

end AlgebraicTopology
