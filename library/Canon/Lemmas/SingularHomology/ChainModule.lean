/-
The module of singular chains with coefficients in a ring is free on the singular simplices.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.SimplexChain
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Singular chains with coefficients in a ring as a free module

Mathlib's singular chain complex of a space `X` with coefficients in a commutative ring `R`
has as chains in degree `n` a coproduct of copies of `R` indexed by the singular `n`-simplices.
This file identifies it with the free `R`-module on the singular `n`-simplices and gives the
elementwise tools needed to compute with chains and homology classes.

## Main definitions

* `AlgebraicTopology.singularChainLinearEquivFinsupp R X n`: the singular `n`-chains are the
  finitely supported `R`-valued functions on the singular `n`-simplices.
* `AlgebraicTopology.singularSimplexChain R σ`: the chain `1 · σ` of a singular simplex.

## Main results

* `AlgebraicTopology.singularChain_linearMap_ext`: a linear map on chains is determined by its
  values on the chains of simplices.
* `AlgebraicTopology.d_singularSimplexChain`: the boundary of the chain of a simplex.
* `AlgebraicTopology.llift_singularChainLinearEquivFinsupp_d`: linear extensions of functions on
  simplices turn the boundary of chains into the alternating sum over faces.
* `HomologicalComplex.homologyπ_surjective_of_moduleCat`,
  `HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero`: in a complex of modules every
  homology class is the class of a cycle, and a cycle with zero class is a boundary.
-/

universe t u v w

open CategoryTheory Limits Simplicial Opposite

/-- A linear map `g` which vanishes on the kernel of a surjective linear map `π` factors through
`π`; the factorisation, built from the quotient by the kernel of `π`, sends `π z` to `g z`. -/
theorem LinearMap.liftQ_comp_quotKerEquivOfSurjective_symm_apply {R M N P : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (π : M →ₗ[R] N) (hπ : Function.Surjective π) (g : M →ₗ[R] P)
    (h : LinearMap.ker π ≤ LinearMap.ker g) (z : M) :
    (((LinearMap.ker π).liftQ g h).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap) (π z) =
      g z := by
  have hz : (π.quotKerEquivOfSurjective hπ).symm (π z) = Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hz, Submodule.liftQ_apply]

namespace HomologicalComplex

variable {R : Type v} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{w} R) c)

/-- In a complex of modules, every homology class is the class of a cycle. -/
theorem homologyπ_surjective_of_moduleCat (j : ι) :
    Function.Surjective (K.homologyπ j).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- In a complex of modules, a cycle whose homology class vanishes is the boundary of a chain of
the preceding index. -/
theorem exists_toCycles_eq_of_homologyπ_eq_zero (i j : ι) (hi : c.prev j = i)
    (z : K.cycles j) (hz : (K.homologyπ j).hom z = 0) :
    ∃ b : K.X i, (K.toCycles i j).hom b = z := by
  have hS : (ShortComplex.mk (K.toCycles i j) (K.homologyπ j)
      (K.toCycles_comp_homologyπ i j)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j hi)
  exact (ShortComplex.moduleCat_exact_iff _).mp hS z hz

end HomologicalComplex

namespace AlgebraicTopology

/-- Under the identification of a coproduct of copies of a module `M` with the finitely
supported `M`-valued functions, the summand of the index `i` corresponds to the functions
supported at `i`. -/
theorem sigmaConstLinearEquivFinsupp_ι {R : Type v} [Ring R] (ι : Type w)
    (M : ModuleCat.{max w t} R) (i : ι) (m : M) :
    sigmaConstLinearEquivFinsupp ι M ((Sigma.ι (fun _ : ι => M) i).hom m) =
      Finsupp.single i m := by
  classical
  have h := congrArg (fun f => f.hom m) (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : ι => M) i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  unfold sigmaConstLinearEquivFinsupp
  simp only [LinearEquiv.trans_apply]
  erw [h]
  simp

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)

/-- The singular `n`-chains of `X` with coefficients in a commutative ring `R`, in Mathlib's
singular chain complex, form the free `R`-module on the singular `n`-simplices of `X`: they
are identified with the finitely supported `R`-valued functions on the simplices. -/
noncomputable def singularChainLinearEquivFinsupp :
    ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n) ≃ₗ[R]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :=
  (sigmaConstLinearEquivFinsupp.{u, w, w} ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (ModuleCat.of R (ULift.{u} R))).trans
    (Finsupp.mapRange.linearEquiv (ULift.moduleEquiv : ULift.{u} R ≃ₗ[R] R))

variable {X n}

/-- The singular chain `1 · σ` of `X` with coefficients in `R` carried by a singular simplex
`σ`: the generator, indexed by `σ`, of the module of singular chains of Mathlib's singular
chain complex. -/
noncomputable def singularSimplexChain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n :=
  (SSet.ιChainComplex (R := ModuleCat.of R (ULift.{u} R))
    (TopCat.toSSet.obj (TopCat.of X)) σ).hom (ULift.up 1)

/-- The chain of a singular simplex `σ` corresponds to the function with the single value `1`
at `σ`. -/
theorem singularChainLinearEquivFinsupp_singularSimplexChain
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularChainLinearEquivFinsupp R X n (singularSimplexChain R σ) = Finsupp.single σ 1 := by
  change Finsupp.mapRange.linearEquiv (ULift.moduleEquiv : ULift.{u} R ≃ₗ[R] R)
    (sigmaConstLinearEquivFinsupp.{u, w, w} ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
      (ModuleCat.of R (ULift.{u} R))
      ((Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ => ModuleCat.of R (ULift.{u} R))
        σ).hom (ULift.up 1))) = Finsupp.single σ 1
  rw [sigmaConstLinearEquivFinsupp_ι]
  simp

/-- Two `R`-linear maps on the singular `n`-chains with coefficients in `R` which agree on the
chain of every singular simplex are equal. -/
theorem singularChain_linearMap_ext {M : Type t} [AddCommGroup M] [Module R M]
    {f g : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n) →ₗ[R] M}
    (h : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌,
      f (singularSimplexChain R σ) = g (singularSimplexChain R σ)) : f = g := by
  have key : f.comp (singularChainLinearEquivFinsupp R X n).symm.toLinearMap =
      g.comp (singularChainLinearEquivFinsupp R X n).symm.toLinearMap := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply]
    rw [← singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.symm_apply_apply]
    exact h σ
  ext c
  have := congrArg (fun k => k (singularChainLinearEquivFinsupp R X n c)) key
  simpa using this

/-- The boundary of the chain of a singular simplex is the alternating sum of the chains of
its faces. -/
theorem d_singularSimplexChain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom
        (singularSimplexChain R σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularSimplexChain R ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  have h := congrArg (fun f => f.hom (ULift.up 1 : ULift.{u} R))
    (SSet.ιChainComplex_d (R := ModuleCat.of R (ULift.{u} R))
      (TopCat.toSSet.obj (TopCat.of X)) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

/-- In terms of finitely supported functions on simplices: extending a function `φ` on the
singular `n`-simplices linearly to chains and applying it to the boundary of a chain is the
linear extension of the alternating sum of `φ` over the faces, applied to the chain. -/
theorem llift_singularChainLinearEquivFinsupp_d {A : Type v} [AddCommGroup A] [Module R A]
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)) :
    Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) φ
        (singularChainLinearEquivFinsupp R X n
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c)) =
      Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
        (fun σ => ∑ i : Fin (n + 2),
          ((-1) ^ (i : ℕ) : ℤ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))
        (singularChainLinearEquivFinsupp R X (n + 1) c) := by
  have key : ((Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) φ).comp
        (singularChainLinearEquivFinsupp R X n).toLinearMap).comp
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom =
      (Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
        (fun σ => ∑ i : Fin (n + 2),
          ((-1) ^ (i : ℕ) : ℤ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ))).comp
        (singularChainLinearEquivFinsupp R X (n + 1)).toLinearMap := by
    refine singularChain_linearMap_ext R fun σ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, d_singularSimplexChain, map_sum,
      map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.llift_apply,
      Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  exact congrArg (fun k => k c) key

/-- The chain map induced by a continuous map `f` sends the chain of a singular simplex to the
chain of its image under `f`. -/
theorem map_singularSimplexChain {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).f n).hom (singularSimplexChain R σ) =
      singularSimplexChain R ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) σ) := by
  have h := congrArg (fun g => g.hom (ULift.up 1 : ULift.{u} R))
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of R (ULift.{u} R)) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- For integer coefficients, the chain of a singular simplex given as a continuous map from the
standard simplex is the chain of the corresponding simplex of the singular simplicial set. -/
theorem simplexChain_eq_singularSimplexChain (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    simplexChain σ =
      singularSimplexChain ℤ ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) :=
  rfl

end AlgebraicTopology
