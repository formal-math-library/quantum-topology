/-
Computing the Kronecker pairing.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Computing the Kronecker pairing

* `AlgebraicTopology.singularChainEval_singularSimplexChain`: the value of a cochain on the
  chain of a singular simplex.
* `AlgebraicTopology.singularCohomologyB.kronecker_mk_homologyπ`: the pairing of the class of a
  cocycle with the class of a cycle is the value of the cocycle on the cycle.
* `AlgebraicTopology.singularChainEvalEquiv`: cochains are the linear maps on chains.
* `AlgebraicTopology.singularChainEval_d_eq_zero`: a cocycle vanishes on boundaries.
* `AlgebraicTopology.singularCohomologyB.kronecker_mk_vertexAt`: the pairing of the class of a
  `0`-cocycle with the class of a point is the value of the cocycle at the point.
* `AlgebraicTopology.singularCohomologyB.kronecker_mk_ofPath`: the pairing of the class of a
  `1`-cocycle with the class of a loop is the value of the cocycle on the loop.
* `AlgebraicTopology.singularChainEval_simplexChain`: the value of a cochain on the integral
  chain of a singular simplex given as a continuous map from the standard simplex.
* `AlgebraicTopology.singularChainEval_singularCochainMap`,
  `AlgebraicTopology.singularCohomologyB.kronecker_map`: evaluation and the Kronecker pairing are
  natural, `⟨f^* a, h⟩ = ⟨a, f_* h⟩`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u}
  [TopologicalSpace Y] {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}

/-- The evaluation of a cochain on the chain of a singular simplex `σ` is its value at `σ`. -/
theorem singularChainEval_singularSimplexChain (φ : singularCochain X A n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularChainEval R n φ (singularSimplexChain R σ) = φ σ := by
  simp [singularChainEval, singularChainLinearEquivFinsupp_singularSimplexChain]

/-- The Kronecker pairing of the class of a cocycle `φ` with the class of a cycle `z` is the
value of `φ` on `z`. -/
theorem singularCohomologyB.kronecker_mk_homologyπ (φ : singularCocyclesB R X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    singularCohomologyB.kronecker R X A n (Submodule.Quotient.mk φ)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      singularChainEval R n (φ : singularCochain X A n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) :=
  singularCocycleEval_homologyπ R φ z

/-- The value of a cochain on the integral chain of a singular simplex given as a continuous
map from the standard simplex. -/
theorem singularChainEval_simplexChain {A : Type v} [AddCommGroup A]
    (φ : singularCochain X A n) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainEval ℤ n φ (simplexChain σ) =
      φ ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) := by
  rw [simplexChain_eq_singularSimplexChain, singularChainEval_singularSimplexChain]

/-- Evaluation is natural: the pull-back of a cochain along `f`, evaluated on a chain, is the
cochain evaluated on the image of the chain under `f`. -/
theorem singularChainEval_singularCochainMap (f : C(X, Y)) (φ : singularCochain Y A n)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n) :
    singularChainEval R n (singularCochainMap R A n f φ) c =
      singularChainEval R n φ
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).f n).hom c) := by
  have key : singularChainEval R n (singularCochainMap R A n f φ) =
      (singularChainEval R n φ).comp
        ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).f n).hom := by
    refine singularChain_linearMap_ext R fun σ => ?_
    rw [LinearMap.comp_apply, map_singularSimplexChain, singularChainEval_singularSimplexChain,
      singularChainEval_singularSimplexChain]
    rfl
  exact congrArg (fun k => k c) key

/-- The Kronecker pairing is natural: `⟨f^* a, h⟩ = ⟨a, f_* h⟩` for a continuous map `f`. -/
theorem singularCohomologyB.kronecker_map (f : C(X, Y)) (a : singularCohomologyB R Y A n)
    (h : ((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :
    singularCohomologyB.kronecker R X A n (singularCohomologyB.map R A n f a) h =
      singularCohomologyB.kronecker R Y A n a
        ((((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
          (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).hom h) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) n h
  rw [← hz, singularCohomologyB.map_mk, singularCohomologyB.kronecker_mk_homologyπ,
    coe_singularCocycleMap, singularChainEval_singularCochainMap]
  have h1 : (((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of Y)).homologyπ n).hom
        ((HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) n).hom z) := by
    have := HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) n
    exact congrArg (fun g => g.hom z) this
  have h2 : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of Y)).iCycles n).hom
      ((HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) n).hom z) =
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).f n).hom
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) := by
    have := HomologicalComplex.cyclesMap_i
      (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)) n
    exact congrArg (fun g => g.hom z) this
  rw [h1, singularCohomologyB.kronecker_mk_homologyπ, h2]

/-- Evaluation identifies the singular `n`-cochains with coefficients in `A` with the `R`-linear
maps from the module of singular `n`-chains with coefficients in `R` to `A`. -/
theorem singularChainEval_bijective (n : ℕ) :
    Function.Bijective (singularChainEval R n : singularCochain X A n →
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n →ₗ[R] A)) := by
  constructor
  · intro φ ψ h
    funext σ
    rw [← singularChainEval_singularSimplexChain R φ σ, h,
      singularChainEval_singularSimplexChain]
  · intro L
    refine ⟨fun σ => L (singularSimplexChain R σ), singularChain_linearMap_ext R fun σ => ?_⟩
    rw [singularChainEval_singularSimplexChain]

/-- The singular `n`-cochains with coefficients in `A` are the `R`-linear maps from the module
of singular `n`-chains with coefficients in `R` to `A`: the linear equivalence given by the
evaluation of cochains on chains. -/
noncomputable def singularChainEvalEquiv (n : ℕ) :
    singularCochain X A n ≃ₗ[R]
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n →ₗ[R] A) :=
  LinearEquiv.ofBijective (singularChainEval R n) (singularChainEval_bijective R n)

/-- A cocycle vanishes on every boundary. -/
theorem singularChainEval_d_eq_zero (φ : singularCocyclesB R X A n)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)) :
    singularChainEval R n (φ : singularCochain X A n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c) = 0 := by
  rw [singularChainEval_d, mem_singularCocycles_iff.1 φ.2, map_zero, LinearMap.zero_apply]

/-- Every singular `0`-chain is a cycle: it is the image of an element of the module of
`0`-cycles. -/
theorem exists_iCycles_zero_eq
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X 0) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 0,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 0).hom z = c := by
  have hc : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc 0).g.hom c = 0 := by
    have h : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d 0
          ((ComplexShape.down ℕ).next 0) = 0 :=
      HomologicalComplex.shape _ _ _ (by simp)
    change ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d 0
          ((ComplexShape.down ℕ).next 0)).hom c = 0
    rw [h]
    rfl
  exact ⟨((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc 0).moduleCatCyclesIso.inv.hom
        ⟨c, hc⟩,
    congrArg (fun f => f.hom ⟨c, hc⟩)
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc 0).moduleCatCyclesIso_inv_iCycles⟩

/-- The Kronecker pairing of the class of a `0`-cocycle `φ` with the class of a point `x`, the
homology class of the `0`-chain `1 · x`, is the value of `φ` at `x`. -/
theorem singularCohomologyB.kronecker_mk_vertexAt (φ : singularCocyclesB R X A 0) (x : X) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 0,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 0).hom z =
          singularSimplexChain R (SingularSimplex.vertexAt x) ∧
      singularCohomologyB.kronecker R X A 0 (Submodule.Quotient.mk φ)
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 0).hom z) =
        (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) := by
  obtain ⟨z, hz⟩ := exists_iCycles_zero_eq R (singularSimplexChain R (SingularSimplex.vertexAt x))
  exact ⟨z, hz, by
    rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain]⟩

/-- A singular chain of positive degree killed by the boundary is the image of an element of the
module of cycles. -/
theorem exists_iCycles_eq_of_d_eq_zero
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1))
    (hc : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c = 0) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles (n + 1),
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles (n + 1)).hom z = c := by
  have hc' : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc (n + 1)).g.hom c = 0 := by
    change ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1)
          ((ComplexShape.down ℕ).next (n + 1))).hom c = 0
    rw [ChainComplex.next_nat_succ]
    exact hc
  exact ⟨((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc (n + 1)).moduleCatCyclesIso.inv.hom
        ⟨c, hc'⟩,
    congrArg (fun f => f.hom ⟨c, hc'⟩)
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc
          (n + 1)).moduleCatCyclesIso_inv_iCycles⟩

/-- The chain of the singular simplex of a loop is killed by the boundary. -/
theorem d_singularSimplexChain_ofPath {x : X} (γ : Path x x) :
    ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d 1 0).hom
        (singularSimplexChain R (SingularSimplex.ofPath γ)) = 0 := by
  rw [d_singularSimplexChain, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
    SingularSimplex.δ_one_ofPath]
  simp

/-- The Kronecker pairing of the class of a `1`-cocycle `φ` with the class of a loop `γ`, the
homology class of the `1`-chain `1 · γ`, is the value of `φ` on the singular simplex of `γ`. -/
theorem singularCohomologyB.kronecker_mk_ofPath (φ : singularCocyclesB R X A 1) {x : X}
    (γ : Path x x) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 1).hom z =
          singularSimplexChain R (SingularSimplex.ofPath γ) ∧
      singularCohomologyB.kronecker R X A 1 (Submodule.Quotient.mk φ)
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 1).hom z) =
        (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) := by
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R
    (singularSimplexChain R (SingularSimplex.ofPath γ)) (d_singularSimplexChain_ofPath R γ)
  exact ⟨z, hz, by
    rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain]⟩

end AlgebraicTopology
