/-
Computing the Kronecker pairing with coefficients in two modules.
-/
import Canon.AlgebraicTopology.KroneckerPairing
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One

/-!
# Computing the Kronecker pairing `H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ`

* `AlgebraicTopology.singularChainPairing_eq_sum`: the value of a cochain on a chain as a sum over
  the simplices of the chain.
* `AlgebraicTopology.eq_singularChainPairing`: the evaluation is the only bilinear map with the
  values `f(σ) ⊗ r` on the chains `r σ`.
* `AlgebraicTopology.singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ`: the pairing of the
  class of a cocycle with the class of a cycle is the value of the cocycle on the cycle.
* `AlgebraicTopology.singularCohomologyB.eq_kroneckerPairing`: the pairing is the only linear map
  on the tensor product with these values.
* `AlgebraicTopology.singularCohomologyB.kroneckerPairing_map`: naturality,
  `⟨f^* a, h⟩ = ⟨a, f_* h⟩`.
* `AlgebraicTopology.singularCohomologyB.kroneckerPairing_mk_tmul_vertexAt`,
  `AlgebraicTopology.singularCohomologyB.kroneckerPairing_mk_tmul_ofPath`: the values on the class
  of a point and on the class of a loop, with a coefficient.
* `AlgebraicTopology.singularCohomologyB.kroneckerPairing_tmul_eq`: for the coefficients `R` in
  homology, the pairing is `⟨a, h⟩ ⊗ 1` with `⟨a, h⟩` the pairing
  `AlgebraicTopology.singularCohomologyB.kronecker` with values in the coefficients of cohomology.
* `AlgebraicTopology.singularCohomologyB.kroneckerPairing_circle_surjective`: on the circle the
  pairing in degree one is onto.
-/

universe u v w t

open CategoryTheory Simplicial Opposite TensorProduct

namespace AlgebraicTopology

variable (k : Type w) [CommRing k] {X : Type u} [TopologicalSpace X] {Y : Type u}
  [TopologicalSpace Y] {π : Type v} [AddCommGroup π] [Module k π]
  (ρ : Type t) [AddCommGroup ρ] [Module k ρ] {p : ℕ}

/-- The evaluation of a cochain `f` on a chain `c = ∑ r_σ σ` is `∑ f(σ) ⊗ r_σ`, the sum over the
singular simplices in the support of `c`. -/
theorem singularChainPairing_eq_sum (f : singularCochain X π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X p) :
    singularChainPairing k X π ρ p f c =
      (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p c).sum
        fun σ r => f σ ⊗ₜ[k] r.down := by
  conv_lhs => rw [eq_sum_singularCoeffChain.{u, w, t} k (ULift.{u} ρ) c]
  rw [map_sum]
  simp only [singularChainPairing_singularCoeffChain]
  rfl

/-- The evaluation of cochains on chains is the only `k`-bilinear map which sends a cochain `f`
and a chain `r σ` to `f(σ) ⊗ r`. -/
theorem eq_singularChainPairing
    (B : singularCochain X π p →ₗ[k]
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X p →ₗ[k] π ⊗[k] ρ))
    (hB : ∀ (f : singularCochain X π p) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
      (r : ULift.{u} ρ),
      B f (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ r) = f σ ⊗ₜ[k] r.down) :
    B = singularChainPairing k X π ρ p := by
  refine LinearMap.ext fun f => singularCoeffChain_linearMap_ext.{u, w, t} k (ULift.{u} ρ)
    fun σ r => ?_
  rw [hB, singularChainPairing_singularCoeffChain]

/-- Evaluation is natural: the pull-back of a cochain along `f`, evaluated on a chain, is the
cochain evaluated on the image of the chain under `f`. -/
theorem singularChainPairing_singularCochainMap (f : C(X, Y)) (φ : singularCochain Y π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X p) :
    singularChainPairing k X π ρ p (singularCochainMap k π p f φ) c =
      singularChainPairing k Y π ρ p φ
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).map
          (TopCat.ofHom f)).f p).hom c) := by
  have key : singularChainPairing k X π ρ p (singularCochainMap k π p f φ) =
      (singularChainPairing k Y π ρ p φ).comp
        ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).map
          (TopCat.ofHom f)).f p).hom := by
    refine singularCoeffChain_linearMap_ext.{u, w, t} k (ULift.{u} ρ) fun σ r => ?_
    rw [LinearMap.comp_apply, map_singularCoeffChain, singularChainPairing_singularCoeffChain,
      singularChainPairing_singularCoeffChain]
    rfl
  exact congrArg (fun l => l c) key

/-- Every singular `0`-chain with coefficients in `ρ` is a cycle: it is the image of an element
of the module of `0`-cycles. -/
theorem exists_iCycles_zero_eq_singularCoeffChain
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X 0) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles 0,
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles 0).hom z = c := by
  refine HomologicalComplex.exists_iCycles_eq_of_d_eq_zero _ 0 c ?_
  have h : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
    (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
    HomologicalComplex.shape _ _ _ (by simp)
  rw [h]
  rfl

/-- The chain `r γ` of the singular simplex of a loop `γ` with a coefficient `r` is killed by
the boundary. -/
theorem d_singularCoeffChain_ofPath {x : X} (γ : Path x x) (r : ULift.{u} ρ) :
    ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)).d 1 0).hom
        (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.ofPath γ) r) = 0 := by
  rw [d_singularCoeffChain, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
    SingularSimplex.δ_one_ofPath]
  simp

/-- The evaluation of a `0`-cochain `f` on the boundary of the chain `r γ` of a path `γ` from
`a` to `b` is `(f(b) - f(a)) ⊗ r`. -/
theorem singularChainPairing_d_ofPath (f : singularCochain X π 0) {a b : X} (γ : Path a b)
    (r : ULift.{u} ρ) :
    singularChainPairing k X π ρ 0 f
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d 1 0).hom
            (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.ofPath γ) r)) =
      (f (SingularSimplex.vertexAt b) - f (SingularSimplex.vertexAt a)) ⊗ₜ[k] r.down := by
  rw [d_singularCoeffChain, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
    SingularSimplex.δ_one_ofPath, map_add, map_zsmul, map_zsmul,
    singularChainPairing_singularCoeffChain, singularChainPairing_singularCoeffChain,
    TensorProduct.sub_tmul]
  simp [sub_eq_add_neg]

variable {ρ}

/-- The Kronecker pairing of the class of a cocycle `φ` with the class of a cycle `z` is the value
of `φ` on `z`. -/
theorem singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ (φ : singularCocyclesB k X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p) :
    singularCohomologyB.kroneckerPairing k X π ρ p
        ((Submodule.Quotient.mk φ : singularCohomologyB k X π p) ⊗ₜ[k]
          ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
            (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
      singularChainPairing k X π ρ p (φ : singularCochain X π p)
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z) :=
  singularCocycleClassPairing_homologyπ k ρ φ z

/-- The Kronecker pairing is the only `k`-linear map on `H^p(X; π) ⊗ H_p(X; ρ)` which sends
`[φ] ⊗ [z]`, for a cocycle `φ` and a cycle `z`, to the value of `φ` on `z`. -/
theorem singularCohomologyB.eq_kroneckerPairing
    (L : singularCohomologyB k X π p ⊗[k]
        (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) →ₗ[k] π ⊗[k] ρ)
    (hL : ∀ (φ : singularCocyclesB k X π p)
      (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p),
      L ((Submodule.Quotient.mk φ : singularCohomologyB k X π p) ⊗ₜ[k]
          ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
            (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
        singularChainPairing k X π ρ p (φ : singularCochain X π p)
          (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
            (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z)) :
    L = singularCohomologyB.kroneckerPairing k X π ρ p := by
  refine TensorProduct.ext' fun a h => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) p h
  exact (hL φ z).trans (singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ k φ z).symm

/-- The Kronecker pairing is natural: `⟨f^* a, h⟩ = ⟨a, f_* h⟩` for a continuous map `f`. -/
theorem singularCohomologyB.kroneckerPairing_map (f : C(X, Y)) (a : singularCohomologyB k Y π p)
    (h : ((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) :
    singularCohomologyB.kroneckerPairing k X π ρ p
        (singularCohomologyB.map k π p f a ⊗ₜ[k] h) =
      singularCohomologyB.kroneckerPairing k Y π ρ p
        (a ⊗ₜ[k] (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
          (ModuleCat.of k (ULift.{u} ρ))).map (TopCat.ofHom f)).hom h) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)) p h
  rw [← hz, singularCohomologyB.map_mk, singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ,
    coe_singularCocycleMap, singularChainPairing_singularCochainMap]
  have h1 : (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
        (ModuleCat.of k (ULift.{u} ρ))).map (TopCat.ofHom f)).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of Y)).homologyπ p).hom
        ((HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).map (TopCat.ofHom f)) p).hom z) := by
    have := HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).map
        (TopCat.ofHom f)) p
    exact congrArg (fun g => g.hom z) this
  have h2 : ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
    (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of Y)).iCycles p).hom
      ((HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).map (TopCat.ofHom f)) p).hom z) =
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).map
        (TopCat.ofHom f)).f p).hom
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z) := by
    have := HomologicalComplex.cyclesMap_i
      (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).map
        (TopCat.ofHom f)) p
    exact congrArg (fun g => g.hom z) this
  rw [h1, singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ, h2]

/-- The Kronecker pairing of the class of a `0`-cocycle `φ` with the class
of the `0`-chain `r x`, a point `x` with the coefficient `r`, is `φ(x) ⊗ r`. -/
theorem singularCohomologyB.kroneckerPairing_mk_tmul_vertexAt (φ : singularCocyclesB k X π 0)
    (x : X) (r : ULift.{u} ρ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles 0,
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles 0).hom z =
          singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.vertexAt x) r ∧
      singularCohomologyB.kroneckerPairing k X π ρ 0
          ((Submodule.Quotient.mk φ : singularCohomologyB k X π 0) ⊗ₜ[k]
            ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
              (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ 0).hom z) =
        (φ : singularCochain X π 0) (SingularSimplex.vertexAt x) ⊗ₜ[k] r.down := by
  obtain ⟨z, hz⟩ := exists_iCycles_zero_eq_singularCoeffChain k ρ
    (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.vertexAt x) r)
  exact ⟨z, hz, by
    rw [singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ, hz,
      singularChainPairing_singularCoeffChain]⟩

/-- The Kronecker pairing of the class of a `1`-cocycle `φ` with the class
of the `1`-chain `r γ`, a loop `γ` with the coefficient `r`, is `φ(γ) ⊗ r`. -/
theorem singularCohomologyB.kroneckerPairing_mk_tmul_ofPath (φ : singularCocyclesB k X π 1)
    {x : X} (γ : Path x x)
    (r : ULift.{u} ρ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles 1).hom z =
          singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.ofPath γ) r ∧
      singularCohomologyB.kroneckerPairing k X π ρ 1
          ((Submodule.Quotient.mk φ : singularCohomologyB k X π 1) ⊗ₜ[k]
            ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
              (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ 1).hom z) =
        (φ : singularCochain X π 1) (SingularSimplex.ofPath γ) ⊗ₜ[k] r.down := by
  obtain ⟨z, hz⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero
    (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)) 1
      (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.ofPath γ) r) (by
      rw [ChainComplex.next_nat_succ]
      exact d_singularCoeffChain_ofPath k ρ γ r)
  exact ⟨z, hz, by
    rw [singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ, hz,
      singularChainPairing_singularCoeffChain]⟩

section Ring

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] {p : ℕ}

/-- The chain `r σ` with a coefficient `r` of `ULift R` is `r` times the chain `1 · σ`. -/
theorem singularCoeffChain_ulift (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (r : ULift.{u} R) :
    singularCoeffChain.{u, w, w} R (ULift.{u} R) σ r = r.down • singularSimplexChain R σ := by
  have hr : r = r.down • (ULift.up 1 : ULift.{u} R) := by
    apply ULift.ext
    simp
  conv_lhs => rw [hr]
  exact map_smul _ _ _

/-- For the coefficients `R` in homology, the evaluation of a cochain with values in an
`R`-module `A` on a chain is `φ(c) ⊗ 1`, with `φ(c)` the evaluation with values in `A`. -/
theorem singularChainPairing_eq_eval_tmul_one (φ : singularCochain X A p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X p) :
    singularChainPairing R X A R p φ c = singularChainEval R p φ c ⊗ₜ[R] (1 : R) := by
  have key : singularChainPairing R X A R p φ =
      ((TensorProduct.mk R A R).flip 1).comp (singularChainEval R p φ) := by
    refine singularCoeffChain_linearMap_ext.{u, w, w} R (ULift.{u} R) fun σ r => ?_
    rw [singularChainPairing_singularCoeffChain, LinearMap.comp_apply, singularCoeffChain_ulift,
      map_smul, singularChainEval_singularSimplexChain, LinearMap.flip_apply,
      TensorProduct.mk_apply, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact congrArg (fun l => l c) key

/-- For the coefficients `R` in homology, the Kronecker pairing is `⟨a, h⟩ ⊗ 1`, where `⟨a, h⟩`
is the Kronecker pairing with values in `A`. -/
theorem singularCohomologyB.kroneckerPairing_tmul_eq (a : singularCohomologyB R X A p)
    (h : ((singularHomologyFunctor (ModuleCat.{max u w} R) p).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :
    singularCohomologyB.kroneckerPairing R X A R p (a ⊗ₜ[R] h) =
      singularCohomologyB.kronecker R X A p a h ⊗ₜ[R] (1 : R) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) p h
  rw [singularCohomologyB.kronecker_mk_homologyπ]
  exact (singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ R φ z).trans
    (singularChainPairing_eq_eval_tmul_one R _ _)

end Ring

section Circle

variable (k : Type w) [CommRing k] {π : Type v} [AddCommGroup π] [Module k π]
  {ρ : Type t} [AddCommGroup ρ] [Module k ρ]

/-- On the circle, the Kronecker pairing with the class of the `1`-chain `r` times the loop that
runs once counterclockwise around the circle is `a ↦ ε(a) ⊗ r`, where `ε` is the isomorphism of
`H^1(S¹; π)` with `π` given by evaluation on this loop. -/
theorem singularCohomologyB.exists_kroneckerPairing_circle_loop (r : ρ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{t} k)).obj
        (ModuleCat.of k (ULift.{0} ρ))).obj (TopCat.of Circle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{t} k)).obj
        (ModuleCat.of k (ULift.{0} ρ))).obj (TopCat.of Circle)).iCycles 1).hom z =
          singularCoeffChain k (ULift.{0} ρ) (SingularSimplex.ofPath (Circle.loop 0 1))
            (ULift.up r) ∧
      ∀ a : singularCohomologyB k Circle π 1,
        singularCohomologyB.kroneckerPairing k Circle π ρ 1
            (a ⊗ₜ[k] ((((singularChainComplexFunctor (ModuleCat.{t} k)).obj
              (ModuleCat.of k (ULift.{0} ρ))).obj (TopCat.of Circle)).homologyπ 1).hom z) =
          singularCohomologyOneCircle k π a ⊗ₜ[k] r := by
  obtain ⟨z, hz⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero
    (((singularChainComplexFunctor (ModuleCat.{t} k)).obj
      (ModuleCat.of k (ULift.{0} ρ))).obj (TopCat.of Circle)) 1
    (singularCoeffChain k (ULift.{0} ρ) (SingularSimplex.ofPath (Circle.loop 0 1)) (ULift.up r))
    (by
      rw [ChainComplex.next_nat_succ]
      exact d_singularCoeffChain_ofPath k ρ (Circle.loop 0 1) (ULift.up r))
  refine ⟨z, hz, fun a => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ, hz,
    singularChainPairing_singularCoeffChain, singularCohomologyOneCircle_mk]

/-- On the circle the Kronecker pairing `H^1(S¹; π) ⊗ H_1(S¹; ρ) → π ⊗ ρ` is onto. -/
theorem singularCohomologyB.kroneckerPairing_circle_surjective :
    Function.Surjective (singularCohomologyB.kroneckerPairing k Circle π ρ 1) := by
  intro x
  induction x with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a r =>
    obtain ⟨z, -, h⟩ := singularCohomologyB.exists_kroneckerPairing_circle_loop k (π := π) r
    exact ⟨_, by rw [h ((singularCohomologyOneCircle k π).symm a), LinearEquiv.apply_symm_apply]⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩

end Circle

end AlgebraicTopology
