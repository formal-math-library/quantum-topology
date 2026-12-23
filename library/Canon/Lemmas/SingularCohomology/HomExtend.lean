/-
The Hom cochain complex of a chain complex of modules placed in the integer grading.
-/
import Canon.Algebra.Homology.Kunneth
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# The Hom cochain complex of a chain complex placed in the integer grading

`ChainComplex.homCochainComplex` takes a chain complex graded by the integers.  For a chain
complex `K` graded by the natural numbers and extended by zero along an embedding `e` of the
shapes, this file computes the terms and the differential of the Hom cochain complex in terms
of `K`, and compares the result for the singular chain complex with the functions on singular
simplices.

## Main definitions

* `ChainComplex.homCochainComplexExtendEquiv K e M h`: for `e.f n = p`, the term of degree `p`
  of the Hom cochain complex of the extension of `K` into `M` is `Hom_R (K_n, M)`.
* `AlgebraicTopology.singularCochainEquivDual R X A n`: the functions on the singular
  `n`-simplices of `X` with values in `A` are the linear maps to `A` on the singular `n`-chains
  of `X` with coefficients in `R`.
* `AlgebraicTopology.singularChainOfSimplex R σ`: the chain `1 · σ` of a singular simplex.
* `Submodule.quotientSubmoduleOfEquiv`: a linear equivalence carrying two nested submodules to
  two others induces an equivalence of the quotients.

## Main results

* `ChainComplex.homCochainComplexExtendEquiv_d`: the differential out of degree `p` is
  `(-1) ^ p` times composition with the differential of `K`.
* `ChainComplex.isZero_homCochainComplex_extend_X`: the terms of the degrees outside the image
  of `e` are zero.
* `AlgebraicTopology.singularCochainEquivDual_apply_singularChainOfSimplex`: the linear
  extension of a function on simplices has the value of the function on the chain of each
  simplex.
* `AlgebraicTopology.singularCochainEquivDual_singularCoboundary`: composition with the boundary
  of singular chains is the coboundary of functions on simplices.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

/-- Multiplication by the sign `(-1) ^ p` kills only the zero element. -/
theorem Int.negOnePow_smul_eq_zero_iff {M : Type*} [AddCommGroup M] (p : ℤ) (x : M) :
    (p.negOnePow : ℤ) • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or p.negOnePow with h | h <;> simp [h]

/-- A linear equivalence `e` carrying a submodule `p` onto `p'` and a submodule `q ≤ p` onto
`q'` induces a linear equivalence of `p` modulo `q` with `p'` modulo `q'`. -/
noncomputable def Submodule.quotientSubmoduleOfEquiv {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (p q : Submodule R M)
    (p' q' : Submodule R N) (hp : p.map (e : M →ₗ[R] N) = p') (hq : q.map (e : M →ₗ[R] N) = q')
    (hqp : q ≤ p) : (p ⧸ q.submoduleOf p) ≃ₗ[R] (p' ⧸ q'.submoduleOf p') :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules e p p' hp) (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply]
    rw [← hq]
    constructor
    · rintro ⟨⟨x, hx⟩, hb, h⟩
      exact ⟨x, hb, congrArg Subtype.val h⟩
    · rintro ⟨x, hb, rfl⟩
      exact ⟨⟨x, hqp hb⟩, hb, rfl⟩)

namespace ChainComplex

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ)
  (e : ComplexShape.Embedding (ComplexShape.down ℕ) (ComplexShape.down ℤ)) (M : ModuleCat.{u} R)

/-- For a chain complex `K` graded by the natural numbers, extended by zero along an embedding
`e` with `e.f n = p`: the term of degree `p` of the Hom cochain complex into `M` is identified
with `Hom_R (K_n, M)`, a linear map on the term of degree `p` of the extension going to its
composite with the isomorphism of `K_n` with that term. -/
noncomputable def homCochainComplexExtendEquiv {n : ℕ} {p : ℤ} (h : e.f n = p) :
    (homCochainComplex (K.extend e) M).X p ≃ₗ[R] (K.X n →ₗ[R] M) :=
  LinearEquiv.congrLeft M R (K.extendXIso e h).toLinearEquiv

/-- Under the identifications with `Hom_R (K_n, M)`, the differential of the Hom cochain complex
out of the degree `p = e.f n` is `(-1) ^ p` times composition with the differential
`K_{n+1} → K_n`. -/
theorem homCochainComplexExtendEquiv_d {n : ℕ} {p q : ℤ} (hp : e.f n = p) (hq : e.f (n + 1) = q)
    (φ : (homCochainComplex (K.extend e) M).X p) :
    homCochainComplexExtendEquiv K e M hq (((homCochainComplex (K.extend e) M).d p q).hom φ) =
      (p.negOnePow : ℤ) • (homCochainComplexExtendEquiv K e M hp φ) ∘ₗ (K.d (n + 1) n).hom := by
  refine LinearMap.ext fun c => ?_
  have hd := congrArg (fun f => f.hom ((K.extendXIso e hq).inv.hom c)) (K.extend_d_eq e hq hp)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hd
  have hc : (K.extendXIso e hq).hom.hom ((K.extendXIso e hq).inv.hom c) = c := by
    have := congrArg (fun f => f.hom c) (K.extendXIso e hq).inv_hom_id
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at this
    exact this
  rw [hc] at hd
  change (p.negOnePow : ℤ) • (show (K.extend e).X p →ₗ[R] M from φ)
    (((K.extend e).d q p).hom ((K.extendXIso e hq).inv.hom c)) = _
  rw [hd]
  rfl

/-- The Hom cochain complex of the extension by zero of `K` is zero in the degrees outside the
image of the embedding. -/
theorem isZero_homCochainComplex_extend_X (p : ℤ) (hp : ∀ n, e.f n ≠ p) :
    IsZero ((homCochainComplex (K.extend e) M).X p) := by
  have h0 : IsZero ((K.extend e).X p) := K.isZero_extend_X e p hp
  have : Subsingleton ((K.extend e).X p) := ModuleCat.subsingleton_of_isZero h0
  have : Subsingleton ((K.extend e).X p →ₗ[R] M) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  change IsZero (ModuleCat.of R ((K.extend e).X p →ₗ[R] M))
  exact ModuleCat.isZero_of_subsingleton _

end ChainComplex

namespace AlgebraicTopology

variable (R : Type u) [CommRing R] (X : Type u) [TopologicalSpace X] (A : Type u)
  [AddCommGroup A] [Module R A]

/-- The singular chain complex of `X` with coefficients in the lift of `R` to its own universe is
isomorphic to the singular chain complex with coefficients in `R`. -/
noncomputable def singularChainsULiftIso :
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R (ULift.{u} R))).obj
        (TopCat.of X) ≅
      ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj (TopCat.of X) :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).mapIso
    (ULift.moduleEquiv (R := R) (M := R)).toModuleIso).app (TopCat.of X)

/-- The `A`-valued functions on the singular `n`-simplices of `X` are the `R`-linear maps to `A`
on the singular `n`-chains of `X` with coefficients in `R`, a function going to its linear
extension. -/
noncomputable def singularCochainEquivDual (n : ℕ) :
    singularCochain X A n ≃ₗ[R]
      ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of X)).X n →ₗ[R] A) :=
  (singularChainEvalEquiv R n).trans (LinearEquiv.congrLeft A R
    ((HomologicalComplex.eval _ _ n).mapIso (singularChainsULiftIso R X)).toLinearEquiv)

/-- The isomorphism of the singular chain complexes carries the summand of a singular simplex
`σ` to the summand of `σ`. -/
theorem ιChainComplex_singularChainsULiftIso_inv {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    SSet.ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSet.obj (TopCat.of X)) σ ≫
        (singularChainsULiftIso R X).inv.f n =
      (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
        SSet.ιChainComplex (R := ModuleCat.of R (ULift.{u} R))
          (TopCat.toSSet.obj (TopCat.of X)) σ := by
  dsimp [singularChainsULiftIso, singularChainComplexFunctor, SSet.chainComplexFunctor,
    SSet.ιChainComplex]
  exact Limits.ι_colimMap _ _

variable {X} in
/-- The chain `1 · σ` of a singular simplex `σ` in the singular chains of `X` with coefficients
in `R`: the value at `1` of the inclusion of the summand of `σ`. -/
noncomputable def singularChainOfSimplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      (TopCat.of X)).X n :=
  (SSet.ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSet.obj (TopCat.of X)) σ).hom 1

variable {X} in
/-- The boundary of the chain of a singular simplex is the alternating sum of the chains of its
faces. -/
theorem d_singularChainOfSimplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of X)).d (n + 1) n).hom (singularChainOfSimplex R σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        singularChainOfSimplex R ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  have h := congrArg (fun f => f.hom (1 : R))
    (SSet.ιChainComplex_d (R := ModuleCat.of R R) (TopCat.toSSet.obj (TopCat.of X)) σ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

variable {X} in
/-- The isomorphism of the singular chain complexes carries the chain `1 · σ` of a singular
simplex `σ` to the chain `1 · σ`. -/
theorem singularChainsULiftIso_inv_singularChainOfSimplex {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ((singularChainsULiftIso R X).inv.f n).hom (singularChainOfSimplex R σ) =
      singularSimplexChain R σ :=
  congrArg (fun f => f.hom (1 : R)) (ιChainComplex_singularChainsULiftIso_inv R X σ)

variable {X A} in
/-- The linear extension of a function `ψ` on singular simplices takes the value `ψ σ` on the
chain `1 · σ` of a singular simplex `σ`. -/
theorem singularCochainEquivDual_apply_singularChainOfSimplex {n : ℕ}
    (ψ : singularCochain X A n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularCochainEquivDual R X A n ψ (singularChainOfSimplex R σ) = ψ σ := by
  change singularChainEval R n ψ
    (((singularChainsULiftIso R X).inv.f n).hom (singularChainOfSimplex R σ)) = ψ σ
  rw [singularChainsULiftIso_inv_singularChainOfSimplex]
  exact singularChainEval_singularSimplexChain R ψ σ

/-- The linear extension of the coboundary of a function on singular simplices is the composite
of its linear extension with the boundary of singular chains. -/
theorem singularCochainEquivDual_singularCoboundary (n : ℕ) (ψ : singularCochain X A n) :
    singularCochainEquivDual R X A (n + 1) (singularCoboundary R X A n ψ) =
      (singularCochainEquivDual R X A n ψ) ∘ₗ
        ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (TopCat.of X)).d (n + 1) n).hom := by
  refine LinearMap.ext fun c => ?_
  have hκ := congrArg (fun f => f.hom c) ((singularChainsULiftIso R X).inv.comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hκ
  change singularChainEval R (n + 1) (singularCoboundary R X A n ψ)
      (((singularChainsULiftIso R X).inv.f (n + 1)).hom c) =
    singularChainEval R n ψ (((singularChainsULiftIso R X).inv.f n).hom
      (((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
          (TopCat.of X)).d (n + 1) n).hom c))
  rw [← lcomp_d_singularChainEval, ← hκ]
  rfl

end AlgebraicTopology
