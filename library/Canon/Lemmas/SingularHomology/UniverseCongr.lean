/-
Singular homology of homeomorphic spaces in different universes.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.SingularHomology.ChainModule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Singular homology of homeomorphic spaces in different universes

Mathlib's singular homology of a space `X : Type u` takes its values in modules of a universe
that depends on that of `X`, so the functoriality of homology compares only spaces of one
universe.  A homeomorphism
between spaces of two universes still identifies their singular simplices, compatibly with the
faces, hence their singular chains and their homology.

## Main definitions

* `CategoryTheory.ShortComplex.moduleCatHomologyCongr`: linear equivalences between the terms of
  two short complexes of modules, of any two universes, that commute with the maps give a linear
  equivalence of their homology.
* `AlgebraicTopology.singularHomologyCongr R e n`: the linear equivalence
  `H_n(X; R) ≃ H_n(Y; R)` of a homeomorphism `e : X ≃ₜ Y`, the spaces in any two universes.

## Main results

* `AlgebraicTopology.HasHomologyOfPoint.of_homeomorph`: having the homology of a point passes
  along homeomorphisms, whatever the universes.
-/

universe u u' v a b

open CategoryTheory Simplicial Opposite

namespace CategoryTheory.ShortComplex

variable {R : Type v} [Ring R] (S : ShortComplex (ModuleCat.{a} R))
  (S' : ShortComplex (ModuleCat.{b} R)) (e₁ : S.X₁ ≃ₗ[R] S'.X₁) (e₂ : S.X₂ ≃ₗ[R] S'.X₂)
  (e₃ : S.X₃ ≃ₗ[R] S'.X₃) (h₁₂ : ∀ x, e₂ (S.f.hom x) = S'.f.hom (e₁ x))
  (h₂₃ : ∀ x, e₃ (S.g.hom x) = S'.g.hom (e₂ x))

include h₂₃ in
/-- Linear equivalences of two short complexes of modules that commute with the second maps
carry the kernel of the one onto the kernel of the other. -/
theorem map_ker_g_of_linearEquiv :
    (LinearMap.ker S.g.hom).map (e₂ : S.X₂ →ₗ[R] S'.X₂) = LinearMap.ker S'.g.hom := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← h₂₃, hx, map_zero]
  · intro hy
    refine ⟨e₂.symm y, e₃.injective ?_, e₂.apply_symm_apply y⟩
    rw [h₂₃, e₂.apply_symm_apply, hy, map_zero]

/-- Linear equivalences between the terms of two short complexes of modules, of any two
universes, that commute with the maps induce a linear equivalence of the homology. -/
noncomputable def moduleCatHomologyCongr : S.homology ≃ₗ[R] S'.homology :=
  S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv (LinearMap.range S.moduleCatToCycles)
      (LinearMap.range S'.moduleCatToCycles)
      (LinearEquiv.ofSubmodules e₂ _ _ (map_ker_g_of_linearEquiv S S' e₂ e₃ h₂₃))
      (by
        ext z
        simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e₁ x, Subtype.ext (h₁₂ x).symm⟩
        · rintro ⟨x', rfl⟩
          refine ⟨S.moduleCatToCycles (e₁.symm x'), ⟨_, rfl⟩, Subtype.ext ?_⟩
          change e₂ (S.f.hom (e₁.symm x')) = S'.f.hom x'
          rw [h₁₂, e₁.apply_symm_apply]) ≪≫ₗ
    S'.moduleCatHomologyIso.toLinearEquiv.symm

end CategoryTheory.ShortComplex

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y]

/-- The bijection between the singular `n`-simplices of two homeomorphic spaces, of any two
universes: a simplex of `X` goes to its composite with the homeomorphism. -/
noncomputable def singularSimplexCongr (e : X ≃ₜ Y) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ ≃ (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ :=
  ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).trans
    { toFun := fun σ => (e : C(X, Y)).comp σ
      invFun := fun τ => (e.symm : C(Y, X)).comp τ
      left_inv := fun σ => by ext z; simp
      right_inv := fun τ => by ext z; simp }).trans
    (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋n⦌)).symm

/-- The bijection between the singular simplices of two homeomorphic spaces commutes with the
face maps. -/
theorem singularSimplexCongr_δ (e : X ≃ₜ Y) {n : ℕ} (i : Fin (n + 2))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularSimplexCongr e n ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (TopCat.toSSet.obj (TopCat.of Y)).δ i (singularSimplexCongr e (n + 1) σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋n⦌)).injective
  ext z
  have h := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of Y) (singularSimplexCongr e (n + 1) σ) i z
  simp only [singularSimplexCongr, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h ⊢
  rw [h]
  exact congrArg e (TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) σ i z)

/-- The linear equivalence between the singular `n`-chains of two homeomorphic spaces, of any
two universes, with coefficients in a commutative ring. -/
noncomputable def singularChainCongr (e : X ≃ₜ Y) (n : ℕ) :
    ((((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n) ≃ₗ[R]
    ((((singularChainComplexFunctor (ModuleCat.{max u' v} R)).obj
      (ModuleCat.of R (ULift.{u'} R))).obj (TopCat.of Y)).X n) :=
  (singularChainLinearEquivFinsupp R X n).trans
    ((Finsupp.domLCongr (singularSimplexCongr e n)).trans
      (singularChainLinearEquivFinsupp R Y n).symm)

/-- The equivalence of singular chains sends the chain of a simplex to the chain of the
corresponding simplex. -/
theorem singularChainCongr_singularSimplexChain (e : X ≃ₜ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularChainCongr R e n (singularSimplexChain R σ) =
      singularSimplexChain R (singularSimplexCongr e n σ) := by
  rw [singularChainCongr, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.symm_apply_eq,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.domLCongr_single]

/-- The equivalence of singular chains commutes with the boundary operators. -/
theorem singularChainCongr_d (e : X ≃ₜ Y) (i j : ℕ)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X i) :
    singularChainCongr R e j
        (((((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d i j).hom c) =
      ((((singularChainComplexFunctor (ModuleCat.{max u' v} R)).obj
        (ModuleCat.of R (ULift.{u'} R))).obj (TopCat.of Y)).d i j).hom
          (singularChainCongr R e i c) := by
  by_cases h : j + 1 = i
  · subst h
    have key : (singularChainCongr R e j).toLinearMap.comp
          ((((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (j + 1) j).hom =
        (((((singularChainComplexFunctor (ModuleCat.{max u' v} R)).obj
          (ModuleCat.of R (ULift.{u'} R))).obj (TopCat.of Y)).d (j + 1) j).hom).comp
            (singularChainCongr R e (j + 1)).toLinearMap := by
      refine singularChain_linearMap_ext R fun σ => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, d_singularSimplexChain, map_sum,
        map_zsmul, singularChainCongr_singularSimplexChain, singularSimplexCongr_δ]
    exact congrArg (fun k => k c) key
  · rw [HomologicalComplex.shape _ i j h, HomologicalComplex.shape _ i j h]
    simp

/-- The linear equivalence `H_n(X; R) ≃ H_n(Y; R)` of singular homology with coefficients in a
commutative ring induced by a homeomorphism `e : X ≃ₜ Y` between spaces of any two universes. -/
noncomputable def singularHomologyCongr (e : X ≃ₜ Y) (n : ℕ) :
    singularHomology R n X ≃ₗ[R] singularHomology R n Y :=
  ShortComplex.moduleCatHomologyCongr
    ((((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).sc n)
    ((((singularChainComplexFunctor (ModuleCat.{max u' v} R)).obj
      (ModuleCat.of R (ULift.{u'} R))).obj (TopCat.of Y)).sc n)
    (singularChainCongr R e _) (singularChainCongr R e n) (singularChainCongr R e _)
    (fun c => singularChainCongr_d R e _ _ c) (fun c => singularChainCongr_d R e _ _ c)

/-- A space homeomorphic to a space with the homology of a point has the homology of a point,
whatever the universes of the two spaces. -/
theorem HasHomologyOfPoint.of_homeomorph (e : X ≃ₜ Y) (h : HasHomologyOfPoint R X) :
    HasHomologyOfPoint R Y := fun n =>
  ⟨(singularHomologyCongr R e n).symm.trans (h n).some⟩

end AlgebraicTopology
