import Canon.Lemmas.Port.Notions.Manifold.Torsion.CellularComplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Singular chains with coefficients, as free modules on simplices

The singular chains with coefficients in a ring are the free module on the singular simplices;
this gives coordinates, the boundary formula and the effect of continuous maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial

namespace Port.SingularChainsOver

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Coordinates of chains with respect to the singular simplices. -/
def reprHom (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularChainsOver R X).X n ⟶ ModuleCat.of R (C(stdSimplex ℝ (Fin (n + 1)), X) →₀ R) :=
  Sigma.desc fun s =>
    ModuleCat.ofHom (Finsupp.lsingle ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)) s))

theorem reprHom_simplexChain (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (reprHom R X n).hom (simplexChain R σ) = Finsupp.single σ 1 := by
  have e : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ) ≫ reprHom R X n =
      ModuleCat.ofHom (Finsupp.lsingle ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌))
        ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm σ))) := Sigma.ι_desc _ _
  refine (congrArg (fun g => g.hom (1 : R)) e).trans ?_
  simp only [Equiv.apply_symm_apply]
  rfl

theorem linearMap_ext {M : Type} [AddCommGroup M] [Module R M]
    {f g : (singularChainsOver R X).X n →ₗ[R] M}
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), f (simplexChain R σ) = g (simplexChain R σ)) :
    f = g := by
  have key : (ModuleCat.ofHom f : (singularChainsOver R X).X n ⟶ ModuleCat.of R M)
      = ModuleCat.ofHom g := by
    refine SSet.chainComplex_hom_ext fun x => ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have := h ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)) x)
    simp only [simplexChain, Equiv.symm_apply_apply] at this
    exact this
  exact congrArg ModuleCat.Hom.hom key

/-- The singular chains are the free module on the singular simplices. -/
def repr (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularChainsOver R X).X n ≃ₗ[R] (C(stdSimplex ℝ (Fin (n + 1)), X) →₀ R) :=
  LinearEquiv.ofLinearMap (reprHom R X n).hom (Finsupp.linearCombination R (simplexChain R))
    (Finsupp.lhom_ext fun σ r => by
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
      erw [reprHom_simplexChain]
      simp)
    (linearMap_ext fun σ => by
      simp only [LinearMap.comp_apply]
      erw [reprHom_simplexChain]
      simp)

theorem repr_simplexChain (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    repr R X n (simplexChain R σ) = Finsupp.single σ 1 :=
  reprHom_simplexChain σ

theorem repr_symm_single (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    (repr R X n).symm (Finsupp.single σ r) = r • simplexChain R σ := by
  change Finsupp.linearCombination R (simplexChain R) (Finsupp.single σ r) = _
  simp

/-- The face of the standard simplex opposite a vertex. -/
def face (i : Fin (n + 2)) : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

theorem d_simplexChain (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    ((singularChainsOver R X).d (n + 1) n).hom (simplexChain R σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain R (σ.comp (face i)) := by
  have h := congrArg (fun g => g.hom (1 : R))
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex_d (R := ModuleCat.of R R)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n + 1⦌)).symm σ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul] at h
  exact h

/-- The map of singular chain complexes induced by a continuous map. -/
def map (R : Type) [CommRing R] (f : C(X, Y)) :
    singularChainsOver R X ⟶ singularChainsOver R Y :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map (TopCat.ofHom f)

end Port.SingularChainsOver

end
