/-
Twisted homology of a simply connected space is singular homology with coefficients; the
spheres of dimension at least two.
-/
import Canon.Lemmas.TwistedAlexander.TrivialGroup
import Canon.Lemmas.TwistedAlexander.LiftedChains
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Twisted homology of simply connected spaces

For a pointed space `(X, x₀)` and a representation `A` of its fundamental group over a
commutative ring `k`, the homology of `X` twisted by `A` is the homology of the complex
`(universalCoverChains k X x₀).coinvariantsTensorObj A`, built from the lifted singular
simplices of `Canon.Lemmas.TwistedAlexander.LiftedChains`.

When `X` is simply connected, a singular simplex has exactly one lift, the fundamental group is
trivial, and the twisted complex is Mathlib's singular chain complex of `X` with coefficients in
the module of `A` (`AlgebraicTopology.twistedChainsIsoSingularChains`).  Hence the twisted
homology of the sphere `S^d`, `d ≥ 2`, is the module of `A` in degree `d` and vanishes in the
degrees other than `0` and `d`
(`AlgebraicTopology.nonempty_twistedHomology_sphere_linearEquiv`,
`AlgebraicTopology.subsingleton_twistedHomology_sphere`).

These values tell the twisted homology of a space from the homology of its fundamental group:
the group of `S^2` is trivial and has no homology in degree `2`, while the twisted homology of
`S^2` in degree `2` is the coefficient module.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- The map from the lifted singular simplices of `(X, x₀)` to the singular simplices of `X`
that forgets the path class. -/
def liftedSimplicesProj :
    Rep.underlyingSSet (liftedSimplicesAction X x₀) ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app n := ↾(fun s : LiftedSimplex X x₀ n => s.simplex)
  naturality _ _ _ := rfl

/-- In a simply connected space every singular simplex has exactly one lift. -/
theorem bijective_liftedSimplex_simplex [SimplyConnectedSpace X] (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun s : LiftedSimplex X x₀ n => s.simplex) := by
  constructor
  · intro s t h
    exact LiftedSimplex.ext' h (Subsingleton.elim _ _)
  · intro σ
    exact ⟨⟨σ, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩, rfl⟩

/-- For a simply connected space, forgetting the path classes is an isomorphism from the lifted
singular simplices to the singular simplices. -/
theorem isIso_liftedSimplicesProj [SimplyConnectedSpace X] : IsIso (liftedSimplicesProj x₀) := by
  have : ∀ n, IsIso ((liftedSimplicesProj x₀).app n) := fun n =>
    (isIso_iff_bijective _).2 (bijective_liftedSimplex_simplex x₀ n)
  exact NatIso.isIso_of_isIso_app _

variable (k : Type u) [CommRing k]

/-- For a simply connected space `X`, the chain complex of `X` twisted by a representation `A`
of its (trivial) fundamental group is the singular chain complex of `X` with coefficients in the
module of `A`. -/
noncomputable def twistedChainsIsoSingularChains [SimplyConnectedSpace X]
    (A : Rep.{u} k (FundamentalGroup X x₀)) :
    (universalCoverChains k X x₀).coinvariantsTensorObj A ≅
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k A.V)).obj
        (TopCat.of X) :=
  haveI := isIso_liftedSimplicesProj x₀
  (Rep.chainComplexIsoTwistedChains A (liftedSimplicesAction X x₀)).symm ≪≫
    ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k A.V)).mapIso
      (asIso (liftedSimplicesProj x₀))

/-- For a simply connected space `X`, the homology of `X` twisted by a representation `A` of its
fundamental group is the singular homology of `X` with coefficients in the module of `A`. -/
noncomputable def twistedHomologyIsoSingularHomology [SimplyConnectedSpace X]
    (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) :
    ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k A.V)).obj (TopCat.of X) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (twistedChainsIsoSingularChains x₀ k A)

end AlgebraicTopology

namespace AlgebraicTopology

variable (k : Type) [CommRing k] {d : ℕ}

/-- **Twisted homology of spheres.**  For `d ≥ 2` the homology of the sphere `S^d` in degree `d`,
twisted by a representation `A` of its fundamental group, is the module of `A`. -/
theorem nonempty_twistedHomology_sphere_linearEquiv (hd : 2 ≤ d)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (A : Rep.{0} k (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀)) :
    Nonempty ((((universalCoverChains k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      x₀).coinvariantsTensorObj A).homology d) ≃ₗ[k] A.V) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hd
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of k A.V) (d := d)
    (by omega)
  exact ⟨(twistedHomologyIsoSingularHomology x₀ k A d).toLinearEquiv.trans e⟩

/-- **Twisted homology of spheres.**  For `d ≥ 2` the homology of the sphere `S^d`, twisted by a
representation of its fundamental group, vanishes in every degree other than `0` and `d`. -/
theorem subsingleton_twistedHomology_sphere (hd : 2 ≤ d) {n : ℕ} (hn : n ≠ 0) (hnd : n ≠ d)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (A : Rep.{0} k (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀)) :
    Subsingleton (((universalCoverChains k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      x₀).coinvariantsTensorObj A).homology n) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hd
  have h := subsingleton_singularHomology_sphere (M := ModuleCat.of k A.V) (d := d) hn hnd
  exact (twistedHomologyIsoSingularHomology x₀ k A n).toLinearEquiv.toEquiv.subsingleton

end AlgebraicTopology
