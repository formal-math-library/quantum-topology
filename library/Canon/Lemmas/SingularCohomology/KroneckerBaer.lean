/-
Homomorphisms on homology with values in an injective module.
-/
import Canon.Lemmas.SingularCohomology.RealFinite

/-!
# Pairings with values in an injective module

If `A` is an injective module, for instance a divisible group over `ℤ`, every homomorphism from the
`n`-th singular homology of a space to `A` is the pairing with a cohomology class: read on the
cycles, it extends to all chains.

## Main result

* `singularCohomologyB.kronecker_surjective_of_baer`
-/

universe u v

open CategoryTheory AlgebraicTopology

/-- **Pairings with values in an injective module**: every linear map from the homology of a space
to an injective module is the evaluation of a cocycle. -/
theorem singularCohomologyB.kronecker_surjective_of_baer {R : Type} [CommRing R] {A : Type v}
    [AddCommGroup A] [Module R A] (hA : Module.Baer R A) (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective (singularCohomologyB.kronecker R X A n) := by
  intro f
  let C := ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)
  have hinj : Function.Injective (C.iCycles n).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  obtain ⟨r, hr⟩ := hA.exists_comp_eq (C.iCycles n).hom (f.comp (C.homologyπ n).hom)
    (by rw [LinearMap.ker_eq_bot.2 hinj]; exact bot_le)
  have hr' : ∀ z, r ((C.iCycles n).hom z) = f ((C.homologyπ n).hom z) := LinearMap.congr_fun hr
  obtain ⟨φ, hφL⟩ := (singularChainEval_bijective (X := X) (A := A) R n).2 r
  have hφ : φ ∈ singularCocyclesB R X A n := by
    rw [mem_singularCocycles_iff]
    apply (singularChainEval_bijective R (n + 1)).1
    rw [map_zero]
    refine LinearMap.ext fun c => ?_
    have h1 : (C.d (n + 1) n).hom c = (C.iCycles n).hom ((C.toCycles (n + 1) n).hom c) := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
    have h3 : (C.homologyπ n).hom ((C.toCycles (n + 1) n).hom c) = 0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.toCycles_comp_homologyπ]
      rfl
    rw [← singularChainEval_d, hφL, LinearMap.zero_apply]
    exact (congrArg r h1).trans ((hr' _).trans ((congrArg f h3).trans (map_zero f)))
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat C n h
  rw [singularCohomologyB.kronecker_mk_homologyπ]
  change singularChainEval R n φ _ = _
  rw [hφL]
  exact hr' z
