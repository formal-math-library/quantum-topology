/-
The Kronecker pairing with the Hurewicz class of a loop.
-/
import Canon.Lemmas.SingularCohomology.LoopKronecker
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The Kronecker pairing with the Hurewicz class of a loop

* `AlgebraicTopology.singularCohomologyB.kronecker_loopClass`: for a path-connected space the
  pairing of a first cohomology class with the Hurewicz class of a loop is the value of the
  homomorphism of the class on the loop.
-/

universe u v w

open CategoryTheory Simplicial

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {X : Type u} [TopologicalSpace X]

/-- The pairing of the class of a cocycle with the Hurewicz class of a loop is the value of the
cocycle on the simplex of the loop. -/
theorem singularCohomologyB.kronecker_mk_loopClass {x : X} (φ : singularCocyclesB R X A 1)
    (γ : Path x x) :
    singularCohomologyB.kronecker R X A 1 (Submodule.Quotient.mk φ)
        (Hurewicz.loopClass (A₀ := ModuleCat.of R (ULift.{u} R)) ULift.moduleEquiv x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) := by
  obtain ⟨z, hz, hk⟩ := singularCohomologyB.kronecker_mk_ofPath R φ γ
  rw [← hk]
  refine congrArg (singularCohomologyB.kronecker R X A 1 (Submodule.Quotient.mk φ)) ?_
  have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hι
  refine (Hurewicz.homologyι_loopClass_mk (R := R) (A₀ := ModuleCat.of R (ULift.{u} R))
    (ULift.moduleEquiv : ULift.{u} R ≃ₗ[R] R) γ).trans ?_
  have e2 := (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homology_π_ι 1
  have e3 := congrArg (fun f => f.hom z) e2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
  rw [e3, hz]
  have hγ : Hurewicz.pathSimplex γ = SingularSimplex.ofPath γ := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.toMap_ofPath]
    rfl
  rw [hγ]
  rfl

/-- The pairing of a class with the Hurewicz class of a loop is the value of the homomorphism of
the class on the loop. -/
theorem singularCohomologyB.kronecker_loopClass [PathConnectedSpace X] (x : X)
    (α : singularCohomologyB R X A 1) (p : FundamentalGroup X x) :
    singularCohomologyB.kronecker R X A 1 α
        (Hurewicz.loopClass (A₀ := ModuleCat.of R (ULift.{u} R)) ULift.moduleEquiv x
          (Additive.ofMul p)) =
      singularCohomologyOneEquivHom R X A x α (Additive.ofMul p) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq α
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath p)
  have hp : p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    change p = FundamentalGroup.fromPath (Quotient.mk _ γ)
    rw [hγ]
  rw [hp, singularCohomologyB.kronecker_mk_loopClass, singularCohomologyOneEquivHom_mk]

end AlgebraicTopology
