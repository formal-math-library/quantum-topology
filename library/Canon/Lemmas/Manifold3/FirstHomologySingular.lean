/-
First homology and cohomology through the fundamental group are the singular ones.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.AlexanderNorm
import Canon.Manifold3.IntegralFirstCohomology
import Canon.Manifold3.RealCoefficients

/-!
# First homology and cohomology of a path-connected space

The groups `H₁(X; ℝ)`, `H¹(X; ℝ)`, `H¹(X; ℤ)` and `H₁(X; ℤ)` modulo torsion of a path-connected
space, written by means of its fundamental group, are the singular ones (Hurewicz).

## Main results

* `Manifold3.exists_linearEquiv_realFirstCohomology`: `H¹(X; ℝ)`.
* `Manifold3.exists_addEquiv_integralFirstCohomology`: `H¹(X; ℤ)`.
* `Manifold3.exists_linearEquiv_realFirstHomology`: `H₁(X; ℝ)`.
* `Manifold3.exists_addEquiv_freeFirstHomology`: `H₁(X; ℤ)` modulo torsion.
-/

open AlgebraicTopology CategoryTheory TensorProduct

universe u

namespace Manifold3

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

/-- **Real first cohomology is singular cohomology**: for a path-connected space `H¹(X; ℝ)` is the
space of homomorphisms from the fundamental group, a class taking on a loop the value of its
cocycles on the loop. -/
theorem exists_linearEquiv_realFirstCohomology (x₀ : X) :
    ∃ e : singularCohomologyB ℝ X ℝ 1 ≃ₗ[ℝ] RealFirstCohomology X x₀,
      ∀ (φ : singularCocyclesB ℝ X ℝ 1) (γ : Path x₀ x₀),
        e (Submodule.Quotient.mk φ)
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        (φ : singularCochain X ℝ 1) (SingularSimplex.ofPath γ) :=
  ⟨singularCohomologyOneEquivHom ℝ X ℝ x₀, singularCohomologyOneEquivHom_mk x₀⟩

/-- **Integral first cohomology is singular cohomology**: for a path-connected space `H¹(X; ℤ)` is
the group of homomorphisms from the fundamental group to `ℤ`, a class taking on a loop the value of
its cocycles on the loop. -/
theorem exists_addEquiv_integralFirstCohomology (x₀ : X) :
    ∃ e : singularCohomologyB ℤ X ℤ 1 ≃+ Additive (IntegralFirstCohomology X x₀),
      ∀ (φ : singularCocyclesB ℤ X ℤ 1) (γ : Path x₀ x₀),
        ((e (Submodule.Quotient.mk φ)).toMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd =
        (φ : singularCochain X ℤ 1) (SingularSimplex.ofPath γ) :=
  ⟨(singularCohomologyOneEquivHom ℤ X ℤ x₀).toAddEquiv.trans
    { toFun := fun f => Additive.ofMul (AddMonoidHom.toMultiplicativeRight f)
      invFun := fun f => AddMonoidHom.toMultiplicativeRight.symm f.toMul
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }, singularCohomologyOneEquivHom_mk x₀⟩

/-- **Real first homology is singular homology**: for a path-connected space `H₁(X; ℝ)` is the
abelianised fundamental group tensored with `ℝ`, a loop going to its homology class. -/
theorem exists_linearEquiv_realFirstHomology (x₀ : X) :
    ∃ e : RealFirstHomology X x₀ ≃ₗ[ℝ] (singularHomologyB ℝ 1).obj (TopCat.of X),
      ∀ p : FundamentalGroup X x₀, e (1 ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of p)) =
        Hurewicz.loopClass (A₀ := ModuleCat.of ℝ (ULift.{u} ℝ)) ULift.moduleEquiv x₀
          (Additive.ofMul p) :=
  ⟨Hurewicz.hurewiczLinearEquiv (A₀ := ModuleCat.of ℝ (ULift.{u} ℝ)) ULift.moduleEquiv x₀,
    fun p => (Hurewicz.hurewiczLinearEquiv_tmul (A₀ := ModuleCat.of ℝ (ULift.{u} ℝ))
      ULift.moduleEquiv x₀ 1 p).trans (one_smul ℝ _)⟩

/-- **First homology modulo torsion is that of singular homology**: for a path-connected space it is
the quotient of `H₁(X; ℤ)` by its elements of finite order, a loop going to its homology class. -/
theorem exists_addEquiv_freeFirstHomology (x₀ : X) :
    ∃ e : FreeFirstHomology X x₀ ≃+ (singularHomologyB ℤ 1).obj (TopCat.of X) ⧸
        AddCommGroup.torsion ((singularHomologyB ℤ 1).obj (TopCat.of X)),
      ∀ p : FundamentalGroup X x₀,
        e (QuotientAddGroup.mk (Additive.ofMul (Abelianization.of p))) = QuotientAddGroup.mk
          (Hurewicz.loopClass (ULift.moduleEquiv : ModuleCat.of ℤ (ULift.{u} ℤ) ≃ₗ[ℤ] ℤ) x₀
            (Additive.ofMul p)) := by
  let e := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x₀
  exact ⟨QuotientAddGroup.congr _ _ e e.map_torsion, fun p => congrArg _
    (Hurewicz.hurewiczAddEquiv_apply (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x₀ p)⟩

end Manifold3
