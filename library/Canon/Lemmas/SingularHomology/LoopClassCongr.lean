/-
The class of a loop along a homeomorphism between spaces of two universes.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Manifold3.SurgeryTransfer.Basic
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# Classes of loops along homeomorphisms between universes

The isomorphism of homology of a homeomorphism between spaces of two universes sends the class
of a loop to the class of its image.

## Main results

* `AlgebraicTopology.singularHomologyCongr_loopClass`: the class of a loop.
* `AlgebraicTopology.singularHomologyCongr_map_circleGenerator`: the class of a closed curve.
-/

universe u u'

open CategoryTheory AlgebraicTopology SingularHomology

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type u'} [TopologicalSpace Y]

/-- **The class of a loop along a homeomorphism.** -/
theorem singularHomologyCongr_loopClass (e : X ≃ₜ Y) {x : X} (γ : Path x x) :
    singularHomologyCongr ℤ e 1
        (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u'} ℤ ≃ₗ[ℤ] ℤ) (e x)
        (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map e.continuous)))) := by
  let τ : C(stdSimplex ℝ (Fin 2), X) := γ.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  obtain ⟨z, hz, hπ⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex τ γ fun t => by simp [τ]
  obtain ⟨z', hz', hπ'⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex
    ((e : C(X, Y)).comp τ) (γ.map e.continuous) fun t => by simp [τ]
  rw [← hπ, ← hπ']
  exact singularHomologyCongr_homologyπ e 1 z z'
    (by rw [hz', hz, singularChainCongr_simplexChain])

/-- **The class of a closed curve along a homeomorphism.** -/
theorem singularHomologyCongr_map_circleGenerator {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y)
    (γ : C(Circle, X)) :
    singularHomologyCongr ℤ e 1 (integralH1.map γ integralH1.circleGenerator) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u'} ℤ ≃ₗ[ℤ] ℤ) _
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (FundamentalGroup.circleLoop ((e : C(X, Y)).comp γ))))) := by
  rw [integralH1.map_circleGenerator]
  refine (singularHomologyCongr_loopClass e (FundamentalGroup.circleLoop γ)).trans ?_
  have key : ∀ {a b : Y} (p : Path a a) (q : Path b b), (∀ t, p t = q t) →
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u'} ℤ)) ULift.moduleEquiv a
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
        Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u'} ℤ)) ULift.moduleEquiv b
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) := by
    intro a b p q h
    obtain rfl : a = b := p.source.symm.trans ((h 0).trans q.source)
    rw [Path.ext (funext h)]
  exact key _ _ fun _ => rfl

end AlgebraicTopology
