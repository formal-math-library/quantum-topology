/-
Integral cocycles of maps to the circle and their cup products on a cycle.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.BordismPresentation.Signature.Model.CircleClass
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.SingularCohomology.IntegralClasses

/-!
# Integral cocycles of maps to the circle

A map to the circle has an integral cocycle, pulled back from the torus.  The value on a cycle of
the cup product of two such cocycles is the value of the cup form on their real classes.

## Main results

* `Surface.CurveIntersection.exists_cupForm`: the real cup form of a cycle.
* `Surface.CurveIntersection.cupForm_circleClass`: its value on the classes of two maps.
-/

open AlgebraicTopology BordismPresentation.SignatureLayer Manifold

noncomputable section

namespace Surface.CurveIntersection

variable {X : Type} [TopologicalSpace X]

/-- The integral cocycle of a map to the circle, pulled back from the first factor of the torus. -/
def circleCocycle (f : C(X, UnitAddCircle)) : singularCocyclesB ℤ X ℤ 1 :=
  singularCocycleMap ℤ ℤ 1 (f.prodMk (ContinuousMap.const X (0 : UnitAddCircle)))
    (TorusCup.windCocycleOne ℤ)

/-- The real class of the integral cocycle. -/
theorem intClassMap_circleCocycle (f : C(X, UnitAddCircle)) :
    intClassMap X 1 (Submodule.Quotient.mk (circleCocycle f)) = circleClass f :=
  rfl

/-- A cycle gives a form on real cohomology by its values on cup products. -/
theorem exists_cupForm {σ : singularChain X 2} (hσ : singularChainBoundary X 2 σ = 0) :
    ∃ B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1), ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ := by
  have hzero : ∀ θ ∈ singularCoboundariesB ℝ X ℝ (1 + 1), Finsupp.linearCombination ℤ θ σ = 0 := by
    intro θ hθ
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
    rw [linearCombination_singularCoboundary_eq, hσ, map_zero]
  let P : singularCocyclesB ℝ X ℝ 1 →ₗ[ℝ] singularCocyclesB ℝ X ℝ 1 →ₗ[ℝ] ℝ :=
    ((cochainCup (S := TopCat.toSSet.obj (TopCat.of X)) (LinearMap.mul ℝ ℝ) 1 1).compr₂
      (Manifold.IntersectionForm.chainEval σ)).domRestrict₁₂ _ _
  exact ⟨P.liftQ₂ _ _ (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℝ ℝ) hφ ψ.2)))
    (fun φ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      hzero _ (cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℝ ℝ) ψ.2 hφ))),
    fun φ ψ => rfl⟩

/-- The value of the cup form on the classes of two maps to the circle is that of the cup product
of their integral cocycles. -/
theorem cupForm_circleClass {σ : singularChain X 2}
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    (a q : C(X, UnitAddCircle)) :
    B (circleClass a) (circleClass q) = (Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ ℤ) 1 1 (circleCocycle a).1 (circleCocycle q).1) σ : ℤ) := by
  rw [← intClassMap_circleCocycle, ← intClassMap_circleCocycle, intClassMap_mk, intClassMap_mk, hB,
    ← linearCombination_intCochain]
  exact congrArg (fun θ => Finsupp.linearCombination ℤ θ σ)
    (cochainCup_intCochain (circleCocycle a).1 (circleCocycle q).1)

end Surface.CurveIntersection

end
