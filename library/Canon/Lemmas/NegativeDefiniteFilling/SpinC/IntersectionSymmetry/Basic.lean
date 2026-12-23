/-
Intersection numbers change their signs with the order of the curves.
-/
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple

/-!
# Intersection numbers change their signs with the order of the curves

## Main results

* `FloerAnalysis.algebraicIntersection_swap`: Intersection numbers change their signs with the order
  of the curves.
-/

noncomputable section

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b c : Fin d → Circle → S}

/-- Intersection numbers change their signs with the order of the curves. -/
theorem algebraicIntersection_swap (γ γ' : Circle → S) :
    algebraicIntersection γ' γ = -algebraicIntersection γ γ' := by
  unfold algebraicIntersection
  simp only [← finsum_neg_distrib]
  exact finsum_mem_eq_of_bijOn Prod.swap ⟨fun p hp => Eq.symm hp, Prod.swap_injective.injOn,
    fun p hp => ⟨p.swap, Eq.symm hp, Prod.swap_swap p⟩⟩ fun p _ =>
      Reflection.crossingSign_swap γ γ' p.2 p.1

end FloerAnalysis

end
