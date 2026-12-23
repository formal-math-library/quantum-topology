import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Stable.FunctorCofibres

/-!
# Reduced functors and their values

A functor between ∞-categories is `n`-reduced when its `(n - 1)`-excisive approximation is a final
object of the ∞-category of functors.  When the target has a final object, a functor is final among
the functors exactly when each of its values is final, so reducedness can be read off the values of
the approximation.

## Main results

* `SSet.isHomTerminal_ihom_iff`: final functors have final values.
* `SSet.isNReduced_iff_forall_isHomTerminal`: reduced functors through the values of their
  approximations.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace SSet

variable {K X : SSet.{u}} [Quasicategory X]

/-- In a quasicategory with a final object a functor is final among the functors exactly when its
values are final objects. -/
theorem isHomTerminal_ihom_iff {t : X _⦋0⦌} (ht : IsHomTerminal X t)
    (v : ((ihom K).obj X) _⦋0⦌) :
    IsHomTerminal ((ihom K).obj X) v ↔ ∀ k, IsHomTerminal X ((homOfVertex v).app (op ⦋0⦌) k) := by
  refine ⟨fun hv k ↦ ?_, fun hv ↦ isHomTerminal_of_evalAt fun k ↦
    (evalAt_app_eq_homOfVertex_app v k).symm ▸ hv k⟩
  have hw : IsHomTerminal ((ihom K).obj X) (diagramVertex (const t : K ⟶ X)) :=
    isHomTerminal_of_evalAt fun k ↦ by
      rw [evalAt_app_diagramVertex, InitialVertex.const_app_zero]
      exact ht
  rw [← isStronglyFinal_iff_isHomTerminal] at hv hw
  obtain ⟨e⟩ := hv.nonempty_edge (diagramVertex (const t))
  have hi := (hw.isInvertibleEdge hv e).map (evalAt X k)
  rw [← evalAt_app_eq_homOfVertex_app, ← isStronglyFinal_iff_isHomTerminal]
  refine isStronglyFinal_of_isInvertibleEdge ?_ hi
  rw [isStronglyFinal_iff_isHomTerminal, evalAt_app_diagramVertex, InitialVertex.const_app_zero]
  exact ht

/-- For a quasicategory `X` with a final object, a functor `F` to `X` is `n`-reduced exactly when
its `(n - 1)`-excisive approximation takes every object to a final object. -/
theorem isNReduced_iff_forall_isHomTerminal {t : X _⦋0⦌} (ht : IsHomTerminal X t) (n : ℕ+)
    (F : K ⟶ X) :
    IsNReduced n F ↔ ∃ c : (coconeSpace (yonedaEquiv.symm (diagramVertex F))) _⦋0⦌,
      IsExcisiveApproximation (n - 1 : ℕ) c ∧
        ∀ k, IsHomTerminal X ((homOfVertex (coconeApex c)).app (op ⦋0⦌) k) :=
  exists_congr fun _ ↦ and_congr_right' (isHomTerminal_ihom_iff ht _)

end SSet
