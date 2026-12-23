import Canon.Lemmas.InfinityCat.FiniteStages.Singles
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Values of a finitary functor at the members of a simplicial formal coproduct

For a finitary functor and a simplicial formal coproduct, the values at the single members map to
the value at the whole by a weak equivalence as soon as, for each chain of lengths, the chains of
finite stages with constant indices are weakly equivalent to all chains.

## Main results

* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_singleValuesι`
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite HigherCat CobordismProgram.Bisimplicial
  InfinityCat InfinityCat.FiniteStages

namespace SatakeTheory.AnimatedEquivalence

variable {C : Type v} [Category.{w} C] {G : FormalCoproduct.{u} C ⥤ Type u}
  {𝕏 : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} C}

/-- **A finitary functor on a simplicial formal coproduct** is determined up to weak equivalence by
its values at the members, if the chains of stages with constant indices give all chains. -/
theorem isWeakEquivalence_singleValuesι (hG : IsFinitary G)
    (h : ∀ {r : ℕ} (c : ComposableArrows Arity.{u} r), IsWeakEquivalence (diagColumnIncl G 𝕏 c)) :
    IsWeakEquivalence (singleValuesι G 𝕏) := by
  have stages : IsWeakEquivalence
      (diag.map (Functor.whiskerLeft 𝕏 (singlesι (stagesNerve G)))) := by
    refine isWeakEquivalence_diag_map_of_flip _ fun r => ?_
    refine (isWeakEquivalence_of_isIso (allChains G 𝕏 r)).of_comp_right ?_
    rw [← singleChains_incl]
    exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_sigmaMap _ fun c => h c)
  have hT := stages.comp (isWeakEquivalence_diag_map (Functor.whiskerLeft 𝕏 (totals G))
    fun n => hG.isWeakEquivalence_totals (𝕏.obj n))
  rw [← diag.map_comp, ← Functor.whiskerLeft_comp, ← singlesMap_ι, Functor.whiskerLeft_comp,
    diag.map_comp] at hT
  have hS : IsWeakEquivalence (diag.map (Functor.whiskerLeft 𝕏 (singlesMap (totals G)))) :=
    isWeakEquivalence_diag_map _ fun n => isWeakEquivalence_sigmaMap
      (fun σ : (𝕏.obj n).I => (totals G).app (single (𝕏.obj n) σ))
      fun σ => hG.isWeakEquivalence_totals _
  exact hS.of_comp_left hT

end SatakeTheory.AnimatedEquivalence
