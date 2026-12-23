/-
Two steps of a comb of pants and the four-pointed sphere in the middle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxSteps
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairAssociativity

/-!
# Two steps of a comb of pants

When two pants after a comb collapse as a four-pointed sphere after the comb followed by the two
pants of its middle, the iterated components of the two orders agree.

## Main results

* `FarTopology.ConformalBlocks.pairComponent_assoc_boxSteps`: the two iterated components.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {β : Λ}

/-- **Two steps of a comb are a four-pointed sphere cut in the middle.** -/
theorem pairComponent_assoc_boxSteps (V : BordismB.ModularFunctor Λ) {m : ℕ} {c₁ : BlockMap m 2}
    {G₁ : BlockGlueing m 2 c₁} (h₁ : IsBlockNumbered G₁) {c₂ : BlockMap (m + 1) 2}
    {G₂ : BlockGlueing (m + 1) 2 c₂} (h₂ : IsBlockNumbered G₂) {cQ : BlockMap m 3}
    {Q : BlockGlueing m 3 cQ} (hQ : IsBlockNumbered Q) {c : BlockMap 2 2}
    {G : BlockGlueing 2 2 c} (hG : IsBlockNumbered G)
    (hcomm : ∀ y : (standardSphere (m + 3)).surface.carrier,
      y ∉ Set.range G₂.seam → y ∉ Set.range Q.seam →
        Equiv.sumAssoc _ _ _ (Sum.map G₁.collapse id (G₂.collapse y)) =
          Sum.map id G.collapse (Q.collapse y))
    (x x' z : Λ) (v : V.obj (boxComb β (m + 2) z)) :
    TensorProduct.assoc ℂ _ _ _ ((pairComponent V (isPairLabelling_step h₁ x x')).rTensor _
        (pairComponent V (isPairLabelling_step h₂ x' z) v)) =
      (pairComponent V (isPairLabelling_middle hG (LabelSet.dual x) x' z)).lTensor _
        (pairComponent V (isPairLabelling_quad hQ x z) v) := by
  have : Subsingleton (singularCohomologyB ℤ
      (boxComb β m x).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have : Subsingleton (singularCohomologyB ℤ
      (boxQuad β (LabelSet.dual x) z).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have e₁ : (Fin.natAdd m (1 : Fin 2) : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext rfl
  exact pairComponent_assoc_of_collapse (isPairLabelling_step h₁ x x')
    (isPairLabelling_middle hG (LabelSet.dual x) x' z) (isPairLabelling_quad hQ x z)
    (isPairLabelling_step h₂ x' z) (e₁ ▸ h₁.2 1) (hG.1 0) hcomm V v

end FarTopology.ConformalBlocks

end
