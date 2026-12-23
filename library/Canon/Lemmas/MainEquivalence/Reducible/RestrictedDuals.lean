import Canon.Lemmas.MainEquivalence.Kernels.OppositeFunctors
import Canon.Lemmas.MainEquivalence.Reducible.DualValues

/-!
# Dual values at the images of a functor

Let the values of two functors be dual.  Then so are their values at the images of a monoidal
functor.

## Main definition

* `SatakeTheory.MainEquivalence.DualPairing.precomp`
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

attribute [local instance] Functor.monoidalOp

variable {𝒰 𝒱 𝒮 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒮] [MonoidalCategory 𝒮] [BraidedCategory 𝒮]

/-- **Dual values** at the images of a monoidal functor. -/
def DualPairing.precomp {V : 𝒱 ⥤ 𝒮} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal]
    (h : DualPairing V V') (N : 𝒰 ⥤ 𝒱) [N.Monoidal] : DualPairing (N ⋙ V) (N.op ⋙ V') where
  exact U := h.exact (N.obj U)
  map_evaluation f := h.map_evaluation (N.map f)
  μ_evaluation U W := by
    have h₁ := h.map_evaluation (μ N U W)
    have h₂ : μ N.op (op U) (op W) = (δ N U W).op := rfl
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, h₂, ← h.μ_evaluation,
      ← tensorHom_comp_tensorHom, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (· ≫ _) (tensorHom_def' _ _)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) h₁).trans ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    have h₃ : V'.map (δ N U W).op ≫ V'.map (μ N U W).op = 𝟙 _ := by
      rw [← V'.map_comp, ← op_comp, Functor.Monoidal.μ_δ, op_id, V'.map_id]
    exact (congrArg (fun f => _ ◁ f ≫ _) h₃).trans (by simp)

end SatakeTheory.MainEquivalence

end
