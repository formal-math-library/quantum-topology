import Canon.Lemmas.PrTensor.Bimodule
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Relative tensor products and equivalences

A balanced functor is a relative tensor product as soon as its composite with an equivalence is one.
-/

noncomputable section

open CategoryTheory MonoidalCategory PrTensor

universe u

namespace StatementNotions.VectorProduct

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {Q Q' : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] [Category.{u} Q']
  [Preadditive Q'] [Linear k Q']

/-- A balanced functor is a relative tensor product if its composite with an equivalence is. -/
theorem isRelativeDeligneKellyProduct_of_postcomp {B : TensorCat.BalancedFunctor k C M N Q}
    (hB : IsCocontinuousBilinear k B.functor) (e : Q ≌ Q')
    (he : IsCocontinuousLinear k e.functor)
    (h : IsRelativeDeligneKellyProduct k (B.postcomp e.functor he.isRightExactLinear)) :
    IsRelativeDeligneKellyProduct k B := by
  have := h.isLocallyPresentable
  refine ⟨e.symm.isLocallyPresentable, hB, fun L _ _ _ _ => ?_⟩
  have := he.1
  have := he.2.1
  have he' : IsCocontinuousLinear k e.inverse := ⟨inferInstance, inferInstance, inferInstance⟩
  let E : (cocontinuousLinear k Q' L).FullSubcategory ⥤
      (cocontinuousLinear k Q L).FullSubcategory :=
    ObjectProperty.lift _
      ((cocontinuousLinear k Q' L).ι ⋙ (Functor.whiskeringLeft Q Q' L).obj e.functor)
      fun G => he.comp k G.property
  have i : E ⋙ (cocontinuousLinear k Q L).ι ≅
    (cocontinuousLinear k Q' L).ι ⋙ (Functor.whiskeringLeft Q Q' L).obj e.functor := Iso.refl _
  have := Functor.Full.of_comp_faithful_iso i
  have := Functor.Faithful.of_comp_iso i
  have : E.EssSurj := ⟨fun G => ⟨⟨e.inverse ⋙ G.obj, he'.comp k G.property⟩,
    ⟨ObjectProperty.isoMk _ (e.funInvIdAssoc G.obj)⟩⟩⟩
  have : E.IsEquivalence := { }
  have : (E ⋙ postcompBalanced k L B hB).IsEquivalence := h.isEquivalence L
  exact Functor.isEquivalence_of_comp_left E _

end StatementNotions.VectorProduct
