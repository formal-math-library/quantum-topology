import Canon.Lemmas.MainEquivalence.Reducible.DualValues

/-!
# Dual values of isomorphic functors

## Main definition

* `SatakeTheory.MainEquivalence.DualPairing.ofIso`: dual values of an isomorphic functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒱 𝒮 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒮] [MonoidalCategory 𝒮]
  [BraidedCategory 𝒮] {V W : 𝒱 ⥤ 𝒮} [V.Monoidal] [W.Monoidal] {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal]

/-- If `V` and `V'` have dual values, then so do `W` and `V'` for a functor `W` that is isomorphic
to `V`. -/
def DualPairing.ofIso (h : DualPairing V V') (i : V ≅ W) [NatTrans.IsMonoidal i.hom] :
    DualPairing W V' where
  exact U := let _ := h.exact U; exactPairingCongrRight (i.symm.app U)
  map_evaluation {U U'} f := by
    change W.map f ▷ _ ≫ i.inv.app U' ▷ _ ≫ (h.exact U').evaluation' =
      W.obj U ◁ V'.map f.op ≫ i.inv.app U ▷ _ ≫ (h.exact U).evaluation'
    rw [← comp_whiskerRight_assoc, i.inv.naturality, comp_whiskerRight_assoc, h.map_evaluation,
      whisker_exchange_assoc]
  μ_evaluation U U' := by
    change (μ W U U' ⊗ₘ μ V' (op U) (op U')) ≫ i.inv.app (U ⊗ U') ▷ _ ≫
        (h.exact (U ⊗ U')).evaluation' =
      mulPairing (i.inv.app U ▷ _ ≫ (h.exact U).evaluation')
        (i.inv.app U' ▷ _ ≫ (h.exact U').evaluation')
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      NatTrans.IsMonoidal.tensor, ← Category.id_comp (μ V' (op U) (op U')),
      ← tensorHom_comp_tensorHom_assoc, h.μ_evaluation, ← id_tensorHom_id]
    exact tensorHom_mulPairing (by rw [tensorHom_id]) (by rw [tensorHom_id])

end SatakeTheory.MainEquivalence

end
