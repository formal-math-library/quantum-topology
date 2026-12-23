import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairMiddle

/-!
# Commuting componentwise translations

For centred bimodules `M : C₁ ⟶ D₁` and `N : C₂ ⟶ D₂`, componentwise translations of balanced
pairs by pairs in the sources and by pairs in the targets commute, by the middle isomorphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

namespace CenteredBimodule

open BalancedPair BalancedPair.ComponentwiseData

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃}
  (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)
  [∀ c : A₂.carrier, (MonoidalRightAction.actionRight M.carrier c).Additive]
  [∀ c : A₂.carrier, (MonoidalRightAction.actionRight M.carrier c).Linear k]
  [∀ c : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Additive]
  [∀ c : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier c).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]

/-- Componentwise translations by a pair in the sources and by one in the targets commute, by the
middle isomorphisms. -/
noncomputable def pairComm (p : C₁.carrier × C₂.carrier) (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) : act q (act p y) ≅ act p (act q y) :=
  pairIso (BimoduleCategory.middle k p.1 y.fst q.unmop.1)
    (BimoduleCategory.middle k p.2 y.snd q.unmop.2)

/-- The commutation is natural in the pair. -/
theorem pairComm_natural (p : C₁.carrier × C₂.carrier) (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ)
    {y z : BalancedPair k A₂.carrier M.carrier N.carrier} (f : y ⟶ z) :
    (targetPairData M N).map q ((sourcePairData M N).map p f) ≫ pairCommHom M N p q z =
      pairCommHom M N p q y ≫ (sourcePairData M N).map p ((targetPairData M N).map q f) :=
  map_map_comm (sourcePairData M N) (targetPairData M N) p q
    (fun m ↦ BimoduleCategory.middle k p.1 m q.unmop.1)
    (fun n ↦ BimoduleCategory.middle k p.2 n q.unmop.2)
    (fun g ↦ BimoduleCategory.middle_naturality p.1 g q.unmop.1)
    (fun g ↦ BimoduleCategory.middle_naturality p.2 g q.unmop.2)
    (fun m c ↦ sourcePairData_targetPairData_fst M N p q m c)
    (fun c n ↦ sourcePairData_targetPairData_snd M N p q c n) f

end CenteredBimodule

end Canon
