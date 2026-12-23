import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Involution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairExchangeTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitSplit

/-!
# Coherence of the gauges from exchanged units

The cancellation of two exchanges of pairs respects the gauges when the exchange of two inserted
units twice cancels as the syllepsis does: by naturality along inserted pairs only the empty list
is needed, where the exchange of two pairs twice cancels as a move of letters.

## Main results

* `respectsGauge_involution_nil`: the cancellation respects the gauges over the empty list.
* `gaugeCoherent_of_units`: the gauges are coherent.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} (c : unit ⟶ tensorObj (obj a) (obj b))

/-- The cancellation of two exchanges respects the gauges over the empty list. -/
theorem respectsGauge_involution_nil 
    (hu : IsCompatible (unitsSquare (M := M) (.comp (.swap () () []) (.swap () () [])))
      (unitsSquare (M := M) (.id [(), ()])) (Iso.refl _)
      ((SwapMove.involution () () []).eval fun _ => (unit : M))) :
    RespectsGauge c (p := .comp (.swap () () []) (.swap () () [])) (q := .id [(), ()])
      ((blockSwapInvolution a b []).eval obj) := by
  refine respectsGauge_of_isCompatible c (fun z => unitPassSplits (obj a) (obj b) z)
    (.involution () () []) _ hu ?_
  obtain ⟨n, hn⟩ := exists_isCompatible_pairExchange obj a b
  rw [show (blockSwapInvolution a b []).eval obj = n.eval obj from SwapMove.eval_eq obj _ _]
  let P := tensorObj (obj a) (obj b)
  have hN := swapHeadInvolution_natural (𝟙 P) (𝟙 P) (𝟙 (unit : M))
  have h := hN.comp hn
  rw [BicatSquare.id_comp, ← BicatSquare.comp_paste] at h
  let q : tensorHom (𝟙 P) (tensorHom (𝟙 P) (𝟙 (unit : M))) ≫
      tensorHom (𝟙 P) (associator (obj a) (obj b) unit).hom ≫
        (associator (obj a) (obj b) (tensorObj (obj a) (tensorObj (obj b) unit))).hom ≅
      pairsBracket obj a b [(), ()] :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft P _ _) _
  have h' := h.changeSides q q
  rw [BicatSquare.changeSides_id_same, ← BicatSquare.paste_changeSides q q q] at h'
  exact h'

/-- The gauges are coherent, when the exchange of two inserted units twice cancels. -/
theorem gaugeCoherent_of_units 
    (hu : IsCompatible (unitsSquare (M := M) (.comp (.swap () () []) (.swap () () [])))
      (unitsSquare (M := M) (.id [(), ()])) (Iso.refl _)
      ((SwapMove.involution () () []).eval fun _ => (unit : M))) :
    GaugeCoherent obj c :=
  gaugeCoherent_of_involution fun L => ⟨_, respectsGauge_blockSwapInvolution c
    (respectsGauge_involution_nil c hu) L⟩

end Canon.SymmetricMonoidalBicategoryData
