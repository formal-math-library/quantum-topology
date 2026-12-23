import Canon.Lemmas.Links3.Proofs.QuantumGroup.SeriesOperators
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.CartanBraiding
import Canon.Published3.QuantumGroup.BicharacterBraiding

/-!
# The braiding of weight representations of a torus

Without simple roots the weight representations of the proofs are braided by a bicharacter `κ` of
the lattice of weights: the braiding is the flip after the Cartan factor, which multiplies the
tensors of the weights `μ` and `ν` by `κ μ ν`.  This is the official braiding of graded modules.

## Main results

* `Published3.Links.BicharacterBraiding.cartanSwap_eq`: the flip after the Cartan factor.
* `Published3.Links.BicharacterBraiding.cartanIso_eq`: the isomorphism `V ⊗ W ≅ W ⊗ V`.
* `Published3.Links.BicharacterBraiding.cartanBraided_eq`: the braiding.
-/

universe u v w

open CategoryTheory Published3.QuantumGroup Published3.Links.WeightRep

noncomputable section

namespace Published3.Links.BicharacterBraiding

variable {I : Type w} {D : Canon.CartanDatum I} {X : Type v} [AddCommGroup X]
  {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ} (κ : X → X → Sˣ)

/-- **The flip after the Cartan factor** is the flip after the official operator of the function `κ`
of two weights. -/
theorem cartanSwap_eq [DecidableEq X] (V W : Canon.WeightRepresentation R q) :
    Canon.WeightRepresentation.cartanSwap κ V W =
      (TensorProduct.comm S V.space W.space).toLinearMap ∘ₗ
        weightOperator (SeriesOperators.isInternal_weightSpace V)
          (SeriesOperators.isInternal_weightSpace W) fun μ ν => (κ μ ν : S) :=
  V.ext_tensor W fun _ _ v hv w hw => by
    rw [Canon.WeightRepresentation.cartanSwap_tmul κ V W hv hw, LinearMap.comp_apply,
      SeriesOperators.weightOperator_tmul _ _ _ ⟨v, hv⟩ ⟨w, hw⟩, map_smul]
    rfl

/-- The flip after the Cartan factor is the official flip multiplied by the function `κ`. -/
theorem cartanSwap_eq_weightedFlip (V W : Canon.WeightRepresentation R q) :
    Canon.WeightRepresentation.cartanSwap κ V W =
      WeightRep.weightedFlip (fun μ ν => (κ μ ν : S)) (ofCanon V) (ofCanon W) :=
  V.ext_tensor W fun μ ν v hv w hw => by
    rw [Canon.WeightRepresentation.cartanSwap_tmul κ V W hv hw]
    exact (WeightRep.weightedFlip_tmul (fun μ ν => (κ μ ν : S)) (ofCanon V) (ofCanon W) (x := μ)
      (y := ν) hv hw).symm

variable (hl : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν)
  (hr : ∀ μ ν ν', κ μ (ν + ν') = κ μ ν * κ μ ν')

/-- The bicharacter as a character with values in characters. -/
def bicharacter : AddChar X (AddChar X Sˣ) where
  toFun μ :=
    { toFun := κ μ
      map_zero_eq_one' := by simpa using (hr μ 0 0).symm
      map_add_eq_mul' := hr μ }
  map_zero_eq_one' := by ext ν; simpa using (hl 0 0 ν).symm
  map_add_eq_mul' μ μ' := by ext ν; exact congrArg _ (hl μ μ' ν)

variable [IsEmpty I]

/-- **The isomorphism** `V ⊗ W ≅ W ⊗ V` is the one of the official braiding. -/
theorem cartanIso_eq (V W : Canon.WeightRepresentation R q) :
    (Canon.WeightRepresentation.cartanIso κ V W).hom.toLinearMap =
      ((WeightRep.bicharacterBraided (bicharacter κ hl hr)).braiding (ofCanon V)
        (ofCanon W)).hom.1 :=
  cartanSwap_eq_weightedFlip κ V W

/-- **The braiding.**  On every monoidal class of weight representations of a torus the braiding by
a bicharacter is the official one. -/
theorem cartanBraided_eq (P : ObjectProperty (Canon.WeightRepresentation R q)) [P.IsMonoidal]
    (V W : P.FullSubcategory) :
    ((Canon.WeightRepresentation.cartanBraided P κ hl hr).braiding V W).hom.hom.toLinearMap =
      ((WeightRep.bicharacterBraided (bicharacter κ hl hr)).braiding (ofCanon V.obj)
        (ofCanon W.obj)).hom.1 :=
  cartanIso_eq κ hl hr V.obj W.obj

end Published3.Links.BicharacterBraiding
