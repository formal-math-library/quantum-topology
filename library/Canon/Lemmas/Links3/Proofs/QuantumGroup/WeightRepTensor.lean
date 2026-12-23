import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepDual
import Canon.Published3.QuantumGroup.WeightRepTensor

/-!
# Morphisms and tensor products of weight representations

The morphisms of weight representations in the proofs are those of the official category. The tensor
product of the proofs is the official one: the same module with the same weight spaces and the same
operators.

## Main results

* `homEquivCategory`, `homEquivCategory_comp`: the morphisms and their composition.
* `tensorE_ofCanon`, `tensorF_ofCanon`: the operators on a tensor product.
* `tensorWeightSpace_eq`: its weight spaces.
* `ofCanon_tensor`: the tensor product.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace Published3.Links.WeightRep

open RootDatum Published3.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- **The morphisms of weight representations** are those of the official category. -/
def homEquivCategory (V W : Canon.WeightRepresentation R q) :
    Canon.WeightRepresentation.Hom V W ≃ WeightRep.category.Hom (ofCanon V) (ofCanon W) :=
  homEquiv

/-- Morphisms are composed in the same way. -/
theorem homEquivCategory_comp {U V W : Canon.WeightRepresentation R q}
    (f : Canon.WeightRepresentation.Hom U V) (g : Canon.WeightRepresentation.Hom V W) :
    homEquivCategory U W (CategoryStruct.comp (obj := Canon.WeightRepresentation R q) f g) =
      WeightRep.category.comp (homEquivCategory U V f) (homEquivCategory V W g) :=
  rfl

variable (V W : Canon.WeightRepresentation R q)

/-- **The operator of `E_i`** on a tensor product. -/
theorem tensorE_ofCanon (i : I) :
    WeightRep.tensorE (ofCanon V) (ofCanon W) i = Canon.WeightRepresentation.tensorE V W i :=
  TensorProduct.ext' fun (v : V.space) (w : W.space) ↦ congrArg (fun k : Module.End S W.space ↦
    V.E i v ⊗ₜ[S] k w + v ⊗ₜ[S] W.E i w) (K_ofCanon W i)

/-- The operator of `F_i` on a tensor product. -/
theorem tensorF_ofCanon (i : I) :
    WeightRep.tensorF (ofCanon V) (ofCanon W) i = Canon.WeightRepresentation.tensorF V W i :=
  TensorProduct.ext' fun (v : V.space) (w : W.space) ↦ congrArg (fun k : Module.End S V.space ↦
    V.F i v ⊗ₜ[S] w + k v ⊗ₜ[S] W.F i w) (K_neg_ofCanon V i)

/-- **The weight spaces** of a tensor product. -/
theorem tensorWeightSpace_eq :
    V.tensorWeightSpace W = (WeightRep.tensorObj (ofCanon V) (ofCanon W)).weight :=
  funext fun _ ↦ le_antisymm
    (V.tensorWeightSpace_le W fun _ _ h _ hv _ hw ↦ h ▸ Submodule.tmul_mem_tensorGrading hv hw)
    (Submodule.span_le.2 fun _ ⟨_, _, h, _, hv, _, hw, ht⟩ ↦
      ht ▸ h ▸ V.tmul_mem_tensorWeightSpace W hv hw)

/-- **The tensor product** of two weight representations. -/
theorem ofCanon_tensor :
    ofCanon (Canon.WeightRepresentation.tensor V W) =
      WeightRep.tensorObj (ofCanon V) (ofCanon W) :=
  mk_eq_mk (tensorWeightSpace_eq V W) (funext fun i ↦ (tensorE_ofCanon V W i).symm)
    (funext fun i ↦ (tensorF_ofCanon V W i).symm)

end Published3.Links.WeightRep
