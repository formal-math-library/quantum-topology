import Canon.Lemmas.Links3.Proofs.QuantumGroup.BicharacterBraiding
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepPivotal
import Canon.Published3.QuantumGroup.BicharacterRibbon

/-!
# The ribbon category of weight representations of a torus

A symmetric bicharacter `κ` of the lattice of weights makes every class of weight representations of
a torus that is closed under tensor products and duals a ribbon category. Its braiding and its twist
are those of the official ribbon category of finitely generated projective graded modules.

## Main results

* `Published3.Links.BicharacterRibbon.braiding_eq`: the braiding.
* `Published3.Links.BicharacterRibbon.twist_eq`: the twist.
-/

universe u v w

open CategoryTheory Published3.QuantumGroup

noncomputable section

namespace Published3.Links.BicharacterRibbon

open BicharacterBraiding WeightRepPivotal

variable {I : Type w} [IsEmpty I] {D : Canon.CartanDatum I} {X : Type v} [AddCommGroup X]
  {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ} {κ : X → X → Sˣ}
  (hl : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν) (hr : ∀ μ ν ν', κ μ (ν + ν') = κ μ ν * κ μ ν')
  (P : ObjectProperty (Canon.WeightRepresentation R q)) [P.IsMonoidal]

/-- **The braiding** is the official one. -/
theorem braiding_eq (V W : P.FullSubcategory) :
    ((Canon.WeightRepresentation.cartanBraided P κ hl hr).braiding V W).hom.hom.toLinearMap =
      ((ProjectiveWeightRep.bicharacterBraided (bicharacter κ hl hr)).braiding
        (ofCanonFree V.obj) (ofCanonFree W.obj)).hom.hom.1 :=
  cartanBraided_eq κ hl hr P V W

/-- **The twist** of the ribbon category is the official one. -/
theorem twist_eq [Canon.IsClosedUnderRightDuals P] (hκ : ∀ μ ν, κ μ ν = κ ν μ)
    (V : P.FullSubcategory) :
    ((Canon.WeightRepresentation.cartanRibbon P κ hl hr hκ).twist V).hom.hom.toLinearMap =
      ((ProjectiveWeightRep.bicharacterRibbon (bicharacter κ hl hr)).twist
        (ofCanonFree V.obj)).hom.hom.1 :=
  V.obj.ext_weight fun _ _ hv =>
    (Canon.WeightRepresentation.cartanTwist_apply κ V.obj hv).trans
      (QuantumGroup.WeightRep.weightScalar_apply
        (fun ν => ((bicharacter κ hl hr ν ν : Sˣ) : S)) (WeightRep.ofCanon V.obj) hv).symm

end Published3.Links.BicharacterRibbon
