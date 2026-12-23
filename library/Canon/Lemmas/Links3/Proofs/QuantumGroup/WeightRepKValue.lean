import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepDual

/-!
# The scalars of the elements `K_i` on weight spaces

The scalars that the proofs use for the action of `K_i` on the weight spaces are those of the
official group-like element of the coweight `d_i h_i`.
-/

noncomputable section

universe u

namespace Published3.Links.WeightRep

open RootDatum Published3.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V : Canon.WeightRepresentation R q)

/-- **The scalars of `K_i`.** The official element `K_i` multiplies the vectors of weight `x` by the
scalar of the proofs. -/
theorem K_ofCanon_apply (i : I) {x : X} {v : V.space} (hv : v ∈ V.weightSpace x) :
    (ofCanon V).K (D.d i • coroot R i) v =
      (Canon.WeightRepresentation.KValue R q i x : S) • v :=
  (LinearMap.congr_fun (K_ofCanon V i) v).trans (V.K_apply i hv)

end Published3.Links.WeightRep
