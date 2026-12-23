/-
The Moore spaces of the proofs are the official ones.
-/
import Canon.Other.Proofs.LinkHomology.Spectrum.MooreWedge
import Canon.Published3.StableHomotopy.CyclicMooreSpace

/-!
# The disc with a map of degree `m` on its boundary

The proofs on wedges of Moore spectra glue the boundary of the disc by the relation
`Canon.LinkHomology.MooreRel`.  It generates the official equivalence relation
`Published3.mooreSetoid`, so that the quotients are the same based spaces.

## Main results

* `Published3.Links.MooreSpace.eqvGen_mooreRel`: the relation generates the official one.
* `Published3.Links.MooreSpace.quotientHomeomorph`: the quotients are homeomorphic.
-/

open Canon.LinkHomology

namespace Published3.Links.MooreSpace

/-- **The relation on the disc.**  The equivalence relation that identifies the points of the
boundary circle with the same `m`-th power is the official one. -/
theorem eqvGen_mooreRel (m : ℕ) : Relation.EqvGen.setoid (MooreRel m) = mooreSetoid m := by
  refine Setoid.ext fun z w => ⟨fun h => ?_, ?_⟩
  · exact Setoid.eqvGen_le (s := mooreSetoid m) (fun _ _ => Or.inr) h
  · rintro (rfl | h)
    exacts [.refl z, .rel z w h]

/-- **The Moore space.**  The quotient by the relation of the proofs is the official Moore space of
the cyclic group, the class of each point of the disc being its official class. -/
def quotientHomeomorph (m : ℕ) : mooreSpace m ≃ₜ (cyclicMooreSpace m).right where
  toFun := Quot.lift (Quotient.mk _) fun _ _ h => Quotient.sound (Or.inr h)
  invFun := Quotient.lift (Quot.mk _) fun z w h => by
    rcases h with rfl | h
    exacts [rfl, Quot.sound h]
  left_inv := by rintro ⟨z⟩; rfl
  right_inv := by rintro ⟨z⟩; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quotient_mk'
  continuous_invFun := continuous_quot_mk.quotient_lift _

/-- The base points correspond: both are the class of `1`. -/
theorem quotientHomeomorph_base (m : ℕ) :
    quotientHomeomorph m (mooreSpaceBase m) = (cyclicMooreSpace m).pt :=
  rfl

end Published3.Links.MooreSpace
