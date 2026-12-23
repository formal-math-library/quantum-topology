/-
The reduced mapping cones of the proofs about Khovanov spectra.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeSequence
import Canon.Published2.MappingCone.Maps

/-!
# The reduced mapping cones of the proofs about Khovanov spectra

The proofs about Khovanov spectra glue the cylinder `X × [0, 1]` to the target of a pointed map
`f : X → Y` by the relation that defines the reduced mapping cone `Y ∪_f CX`.  So the two cones are
isomorphic, and the inclusions of the target correspond.

## Main definitions and results

* `Published3.Links.ReducedCone.coneIso`
* `Published3.Links.ReducedCone.coneIncl_comp_coneIso`
-/

universe u

open CategoryTheory Published2.MappingCone StatementNotions.KhovanovFlow Topology

namespace Published3.Links.ReducedCone

variable {X Y : PointedTopCat.{u}} (f : X ⟶ Y)

/-- The gluing relations of the two cones are the same. -/
theorem mappingConeRel_iff (p q : X.right × unitInterval ⊕ Y.right) :
    MappingConeRel f.right.hom X.pt Y.pt p q ↔ PointedTopCat.HomotopyCofiberRel f p q := by
  constructor
  · rintro (x | x | t)
    exacts [.base x, .apex x, .basepoint t]
  · rintro (x | x | t)
    exacts [.glue x, .tip x, .line t]

/-- **The reduced mapping cones are isomorphic pointed spaces.** -/
def coneIso : cone f ≅ reducedMappingCone f :=
  Under.isoMk (TopCat.isoOfHomeo
    { toFun := Quot.map id fun p q => (mappingConeRel_iff f p q).1
      invFun := Quot.map id fun p q => (mappingConeRel_iff f p q).2
      left_inv := by
        rintro ⟨p⟩
        rfl
      right_inv := by
        rintro ⟨p⟩
        rfl
      continuous_toFun := continuous_quot_map _ continuous_id
      continuous_invFun := continuous_quot_map _ continuous_id }) (by ext ⟨⟩; rfl)

/-- The isomorphism carries one inclusion of the target to the other. -/
theorem coneIncl_comp_coneIso : coneIncl f ≫ (coneIso f).hom = inclusion f :=
  rfl

end Published3.Links.ReducedCone
