import Canon.Lemmas.SatakeTheory.Existence.OneLabel.AddedBundle
import Canon.MainEquivalence.InducedLoops

/-!
# The middle bundle of chains of a subgroup

Chains of three bundles of a group induce chains of another group. They are special cases of chains
whose outer bundles alone are bundles of the first group.

## Main definition

* `SatakeTheory.OneLabel.splitMiddle`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace SatakeTheory.OneLabel

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {x : L} (hx : IsGroupLikeElem k x) (d : ℤ) (π : H →ₐc[k] L)

/-- Chains of three bundles, with the induced bundle in the middle. -/
def splitMiddle : (degreeChains hx d (2 : Fin 3) 0).toBasedCategory ⥤ᵇ
    (addedBundle (induceDegree hx d π (1 : Fin 2) 0)).toBasedCategory where
  toFunctor :=
    { obj := fun P => (⟨(restrictDegree hx d ![0, 2] 1 0).obj P,
        Points.comap π (P.obj.loop 1)⟩ : AddedBundle (induceDegree hx d π (1 : Fin 2) 0))
      map := fun f => (⟨(restrictDegree hx d ![0, 2] 1 0).map f,
        (LoopChain.mapHom π f.hom).isArc 1⟩ : AddedBundle.Hom _ _)
      map_id := fun _ => AddedBundle.Hom.ext ((restrictDegree hx d ![0, 2] 1 0).map_id _)
      map_comp := fun f g => AddedBundle.Hom.ext ((restrictDegree hx d ![0, 2] 1 0).map_comp f g) }
  w := rfl

end SatakeTheory.OneLabel
