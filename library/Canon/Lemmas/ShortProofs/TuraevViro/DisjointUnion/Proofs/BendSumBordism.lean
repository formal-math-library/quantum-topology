/-
A bent disjoint union of cobordisms with corners as the union of the bent cobordisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendSum
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendTwo
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.SumBordism

/-!
# Bending a disjoint union of cobordisms with corners

The bent disjoint union of two cobordisms with corners is the disjoint union of the bent
cobordisms, so triangulations of these triangulate it, and its state sum is the tensor product
of theirs.

## Main results

* `ShortProofs.TuraevViro.isSumBordism_bendTwo`: the identity is the identification.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Function BordismB

variable {M N M' N' : ClosedOrientedManifold 1} {S T : BordismB M N} {S' T' : BordismB M' N'}
  (W : TwoBordism S T) (W' : TwoBordism S' T')

/-- **The bent disjoint union is the disjoint union of the bent cobordisms.** -/
theorem isSumBordism_bendTwo :
    IsSumBordism (bendTwo (W.sum W')) (bendTwo W) (bendTwo W')
      (Diffeomorph.refl (𝓡∂ 2) (S.carrier ⊕ S'.carrier) ∞)
      (Diffeomorph.refl (𝓡∂ 2) (T.carrier ⊕ T'.carrier) ∞)
      (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡∂ 2)) (W.carrier ⊕ W'.carrier) ∞)
      (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr) where
  preserves := fun x => Manifold.Orientation.preservesAt_id _ x
  surjective := surjective_regroup _ _ _ _
  source_left _ := rfl
  source_right _ := rfl
  target_left _ := rfl
  target_right _ := rfl
  side_left u y := by rcases y with y | y <;> rfl
  side_right u y := by rcases y with y | y <;> rfl

end ShortProofs.TuraevViro
