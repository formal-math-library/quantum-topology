/-
The trace of the ribbon structure of the tilting modules.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PivotalTwistTrace
import Canon.Lemmas.Tilting.Ribbon.Structure
import Canon.Lemmas.Tilting.Spherical

/-!
# The trace of the ribbon structure of the tilting modules

The twist of the ribbon structure of the tilting modules is the twist of the pivotal structure of
`K_{2ρ}`, so the trace with respect to this twist is the right trace of that structure, and also
its left trace, as the tilting modules form a spherical category.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : ℂˣ}
  [Fact C.IsFiniteType] [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
  {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
    𝟭 (isTilting C (s ^ C.index)).FullSubcategory}

/-- The trace with respect to the twist of the ribbon structure of the tilting modules is the left
trace of the pivotal structure of `K_{2ρ}`. -/
theorem IsRibbonStructure.ribbonTrace_eq_leftTrace (h : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    {X : (isTilting C (s ^ C.index)).FullSubcategory} (f : X ⟶ X) :
    TensorCat.ribbonTrace θ f = PivotalCategoryB.leftTrace f := by
  have := isSpherical_isTilting C (s ^ C.index)
  rw [h.eq_pivotalTwist, TensorCat.ribbonTrace_eq_rightTrace,
    TensorCat.rightTrace_twistedPairing_pivotalTwist, IsSpherical.leftTrace_eq_rightTrace]

end Tilting
