import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Corepresentable
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign

/-!
# Objects on which an involution acts by minus one are closed under colimits

Let a monoid act on a cocomplete stable quasicategory in which twice an identity is invertible.
A natural involution that is minus one at the vertices of a diagram is minus one on the diagram,
and so on its colimit.

## Main results

* `InfinityCat.additive_hoFunctor_map`: maps preserving colimits are additive on homotopy
  categories, for any preadditive structures.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SSet InfinityFoundations

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat
open InfinityCat.MapEdge (cls mapVertex component)

/-- A map of stable quasicategories that preserves small colimits is additive on homotopy
categories, whatever their preadditive structures. -/
theorem additive_hoFunctor_map [UnivLE.{w, u}] {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    [Preadditive (hoFunctor.obj C)] [Preadditive (hoFunctor.obj D)] (hC : IsStableCategory C)
    (hD : IsStableCategory D) (hCc : SSet.IsCocomplete.{w} C) {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) : (hoFunctor.map F).toFunctor.Additive := by
  have hF' : ∀ S : Type u, Small.{w} S →
      InfinityCat.PreservesColimitsOfShape (DiscreteDiagram.sset S) F :=
    fun S hS => (preservesSmallColimits_iff F).1 hF _ fun _ => hS
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : HasZeroObject (hoFunctor.obj D) := hasZeroObject_hoFunctor hD.exists_zero
  have (J : Type w) : Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F).toFunctor :=
    DiscreteDiagram.preservesCoproducts F hCc hF' J
  have : Limits.PreservesColimitsOfShape (Discrete WalkingPair) (hoFunctor.map F).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence
      (Equiv.ulift.{w} : ULift.{w} WalkingPair ≃ WalkingPair)) _
  have : Limits.PreservesColimitsOfShape (Discrete.{0} PEmpty) (hoFunctor.map F).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence
      (Equiv.ulift.{w} : ULift.{w} PEmpty.{1} ≃ PEmpty.{1})) _
  have : (hoFunctor.map F).toFunctor.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (hoFunctor.map F).toFunctor
  exact Functor.additive_of_preservesBinaryBiproducts _

end SatakeTheory.RankOne.InfinityCat

end
