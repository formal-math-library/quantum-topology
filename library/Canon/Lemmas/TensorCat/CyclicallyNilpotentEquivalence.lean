/-
Cyclically nilpotent tensor categories are nilpotent; cyclic nilpotency under tensor equivalence.
-/
import Canon.Lemmas.FurtherNotions.UpperCentral.Nilpotent
import Canon.Lemmas.TensorCat.GradingTransport
import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.TensorCat.Nilpotent

/-!
# Cyclically nilpotent tensor categories

* `TensorCat.IsCyclicallyNilpotent.isNilpotent`: a cyclically nilpotent tensor category is
  nilpotent.
* `TensorCat.IsCyclicallyNilpotent.of_isTensorEquivalent`: cyclic nilpotency passes along tensor
  equivalences, also between categories in different universes. The gradings of the chain are
  transported along the equivalence (`TensorCat.Grading.map`), and their groups are replaced by
  copies in the universe of the new category (`TensorCat.IsCyclicallyNilpotent.of_grading`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u v₂ u₂

variable (k : Type w) [Field k]

/-- A cyclically nilpotent tensor category is nilpotent: the component of degree `1` of a grading of
a tensor category is a tensor category, and a category graded over a nilpotent one is nilpotent. -/
theorem IsCyclicallyNilpotent.isNilpotent {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [hC : IsTensor k C] (h : IsCyclicallyNilpotent k C) :
    IsNilpotent k C := by
  revert hC
  induction h with
  | vec C h =>
    intro _
    exact .vec h
  | extension C D G γ _ hD _ ih =>
    intro _
    have := FurtherNotions.UpperCentral.isTensor_component_one k γ
    have := hD.symm.isTensor
    exact .of_grading γ hD ih

/-- Cyclic nilpotency is invariant under tensor equivalence, also between categories in
different universes. -/
theorem IsCyclicallyNilpotent.of_isTensorEquivalent {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {C' : Type u₂} [Category.{v₂} C']
    [Preadditive C'] [Linear k C'] [MonoidalCategory C'] (h : IsCyclicallyNilpotent k C)
    (e : IsTensorEquivalent k C C') : IsCyclicallyNilpotent k C' := by
  induction h generalizing C' with
  | vec C h => exact IsCyclicallyNilpotent.vec C' (e.symm.trans_vec h)
  | extension C D G γ hγ hD _ ih =>
    obtain ⟨F, hM, hF, hE⟩ := e
    have := hF.additive
    have := hF.linear
    exact IsCyclicallyNilpotent.of_grading (γ.map F) ((γ.map_isFaithful_iff F).2 hγ)
      (IsTensorEquivalent.refl k _)
      (ih (hD.trans_left (γ.isTensorEquivalent_component_one_map F)))

end TensorCat
