/-
The trace of the twist of the quotient of a braided pivotal category by a tensor ideal.
-/
import Canon.Lemmas.TensorCat.QuotientPivotalTwist
import Canon.Lemmas.TensorCat.PivotalTwistTrace
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The trace of the twist of the quotient of a braided pivotal category by a tensor ideal

Let `I` be a tensor ideal of a linear braided pivotal category `C`, and let `θ` be the twist of
the pivotal structure of `C`.  The quotient `I.Quotient` is braided, has the images of the duals
of `C` as duals, and carries the automorphism of its identity functor induced by `θ`.  The trace
that these define on the quotient is the image of the right trace of the pivotal structure of
`C` (`TensorIdeal.Quotient.ribbonTrace_natIsoId_pivotalTwist`).

A braided structure of a monoidal category is determined by its braiding isomorphisms
(`BraidedCategory.eq_of_braiding_eq`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A braided structure of a monoidal category is determined by its braiding isomorphisms: two
braided structures with the same braiding isomorphisms are equal. -/
theorem BraidedCategory.eq_of_braiding_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (b₁ b₂ : BraidedCategory C) (h : ∀ X Y : C, b₁.braiding X Y = b₂.braiding X Y) :
    b₁ = b₂ := by
  cases b₁
  cases b₂
  congr
  funext X Y
  exact h X Y

namespace TensorIdeal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (I : TensorIdeal k C) [BraidedCategory C] [RightRigidCategory C]

/-- The trace of the twist of the quotient of a braided pivotal category by a tensor ideal, for
the duals of the quotient that are the images of the duals of the category: the trace of the
class of an endomorphism `f` is the class of the right trace of `f` for the pivotal structure. -/
theorem Quotient.ribbonTrace_natIsoId_pivotalTwist [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    @TensorCat.ribbonTrace I.Quotient _ _ _ I.quotientRightRigid
        (Quotient.natIsoId I (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality)) _ (I.quotientFunctor.map f) =
      I.quotientFunctor.map (PivotalCategoryB.rightTrace f) := by
  rw [Quotient.natIsoId_pivotalTwist, TensorCat.ribbonTrace_eq_rightTrace,
    TensorCat.rightTrace_twistedPairing_pivotalTwist, ← quotientFunctor_map_rightTrace]

end TensorIdeal

end CategoryTheory
