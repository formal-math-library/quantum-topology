/-
A weak equivalence of linear Gray categories which is not essentially surjective.
-/
import Canon.Lemmas.ShortProofs.WeakEquivalence.ArrowGray
import Canon.Lemmas.ShortProofs.WeakEquivalence.TwoVectorSpaces

/-!
# A weak equivalence that is not an equivalence

The inclusion of `Vec` into the 2-category on `Vec` and `Vec × Vec` gives a functor of linear Gray
categories on two objects.  It is a weak equivalence, as `Vec × Vec` is a condensate of two copies
of `Vec`, but `Vec × Vec` is not equivalent to any of its values.

* `ShortProofs.WeakEquivalence.TwoVec.exists_isWeakEquivalence_not_equivalent`: the functor.
-/

open CategoryTheory CategoryTheory.Bicategory HigherFusion

noncomputable section

namespace ShortProofs.WeakEquivalence.TwoVec

/-- The functor of Gray categories of the inclusion is a weak equivalence. -/
theorem isWeakEquivalence_inclusion : (arrowMap inclusion).IsWeakEquivalence :=
  (isWeakEquivalence_arrowMap inclusion).2
    ⟨exists_generates_not_equivalent.1, exists_generates_not_equivalent.2.1⟩

/-- There is a weak equivalence of linear Gray categories with an object of the target that is
equivalent to no value. -/
theorem exists_isWeakEquivalence_not_equivalent :
    ∃ (D E : LinearGrayCat.{0, 1} ℂ Bool) (Φ : LinearGrayCat.Functor D E),
      Φ.IsWeakEquivalence ∧ ∃ y : E.hom false true, ∀ (x : D.hom false true)
        (f : y ⟶ Φ.obj false true x) (g : Φ.obj false true x ⟶ y),
          Nonempty (f ≫ g ≅ 𝟙 y) → Nonempty (g ≫ f ≅ 𝟙 (Φ.obj false true x)) → False :=
  ⟨_, _, arrowMap inclusion, isWeakEquivalence_inclusion, pair, fun _ f g => not_equivalent f g⟩

end ShortProofs.WeakEquivalence.TwoVec
