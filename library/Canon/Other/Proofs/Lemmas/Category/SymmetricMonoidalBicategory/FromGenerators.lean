import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# From the bicategory of the generators to the presented one

For a presentation given by pairs of 2-morphisms of the bicategory of its generators alone, every
2-morphism of that bicategory has a class in the presented one, and related 2-morphisms have the
same class.

## Main definitions

* `SymmetricMonoidalComputad.toPresented`: the class in the presented bicategory.

## Main results

* `SymmetricMonoidalComputad.toPresented_eq`: related 2-morphisms have equal classes.
-/

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory SymmetricMonoidalPresentation

universe u

variable {G : SymmetricMonoidalComputad.{u}}
  {R : ∀ {a b : G.freePresentation.Free} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop}

/-- A 2-morphism on the generators alone, read in the presented bicategory. -/
def toPresented {x y : G.freePresentation.Free} {f g : x ⟶ y} (η : f ⟶ g) :
    @Quiver.Hom (Free.mk (P := G.presentation R) x.word ⟶ Free.mk y.word) _ f g :=
  Quotient.lift (fun θ => Free.cellMk (P := G.presentation R) θ)
    (fun _ _ h => Free.cell_eq fun _ _ _ I =>
      Free.eval_eq (P := G.freePresentation) h ⟨I.toInterpretation, fun e => e.elim⟩) η

/-- The relations hold between the classes. -/
theorem toPresented_eq {x y : G.freePresentation.Free} {f g : x ⟶ y} {η θ : f ⟶ g} (h : R η θ) :
    toPresented (R := @R) η = toPresented (R := @R) θ := by
  revert h
  refine Quotient.inductionOn₂ η θ fun η θ h => ?_
  exact Free.cellMk_eq_of_rel (P := G.presentation R) (a := Free.mk x.word) (b := Free.mk y.word)
    (f := f) (g := g) (η := η) (θ := θ) h

end Canon.SymmetricMonoidalComputad
