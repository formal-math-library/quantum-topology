import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ConstructibleModules
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.EssentialImage
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf

/-!
# Constructible Weil sheaves and constructible sheaves over the finite field

Let `k` be a finite field with algebraic closure `F`. Every constructible `ℓ`-adic sheaf on a
quotient stack over `k` has an inverse image over `F`, which is a constructible Weil sheaf. This is
an equivalence of categories, as the sheaves of a constructible system have finitely many sections.

## Main result

* `WebsterWilliamson.QuotientStack.exists_constructible_equivalence`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] (R : Type) [CommRing R] (ℓ : ℕ)

/-- The constructible `ℓ`-adic sheaves on a quotient stack over a finite field `k` are equivalent to
the constructible Weil sheaves, by the inverse image over an algebraic closure of `k`. -/
theorem exists_constructible_equivalence :
    ∃ e : (Weil.IsConstructible (S := S) (F := k) (R := R) ℓ).FullSubcategory ≌
        (Charts.IsConstructible (S := S) (F := F) (R := R) ℓ).FullSubcategory,
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ toWeilSheaf S F R) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let G : (Weil.IsConstructible (S := S) (F := k) (R := R) ℓ).FullSubcategory ⥤
      (Charts.IsConstructible (S := S) (F := F) (R := R) ℓ).FullSubcategory :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toWeilSheaf S F R) fun K ↦
      isConstructible_toWeilSheaf_iff.2 K.property
  have : G.Full := .of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  have : G.Faithful := .of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  have : G.EssSurj := ⟨fun W ↦ by
    have h : IsIso ((toWeilSheafAdjunction S F R).counit.app W.obj) :=
      (hasPeriodicSections_of_isConstructible W.property).isIso_counit_app
    let i : (toWeilSheaf S F R).obj ((fixedSections S F R).obj W.obj) ≅ W.obj := @asIso _ _ _ _ _ h
    exact ⟨⟨(fixedSections S F R).obj W.obj, (isConstructible_toWeilSheaf_iff (F := F)).1
      (ObjectProperty.prop_of_iso _ ((toSystem S F R ⋙ forgetSystem S F R).mapIso i).symm
        W.property)⟩, ⟨ObjectProperty.isoMk _ i⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence, ⟨Iso.refl _⟩⟩

end WebsterWilliamson.QuotientStack
