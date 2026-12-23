import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.StatementNotions.WittDelooping.ModuleFunctors

/-!
# The strict product is equivalent to the weak one

## Main results

* `StatementNotions.WeakProduct.isWeakEquivalence_toModule`: the category with a strictly associative
  product is equivalent to the given one.
* `StatementNotions.WeakProduct.isWeakEquivalence_mulRight`: the products with an object on the right.
-/

universe u

open CategoryTheory HigherCat HigherFusion
open FurtherProofs.MultifusionClassification (isWeakEquivalence_nerveMap_of_zigzag)

namespace StatementNotions.WeakProduct

variable {C : Type u} [SmallCategory C] {θ : IdInvolution C} (P : WeakProduct θ)

/-- The value of a product with an object at the unit is that object, up to natural maps. -/
theorem zigzag_toModule_atUnit : Zigzag (P.toModule ⋙ P.atUnit) (𝟭 C) := by
  let T : C ⥤ C := CategoryTheory.Prod.sectL C P.unit ⋙ P.product
  let e : P.toModule ⋙ P.atUnit ⟶ T :=
    { app := fun A => P.exchange P.unit A
      naturality := fun A B f => P.exchange_naturality (𝟙 P.unit) f }
  let r : 𝟭 C ⟶ T :=
    { app := P.unitor
      naturality := fun A B f => P.unitor_naturality f }
  exact (Zigzag.of_hom e).trans (Zigzag.of_inv r)

/-- **The category with a strict product is equivalent to the given one.** -/
theorem isWeakEquivalence_toModule : IsWeakEquivalence (nerveMap P.toModule) :=
  isWeakEquivalence_nerveMap_of_zigzag _ P.atUnit P.zigzag_toModule_atUnit
    (Zigzag.of_inv P.toProduct)

theorem isWeakEquivalence_atUnit : IsWeakEquivalence (nerveMap P.atUnit) :=
  isWeakEquivalence_nerveMap_of_zigzag _ P.toModule (Zigzag.of_inv P.toProduct)
    P.zigzag_toModule_atUnit

/-- The products with an object on the right are weak equivalences. -/
theorem isWeakEquivalence_mulRight (G : P.ModuleFunctor) :
    IsWeakEquivalence (nerveMap (CategoryTheory.Prod.sectL _ G ⋙ P.mulFunctor)) := by
  refine P.isWeakEquivalence_atUnit.of_comp_right ?_
  have h : nerveMap (CategoryTheory.Prod.sectL _ G ⋙ P.mulFunctor) ≫ nerveMap P.atUnit =
      nerveMap P.atUnit ≫ nerveMap G.functor := by
    have e : (CategoryTheory.Prod.sectL _ G ⋙ P.mulFunctor) ⋙ P.atUnit = P.atUnit ⋙ G.functor :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun F F' (α : F ⟶ F') =>
        heq_of_eq (Category.id_comp (G.functor.map (α.nat.app P.unit)))
    exact congrArg nerveMap e
  rw [h]
  refine P.isWeakEquivalence_atUnit.comp ?_
  exact (P.isWeakEquivalence _).of_homotopyClass_eq
    (homotopyClass_nerveMap_eq (P.toProduct.app G).nat).symm

end StatementNotions.WeakProduct
