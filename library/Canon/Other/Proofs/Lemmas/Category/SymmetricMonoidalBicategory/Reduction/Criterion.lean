import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.HomEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.Transpose

/-!
# A criterion for equivalences between bicategories with duals

A symmetric monoidal homomorphism out of a bicategory in which every object has a dual and every
1-morphism out of the unit has a right adjoint is an equivalence as soon as it reaches every
object and every 1-morphism out of the unit and is bijective on the 2-morphisms out of the
identity of the unit.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategory B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [SymmetricMonoidalBicategory C]

/-- The criterion: duals, right adjoints out of the unit, every object and every 1-morphism out of
the unit reached, and bijectivity on the 2-morphisms out of the identity of the unit. -/
theorem SymmetricMonoidalHomomorphism.isEquivalence_of_dual
    (H : SymmetricMonoidalHomomorphism B C) (hdual : ∀ a : B, Nonempty (DualData a))
    (hadj : ∀ {w : B} (g : unit ⟶ w), IsLeftAdjoint g)
    (hobj : ∀ c : C, ∃ b : B, AreEquivalentObjects (H.obj b) c)
    (hhom : ∀ (w : B) (k : H.obj unit ⟶ H.obj w), ∃ g, Nonempty (H.map g ≅ k))
    (hend : ∀ x : (unit : B) ⟶ unit, Function.Bijective (H.map₂ : (𝟙 (unit : B) ⟶ x) → _)) :
    H.IsEquivalence := by
  refine ⟨hobj, fun a b => ?_⟩
  obtain ⟨d⟩ := hdual a
  refine H.isEquivalence_mapFunctor_of_dual d b ?_
  have h := Reduction.full_and_faithful_mapFunctor H.toPseudofunctor
    (a := unit) (b := tensorObj d.dual b) (fun g => hadj g) hend
  exact { full := h.1, faithful := h.2, essSurj := ⟨fun k => hhom _ k⟩ }

end Canon
