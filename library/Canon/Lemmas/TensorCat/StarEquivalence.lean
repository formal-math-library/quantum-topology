/-
Unitary monoidal equivalences and functors with an inverse that commutes with the daggers.
-/
import Canon.Lemmas.TensorCat.UnitaryEquivalenceInverse

/-!
# Unitary monoidal equivalences as star-equivalences

A star-equivalence is a linear functor that commutes with the daggers and has an inverse of the same
kind, with unitary natural isomorphisms of the two composites with the identity functors.  A unitary
monoidal equivalence, defined in the library by full faithfulness and unitary isomorphisms of every
object with one in the image, is the same as a unitary monoidal functor that is a star-equivalence.

## Main results

* `TensorCat.isUnitaryMonoidalEquivalence_iff`: the equivalence of the two descriptions.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [DaggerCategory E]

/-- **Unitary monoidal equivalences are star-equivalences.**  A monoidal functor `F` is a unitary
monoidal equivalence exactly when it is linear, commutes with the daggers, has unitary structure
isomorphisms, and has an inverse `G` that is linear and commutes with the daggers, with unitary
natural isomorphisms of both composites with the identity functors. -/
theorem isUnitaryMonoidalEquivalence_iff (F : D ⥤ E) [F.Monoidal] :
    IsUnitaryMonoidalEquivalence F ↔
      (F.Additive ∧ F.Linear ℂ) ∧ IsUnitaryMonoidalFunctor F ∧
        ∃ (G : E ⥤ D) (η : 𝟭 D ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 E),
          (G.Additive ∧ G.Linear ℂ) ∧ IsDaggerFunctor G ∧
            (∀ X, dagger (η.hom.app X) = η.inv.app X) ∧
              ∀ Y, dagger (ε.hom.app Y) = ε.inv.app Y := by
  constructor
  · intro h
    have h1 : h.equivalence.functor.Additive := h.1.1
    have h2 : h.equivalence.functor.Linear ℂ := h.1.2
    exact ⟨h.1, h.2.2.1, h.inverse, h.equivalence.unitIso, h.equivalence.counitIso,
      ⟨inferInstanceAs h.equivalence.inverse.Additive,
        inferInstanceAs (h.equivalence.inverse.Linear ℂ)⟩, h.isDaggerFunctor_inverse,
      fun X => dagger_eq_of_dagger_comp_self (h.unitIso X).hom_inv_id (h.dagger_unitIso_hom_comp X),
      fun Y => h.dagger_counitIso_hom Y⟩
  · rintro ⟨hF, hu, G, η, ε, -, -, -, hε⟩
    have : F.IsEquivalence := .mk' G η ε
    exact ⟨hF, ⟨inferInstance, inferInstance⟩, hu, fun Y => ⟨G.obj Y, ε.app Y, hε Y⟩⟩

end TensorCat
