import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedProducts

/-!
# Factors of products of values that split

A product of pullbacks of sheaves with one more factor restricts to a product in which two factors
are joined, along a map under which the two points of these factors come together.

## Main definitions

* `SatakeTheory.MainEquivalence.moveProduct`: the first factor splits.
* `SatakeTheory.MainEquivalence.joinProduct`: the first factor of the tuple splits.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Y' B : Prestack k} {n : ℕ} {g : Y ⟶ Y'}
  {p : Y ⟶ B} {p' : Y' ⟶ B}

/-- **The first factor splits**, and its second part becomes the first factor of the tuple. -/
def moveProduct {v : Fin n → (Y ⟶ B)} {v' : Fin (n + 1) → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h₀ : g ≫ v' 0 = p) (h' : ∀ j : Fin n, g ≫ v' j.succ = v j) (A : sheafColours B)
    (C : Fin (n + 1) → sheafColours B) :
    productOfValues p v (A ⊗ C 0) (fun j => C j.succ) ⟶
      (colourPullback g).obj (productOfValues p' v' A C) :=
  δ (colourPullback p) A (C 0) ▷ _ ≫ (α_ _ _ _).hom ≫
    (eqToHom (colourPullback_obj_of_comp h A) ⊗ₘ (eqToHom (colourPullback_obj_of_comp h₀ _) ⊗ₘ
      tupleMap (colourPullback g) fun j => eqToHom (colourPullback_obj_of_comp (h' j) _)) ≫
        μ (colourPullback g) _ _) ≫ μ (colourPullback g) _ _

/-- **The first factor of the tuple splits.** -/
def joinProduct {v : Fin (n + 1) → (Y ⟶ B)} {v' : Fin (n + 2) → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h₀ : g ≫ v' 0 = v 0) (h' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j) (A : sheafColours B)
    (C : Fin (n + 2) → sheafColours B) :
    productOfValues p v A (Fin.cons (C 0 ⊗ C 1) fun j => C j.succ.succ) ⟶
      (colourPullback g).obj (productOfValues p' v' A C) :=
  (eqToHom (colourPullback_obj_of_comp h A) ⊗ₘ δ (colourPullback (v 0)) (C 0) (C 1) ▷ _ ≫
    (α_ _ _ _).hom ≫ (eqToHom (colourPullback_obj_of_comp h₀ _) ⊗ₘ
      tupleMap (colourPullback g) fun j => eqToHom (colourPullback_obj_of_comp (h' j) (C j.succ))) ≫
        μ (colourPullback g) _ _) ≫ μ (colourPullback g) _ _

end SatakeTheory.MainEquivalence

end
