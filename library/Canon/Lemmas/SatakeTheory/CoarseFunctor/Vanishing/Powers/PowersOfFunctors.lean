import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers

/-!
# Tensor powers under monoidal functors

A monoidal functor carries tensor powers to tensor powers.  This is natural in the object, and a
braided functor between symmetric monoidal categories carries permutations of the factors to
permutations of the factors.

## Main results

* `SatakeTheory.CoarseFunctor.permPow_comp_tensorPowIso`: permutations.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory BraidRep Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

theorem permPow_comp_tensorPowIso [SymmetricCategory C] [SymmetricCategory D] (G : C ⥤ D)
    [G.Braided] (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permPow (G.obj X) n σ).hom ≫ (tensorPowIso G X n).hom =
      (tensorPowIso G X n).hom ≫ G.map (permPow X n σ).hom := by
  have h₁ (n : ℕ) : (permPow (G.obj X) n 1).hom ≫ (tensorPowIso G X n).hom =
      (tensorPowIso G X n).hom ≫ G.map (permPow X n 1).hom := by
    rw [map_one, map_one]
    exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (G.map_id _)).trans
      (Category.comp_id _)).symm
  cases n with
  | zero => rw [Subsingleton.elim σ 1, h₁]
  | succ n =>
    induction σ using perm_induction with
    | swap i =>
      rw [permPow_swap_castSucc, permPow_swap_castSucc]
      exact (map_gen G X n i).symm
    | one => exact h₁ _
    | mul σ τ hσ hτ =>
      rw [map_mul, map_mul]
      change ((permPow (G.obj X) (n + 1) τ).hom ≫ (permPow (G.obj X) (n + 1) σ).hom) ≫ _ =
        _ ≫ G.map ((permPow X (n + 1) τ).hom ≫ (permPow X (n + 1) σ).hom)
      rw [Category.assoc, hσ, ← Category.assoc, hτ, Category.assoc, G.map_comp]

end SatakeTheory.CoarseFunctor

end
