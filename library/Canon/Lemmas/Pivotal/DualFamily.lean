import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.Mates
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.HomOrthogonal

/-!
# Mates are bijective; duals of Hom-orthogonal families

For exact pairings `(X, X')` and `(Y, Y')` the mate construction of
`Canon.Lemmas.Pivotal.Mates` is a bijection between morphisms `X ⟶ Y` and morphisms `Y' ⟶ X'`
(`Pivotal.rightMateEquiv`), it sends identities to identities, and it is additive and linear
when the tensor product is. Consequences for a family `X : I → C` with duals `X' : I → C`:

* `Pivotal.homOrthogonal_dual`: if `X` is Hom-orthogonal, so is `X'`;
* `Pivotal.scalarEnd_dual`: if every endomorphism of `X` is a scalar, the same holds for `X'`;
* `Pivotal.id_ne_zero_dual`: if `X` is not a zero object, neither is `X'`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

/-- Taking the mate with respect to `(X, X')`, `(Y, Y')` and then the mate back, with the same
two pairings read as pairings of `X'` and `Y'` with their left duals, gives the morphism back. -/
theorem leftMate_rightMate (f : X ⟶ Y) : leftMate Y' Y X' X (rightMate X X' Y Y' f) = f := by
  calc
    _ = 𝟙 _ ⊗≫ η_ Y Y' ▷ X ⊗≫ Y ◁ (rightMate X X' Y Y' f ▷ X ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      dsimp only [leftMate]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Y' ▷ X ≫ (Y ⊗ Y') ◁ f) ⊗≫ Y ◁ ε_ Y Y' ⊗≫ 𝟙 _ := by
      rw [rightMate_evaluation]
      monoidal
    _ = f ⊗≫ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- Taking the mate of `g : Y' ⟶ X'` back to `X ⟶ Y` and then the mate again gives `g`. -/
theorem rightMate_leftMate (g : Y' ⟶ X') : rightMate X X' Y Y' (leftMate Y' Y X' X g) = g := by
  calc
    _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ≫ leftMate Y' Y X' X g ▷ X') ⊗≫ ε_ Y Y' ▷ X' ⊗≫ 𝟙 _ := by
      dsimp only [rightMate]
      monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ⊗≫ ((Y' ⊗ Y) ◁ g ≫ ε_ Y Y' ▷ X') ⊗≫ 𝟙 _ := by
      rw [coevaluation_leftMate]
      monoidal
    _ = 𝟙 _ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ g := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The mate construction as a bijection between `X ⟶ Y` and `Y' ⟶ X'`. -/
def rightMateEquiv : (X ⟶ Y) ≃ (Y' ⟶ X') where
  toFun := rightMate X X' Y Y'
  invFun := leftMate Y' Y X' X
  left_inv := leftMate_rightMate X X' Y Y'
  right_inv := rightMate_leftMate X X' Y Y'

end

/-- The dual family of a Hom-orthogonal family is Hom-orthogonal. -/
theorem homOrthogonal_dual {I : Type*} {X X' : I → C} [∀ i, ExactPairing (X i) (X' i)]
    (o : HomOrthogonal X) : HomOrthogonal X' := fun i j hij =>
  haveI := o hij.symm
  (rightMateEquiv (X j) (X' j) (X i) (X' i)).symm.subsingleton

section preadditive

variable [Preadditive C] [MonoidalPreadditive C] (X X' : C) [ExactPairing X X']

/-- If `X` is not a zero object, neither is a dual of `X`. -/
theorem id_ne_zero_dual (h : 𝟙 X ≠ 0) : 𝟙 X' ≠ 0 := by
  intro h'
  apply h
  rw [← leftMate_rightMate X X' X X' (𝟙 X), CenterInduction.rightMate_id, h']
  simp [leftMate]

/-- If every endomorphism of `X` is a scalar multiple of the identity, the same holds for a
dual of `X`. -/
theorem scalarEnd_dual {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (hs : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (g : X' ⟶ X') : ∃ c : k, g = c • 𝟙 X' := by
  obtain ⟨c, hc⟩ := hs (leftMate X' X X' X g)
  refine ⟨c, ?_⟩
  rw [← rightMate_leftMate X X' X X' g, hc, ← CenterInduction.rightMate_id X X']
  simp [rightMate]

end preadditive

end Pivotal
