import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymExact

/-!
# Multiplying powers by letters

In a symmetric monoidal category over the rational numbers the symmetric and the exterior powers of
an object `X` can be multiplied by `X`, and a first letter can be split off.  A map from the unit to
`X` then multiplies each power to the next one.  This multiplication commutes with the letters up to
the sign of the character.

## Main definitions

* `SatakeTheory.CoarseFunctor.letterMul`, `SatakeTheory.CoarseFunctor.letterComul`: multiplying by a
  letter and splitting off a letter.
* `SatakeTheory.CoarseFunctor.powInsert`: multiplying with a map from the unit.

## Main results

* `SatakeTheory.CoarseFunctor.letterMul_powInsert`: the commutation.
* `SatakeTheory.CoarseFunctor.powInsert_powInsert`: on exterior powers the square is zero.
-/

universe v u

open CategoryTheory MonoidalCategory BraidRep Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Letters

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- Exchanging two letters. -/
def swapLetters (X Z : D) : X ⊗ X ⊗ Z ⟶ X ⊗ X ⊗ Z :=
  (braidFirst X Z).hom

@[reassoc]
theorem swapLetters_naturality (X : D) {Z Z' : D} (g : Z ⟶ Z') :
    swapLetters X Z ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ swapLetters X Z' :=
  braidFirst_naturality X g

@[reassoc]
theorem insertFirst_swapLetters {X : D} (φ : 𝟙_ D ⟶ X) (Z : D) :
    insertFirst φ (X ⊗ Z) ≫ swapLetters X Z = X ◁ insertFirst φ Z :=
  (whiskerLeft_insertFirst_eq φ Z).symm

end Letters

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [SymmetricCategory D]
  [Linear ℚ D] [IsIdempotentComplete D] (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ)

/-- The projection to a power from a letter and a word. -/
def charPow.πSucc : X ⊗ tensorPow X n ⟶ charPow χ X (n + 1) :=
  charPow.π χ X (n + 1)

/-- The inclusion of a power in the product of a letter and words. -/
def charPow.ιSucc : charPow χ X (n + 1) ⟶ X ⊗ tensorPow X n :=
  charPow.ι χ X (n + 1)

@[reassoc (attr := simp)]
theorem charPow.ιSucc_πSucc : charPow.ιSucc χ X n ≫ charPow.πSucc χ X n = 𝟙 _ :=
  charPow.ι_π χ X (n + 1)

/-- Multiplying a power by a letter. -/
def letterMul : X ⊗ charPow χ X n ⟶ charPow χ X (n + 1) :=
  X ◁ charPow.ι χ X n ≫ charPow.πSucc χ X n

/-- Splitting off the first letter of a power. -/
def letterComul : charPow χ X (n + 1) ⟶ X ⊗ charPow χ X n :=
  charPow.ιSucc χ X n ≫ X ◁ charPow.π χ X n

variable [MonoidalPreadditive D]

@[reassoc]
theorem whiskerLeft_π_letterMul :
    X ◁ charPow.π χ X n ≫ letterMul χ X n = charPow.πSucc χ X n := by
  rw [letterMul, ← MonoidalCategory.whiskerLeft_comp_assoc, charPow.π_ι]
  refine map_average_comp χ (tensorLeft X) (f := charPow.πSucc χ X n) fun σ => ?_
  have h := permPow_comp_π χ X (n + 1) (Perm.decomposeFin.symm (0, σ))
  rw [permPow_decomposeFin, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul] at h
  exact h

@[reassoc (attr := simp)]
theorem letterComul_letterMul : letterComul χ X n ≫ letterMul χ X n = 𝟙 _ := by
  rw [letterComul, Category.assoc, whiskerLeft_π_letterMul, charPow.ιSucc_πSucc]

instance : IsSplitEpi (letterMul χ X n) :=
  ⟨⟨_, letterComul_letterMul χ X n⟩⟩

omit [MonoidalPreadditive D] in
instance : IsSplitEpi (charPow.π χ X n) :=
  ⟨⟨_, charPow.ι_π χ X n⟩⟩

/-- Letters can be exchanged. -/
theorem swapLetters_letterMul :
    swapLetters X (charPow χ X n) ≫ X ◁ letterMul χ X n ≫ letterMul χ X (n + 1) =
      ((χ (-1) : ℤˣ) : ℤ) • (X ◁ letterMul χ X n ≫ letterMul χ X (n + 1)) := by
  have h := permPow_comp_π χ X (n + 2) (swap 0 1)
  rw [permPow_swap, Perm.sign_swap (by simp)] at h
  have h' : swapLetters X (tensorPow X n) ≫ charPow.πSucc χ X (n + 1) =
    ((χ (-1) : ℤˣ) : ℤ) • charPow.πSucc χ X (n + 1) := h
  have h₁ : X ◁ X ◁ charPow.π χ X n ≫ X ◁ letterMul χ X n ≫ letterMul χ X (n + 1) =
      charPow.πSucc χ X (n + 1) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_π_letterMul]
    exact whiskerLeft_π_letterMul χ X (n + 1)
  have : Epi (X ◁ X ◁ charPow.π χ X n) :=
    inferInstanceAs (Epi ((tensorLeft X ⋙ tensorLeft X).map (charPow.π χ X n)))
  rw [← cancel_epi (X ◁ X ◁ charPow.π χ X n), ← swapLetters_naturality_assoc, h₁, h',
    Preadditive.comp_zsmul, h₁]
  rfl

/-- Multiplying powers with a map from the unit. -/
def powInsert {X : D} (φ : 𝟙_ D ⟶ X) (n : ℕ) : charPow χ X n ⟶ charPow χ X (n + 1) :=
  insertFirst φ _ ≫ letterMul χ X n

variable {X} (φ : 𝟙_ D ⟶ X)

omit [MonoidalPreadditive D] in
theorem symInsert_eq_powInsert : symInsert φ n = powInsert 1 φ n :=
  (Category.assoc _ _ _).symm

@[reassoc]
theorem π_powInsert :
    charPow.π χ X n ≫ powInsert χ φ n = insertPow φ n ≫ charPow.π χ X (n + 1) := by
  rw [powInsert, ← insertFirst_naturality_assoc, whiskerLeft_π_letterMul]
  rfl

/-- The multiplication with a map from the unit commutes with letters up to a sign. -/
theorem letterMul_powInsert : letterMul χ X n ≫ powInsert χ φ (n + 1) =
    ((χ (-1) : ℤˣ) : ℤ) • (X ◁ powInsert χ φ n ≫ letterMul χ X (n + 1)) := by
  rw [powInsert, ← insertFirst_naturality_assoc, powInsert, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← insertFirst_swapLetters, Category.assoc, swapLetters_letterMul,
    Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- On exterior powers the multiplication with a map from the unit has square zero. -/
theorem powInsert_powInsert :
    powInsert (MonoidHom.id _) φ n ≫ powInsert (MonoidHom.id _) φ (n + 1) = 0 := by
  have h : powInsert (MonoidHom.id _) φ n ≫ powInsert (MonoidHom.id _) φ (n + 1) =
      -(powInsert (MonoidHom.id _) φ n ≫ powInsert (MonoidHom.id _) φ (n + 1)) := by
    nth_rw 1 [powInsert]
    rw [Category.assoc, letterMul_powInsert, Preadditive.comp_zsmul, insertFirst_naturality_assoc]
    simp [powInsert]
  have : IsAddTorsionFree (charPow (MonoidHom.id _) X n ⟶ charPow (MonoidHom.id _) X (n + 2)) :=
    .of_module_rat _
  exact self_eq_neg.1 h

end SatakeTheory.CoarseFunctor

end
