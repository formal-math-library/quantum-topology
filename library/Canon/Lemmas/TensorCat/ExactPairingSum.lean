import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The exact pairing of two decomposed objects

Let `A` and `A'` be objects of a monoidal preadditive category, each decomposed into finitely many
summands `T j` and `T' j` by inclusions `i j`, `i' j` and projections `q j`, `q' j`
(`i j ≫ q j = 𝟙`, `i j ≫ q k = 0` for `j ≠ k`, `∑ j, q j ≫ i j = 𝟙`).  Exact pairings of `T j`
with `T' j` give an exact pairing of `A` with `A'`: the coevaluation is the sum of the
coevaluations of the summands followed by the inclusions, and the evaluation is the sum of the
projections followed by the evaluations of the summands.

## Main definitions

* `TensorCat.sumCoevaluation`, `TensorCat.sumEvaluation`: the two sums.
* `TensorCat.exactPairingOfSum`: the exact pairing.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {J : Type w} [Fintype J] {A A' : C} {T T' : J → C}
  [∀ j, ExactPairing (T j) (T' j)]
  (i : ∀ j, T j ⟶ A) (q : ∀ j, A ⟶ T j) (i' : ∀ j, T' j ⟶ A') (q' : ∀ j, A' ⟶ T' j)

/-- The sum of the coevaluations of the summands of two decomposed objects. -/
def sumCoevaluation : 𝟙_ C ⟶ A ⊗ A' :=
  ∑ j, η_ (T j) (T' j) ≫ (i j ⊗ₘ i' j)

/-- The sum of the evaluations of the summands of two decomposed objects. -/
def sumEvaluation : A' ⊗ A ⟶ 𝟙_ C :=
  ∑ j, (q' j ⊗ₘ q j) ≫ ε_ (T j) (T' j)

omit [Fintype J] in
/-- One term of the first zigzag identity of the sum of pairings. -/
theorem sumCoevaluation_sumEvaluation_term [DecidableEq J]
    (hiq' : ∀ j, i' j ≫ q' j = 𝟙 _) (hiq'0 : ∀ j k, j ≠ k → i' j ≫ q' k = 0) (l m : J) :
    (η_ (T l) (T' l) ≫ (i l ⊗ₘ i' l)) ▷ A ≫ (α_ _ _ _).hom ≫
        A ◁ ((q' m ⊗ₘ q m) ≫ ε_ (T m) (T' m)) =
      if l = m then (λ_ A).hom ≫ q l ≫ i l ≫ (ρ_ A).inv else 0 := by
  have h1 : (η_ (T l) (T' l) ≫ (i l ⊗ₘ i' l)) ▷ A ≫ (α_ _ _ _).hom ≫
      A ◁ ((q' m ⊗ₘ q m) ≫ ε_ (T m) (T' m)) =
      𝟙 _ ⊗≫ η_ (T l) (T' l) ▷ A ⊗≫ i l ▷ (T' l ⊗ A) ⊗≫
        A ◁ ((i' l ≫ q' m) ▷ A) ⊗≫ A ◁ (T' m ◁ q m ≫ ε_ (T m) (T' m)) ⊗≫ 𝟙 _ := by
    rw [tensorHom_def, tensorHom_def]
    monoidal
  rw [h1]
  by_cases h : l = m
  · subst h
    rw [if_pos rfl, hiq']
    calc
      _ = 𝟙 _ ⊗≫ η_ (T l) (T' l) ▷ A ⊗≫ (i l ▷ (T' l ⊗ A) ≫
            A ◁ (T' l ◁ q l ≫ ε_ (T l) (T' l))) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ η_ (T l) (T' l) ▷ A ⊗≫ (T l ◁ (T' l ◁ q l ≫ ε_ (T l) (T' l)) ≫
            i l ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η_ (T l) (T' l) ▷ A ≫ (T l ⊗ T' l) ◁ q l) ⊗≫
            T l ◁ ε_ (T l) (T' l) ⊗≫ i l ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ q l ≫ η_ (T l) (T' l) ▷ T l) ⊗≫
            T l ◁ ε_ (T l) (T' l) ⊗≫ i l ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ q l ⊗≫ (η_ (T l) (T' l) ▷ T l ⊗≫ T l ◁ ε_ (T l) (T' l)) ⊗≫
            i l ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  · rw [if_neg h, hiq'0 _ _ h]
    simp [monoidalComp]

omit [Fintype J] in
/-- One term of the second zigzag identity of the sum of pairings. -/
theorem sumEvaluation_sumCoevaluation_term [DecidableEq J]
    (hiq : ∀ j, i j ≫ q j = 𝟙 _) (hiq0 : ∀ j k, j ≠ k → i j ≫ q k = 0) (l m : J) :
    A' ◁ (η_ (T l) (T' l) ≫ (i l ⊗ₘ i' l)) ≫ (α_ _ _ _).inv ≫
        ((q' m ⊗ₘ q m) ≫ ε_ (T m) (T' m)) ▷ A' =
      if l = m then (ρ_ A').hom ≫ q' l ≫ i' l ≫ (λ_ A').inv else 0 := by
  have h1 : A' ◁ (η_ (T l) (T' l) ≫ (i l ⊗ₘ i' l)) ≫ (α_ _ _ _).inv ≫
      ((q' m ⊗ₘ q m) ≫ ε_ (T m) (T' m)) ▷ A' =
      𝟙 _ ⊗≫ A' ◁ η_ (T l) (T' l) ⊗≫ (A' ⊗ T l) ◁ i' l ⊗≫
        A' ◁ (i l ≫ q m) ▷ A' ⊗≫ (q' m ▷ T m ≫ ε_ (T m) (T' m)) ▷ A' ⊗≫ 𝟙 _ := by
    rw [tensorHom_def', tensorHom_def']
    monoidal
  rw [h1]
  by_cases h : l = m
  · subst h
    rw [if_pos rfl, hiq]
    calc
      _ = 𝟙 _ ⊗≫ A' ◁ η_ (T l) (T' l) ⊗≫ ((A' ⊗ T l) ◁ i' l ≫
            (q' l ▷ T l ≫ ε_ (T l) (T' l)) ▷ A') ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ A' ◁ η_ (T l) (T' l) ⊗≫ ((q' l ▷ T l ≫ ε_ (T l) (T' l)) ▷ T' l ≫
            𝟙_ C ◁ i' l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (A' ◁ η_ (T l) (T' l) ≫ q' l ▷ (T l ⊗ T' l)) ⊗≫
            ε_ (T l) (T' l) ▷ T' l ⊗≫ i' l ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (q' l ▷ 𝟙_ C ≫ T' l ◁ η_ (T l) (T' l)) ⊗≫
            ε_ (T l) (T' l) ▷ T' l ⊗≫ i' l ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ q' l ⊗≫ (T' l ◁ η_ (T l) (T' l) ⊗≫ ε_ (T l) (T' l) ▷ T' l) ⊗≫
            i' l ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · rw [if_neg h, hiq0 _ _ h]
    simp [monoidalComp]

/-- The first zigzag identity of the sum of pairings. -/
theorem sumCoevaluation_sumEvaluation
    (hiq' : ∀ j, i' j ≫ q' j = 𝟙 _) (hiq'0 : ∀ j k, j ≠ k → i' j ≫ q' k = 0)
    (hqi : ∑ j, q j ≫ i j = 𝟙 A) :
    sumCoevaluation i i' ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ sumEvaluation q q' =
      (λ_ A).hom ≫ (ρ_ A).inv := by
  classical
  have key : ∀ l, (η_ (T l) (T' l) ≫ (i l ⊗ₘ i' l)) ▷ A ≫ (α_ _ _ _).hom ≫
      A ◁ sumEvaluation q q' = (λ_ A).hom ≫ q l ≫ i l ≫ (ρ_ A).inv := by
    intro l
    rw [sumEvaluation, whiskerLeft_sum, Preadditive.comp_sum,
      Preadditive.comp_sum, Finset.sum_eq_single l]
    · rw [sumCoevaluation_sumEvaluation_term i q i' q' hiq' hiq'0, if_pos rfl]
    · intro m _ hm
      rw [sumCoevaluation_sumEvaluation_term i q i' q' hiq' hiq'0, if_neg (Ne.symm hm)]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [sumCoevaluation, sum_whiskerRight, Preadditive.sum_comp,
    Finset.sum_congr rfl fun l _ => key l]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, hqi, Category.comp_id]

/-- The second zigzag identity of the sum of pairings. -/
theorem sumEvaluation_sumCoevaluation
    (hiq : ∀ j, i j ≫ q j = 𝟙 _) (hiq0 : ∀ j k, j ≠ k → i j ≫ q k = 0)
    (hqi' : ∑ j, q' j ≫ i' j = 𝟙 A') :
    A' ◁ sumCoevaluation i i' ≫ (α_ _ _ _).inv ≫ sumEvaluation q q' ▷ A' =
      (ρ_ A').hom ≫ (λ_ A').inv := by
  classical
  have key : ∀ l, A' ◁ (η_ (T l) (T' l) ≫ (i l ⊗ₘ i' l)) ≫ (α_ _ _ _).inv ≫
      sumEvaluation q q' ▷ A' = (ρ_ A').hom ≫ q' l ≫ i' l ≫ (λ_ A').inv := by
    intro l
    rw [sumEvaluation, sum_whiskerRight, Preadditive.comp_sum,
      Preadditive.comp_sum, Finset.sum_eq_single l]
    · rw [sumEvaluation_sumCoevaluation_term i q i' q' hiq hiq0, if_pos rfl]
    · intro m _ hm
      rw [sumEvaluation_sumCoevaluation_term i q i' q' hiq hiq0, if_neg (Ne.symm hm)]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [sumCoevaluation, whiskerLeft_sum, Preadditive.sum_comp,
    Finset.sum_congr rfl fun l _ => key l]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, hqi', Category.comp_id]

/-- The exact pairing of two objects, each decomposed into summands by inclusions and projections,
given by exact pairings of the summands. -/
@[instance_reducible]
def exactPairingOfSum (hiq : ∀ j, i j ≫ q j = 𝟙 _) (hiq0 : ∀ j k, j ≠ k → i j ≫ q k = 0)
    (hqi : ∑ j, q j ≫ i j = 𝟙 A) (hiq' : ∀ j, i' j ≫ q' j = 𝟙 _)
    (hiq'0 : ∀ j k, j ≠ k → i' j ≫ q' k = 0) (hqi' : ∑ j, q' j ≫ i' j = 𝟙 A') :
    ExactPairing A A' where
  coevaluation' := sumCoevaluation i i'
  evaluation' := sumEvaluation q q'
  coevaluation_evaluation' := sumEvaluation_sumCoevaluation i q i' q' hiq hiq0 hqi'
  evaluation_coevaluation' := sumCoevaluation_sumEvaluation i q i' q' hiq' hiq'0 hqi

end TensorCat
