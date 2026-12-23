import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals from one of the two zigzag identities

If maps `η : 1 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 1` satisfy the zigzag identity on `X`, then the other
zigzag is an idempotent of `Y`, and a direct summand cut out by it is a dual of `X`. In
particular direct summands of objects with duals have duals where idempotents split.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [IsIdempotentComplete C]

/-- A zigzag identity on `X` alone gives a right dual of `X`. -/
theorem exists_exactPairing_of_zigzag {X Y : C} (η : 𝟙_ C ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ C)
    (h : η ▷ X ⊗≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv) :
    ∃ Z : C, Nonempty (ExactPairing X Z) := by
  set e : Y ⟶ Y := (ρ_ Y).inv ≫ (Y ◁ η ⊗≫ ε ▷ Y) ≫ (λ_ Y).hom with he
  have hε : e ▷ X ≫ ε = ε := by
    calc e ▷ X ≫ ε = 𝟙 _ ⊗≫ Y ◁ η ▷ X ⊗≫ (ε ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε) ⊗≫ 𝟙 _ := by
          rw [he]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (η ▷ X ⊗≫ X ◁ ε) ⊗≫ ε ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = ε := by rw [h]; monoidal
  have hidem : e ≫ e = e := by
    calc e ≫ e = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ Y ◁ η) ⊗≫ ε ▷ Y ⊗≫ 𝟙 _ := by
          nth_rewrite 2 [he]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ η ⊗≫ (e ▷ X ≫ ε) ▷ Y ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = e := by rw [hε, he]; monoidal
  obtain ⟨Z, s, p, hsp, hps⟩ := IsIdempotentComplete.idempotents_split Y e hidem
  refine ⟨Z, ⟨{
    coevaluation' := η ≫ X ◁ p
    evaluation' := s ▷ X ≫ ε
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · calc _ = 𝟙 _ ⊗≫ Z ◁ η ⊗≫ ((Z ⊗ X) ◁ p ≫ (s ▷ X ≫ ε) ▷ Z) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Z ◁ η ≫ s ▷ (X ⊗ Y)) ⊗≫ ε ▷ Y ⊗≫ p ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (s ≫ e ≫ p) ⊗≫ 𝟙 _ := by rw [whisker_exchange, he]; monoidal
      _ = _ := by rw [← hps, Category.assoc, reassoc_of% hsp, hsp]; monoidal
  · calc _ = 𝟙 _ ⊗≫ η ▷ X ⊗≫ X ◁ ((p ≫ s) ▷ X ≫ ε) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η ▷ X ⊗≫ X ◁ ε) ⊗≫ 𝟙 _ := by rw [hps, hε]; monoidal
      _ = _ := by rw [h]; monoidal

/-- A zigzag identity on `X` alone gives a left dual of `X`. -/
theorem exists_exactPairing_of_zigzag' {X Y : C} (η : 𝟙_ C ⟶ Y ⊗ X) (ε : X ⊗ Y ⟶ 𝟙_ C)
    (h : X ◁ η ⊗≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) :
    ∃ Z : C, Nonempty (ExactPairing Z X) := by
  set e : Y ⟶ Y := (λ_ Y).inv ≫ (η ▷ Y ⊗≫ Y ◁ ε) ≫ (ρ_ Y).hom with he
  have hε : X ◁ e ≫ ε = ε := by
    calc X ◁ e ≫ ε = 𝟙 _ ⊗≫ X ◁ η ▷ Y ⊗≫ ((X ⊗ Y) ◁ ε ≫ ε ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [he]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η ⊗≫ ε ▷ X) ▷ Y ⊗≫ 𝟙_ C ◁ ε ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = ε := by rw [h]; monoidal
  have hidem : e ≫ e = e := by
    calc e ≫ e = 𝟙 _ ⊗≫ (𝟙_ C ◁ e ≫ η ▷ Y) ⊗≫ Y ◁ ε ⊗≫ 𝟙 _ := by
          nth_rewrite 2 [he]; monoidal
      _ = 𝟙 _ ⊗≫ η ▷ Y ⊗≫ Y ◁ (X ◁ e ≫ ε) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = e := by rw [hε, he]; monoidal
  obtain ⟨Z, s, p, hsp, hps⟩ := IsIdempotentComplete.idempotents_split Y e hidem
  refine ⟨Z, ⟨{
    coevaluation' := η ≫ p ▷ X
    evaluation' := X ◁ s ≫ ε
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · calc _ = 𝟙 _ ⊗≫ X ◁ η ⊗≫ (X ◁ (p ≫ s) ≫ ε) ▷ X ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η ⊗≫ ε ▷ X) ⊗≫ 𝟙 _ := by rw [hps, hε]; monoidal
      _ = _ := by rw [h]; monoidal
  · calc _ = 𝟙 _ ⊗≫ η ▷ Z ⊗≫ (p ▷ (X ⊗ Z) ≫ Z ◁ (X ◁ s ≫ ε)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η ▷ Z ≫ (Y ⊗ X) ◁ s) ⊗≫ Y ◁ ε ⊗≫ p ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (s ≫ e ≫ p) ⊗≫ 𝟙 _ := by rw [← whisker_exchange, he]; monoidal
      _ = _ := by rw [← hps, Category.assoc, reassoc_of% hsp, hsp]; monoidal

/-- A direct summand of an object with a right dual has one. -/
theorem exists_exactPairing_of_retract {A B X : C} [ExactPairing A B] (r : Retract X A) :
    ∃ Z : C, Nonempty (ExactPairing X Z) := by
  refine exists_exactPairing_of_zigzag (η_ A B ≫ r.r ▷ B) (B ◁ r.i ≫ ε_ A B) ?_
  calc _ = 𝟙 _ ⊗≫ η_ A B ▷ X ⊗≫ (r.r ▷ (B ⊗ X) ≫ X ◁ (B ◁ r.i ≫ ε_ A B)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ A B ▷ X ≫ (A ⊗ B) ◁ r.i) ⊗≫ A ◁ ε_ A B ⊗≫ r.r ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ r.i ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ⊗≫ r.r ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (r.i ≫ r.r) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = _ := by rw [r.retract]; monoidal

/-- A direct summand of an object with a left dual has one. -/
theorem exists_exactPairing_of_retract' {A B X : C} [ExactPairing B A] (r : Retract X A) :
    ∃ Z : C, Nonempty (ExactPairing Z X) := by
  refine exists_exactPairing_of_zigzag' (η_ B A ≫ B ◁ r.r) (r.i ▷ B ≫ ε_ B A) ?_
  calc _ = 𝟙 _ ⊗≫ X ◁ η_ B A ⊗≫ ((X ⊗ B) ◁ r.r ≫ (r.i ▷ B ≫ ε_ B A) ▷ X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ B A ≫ r.i ▷ (B ⊗ A)) ⊗≫ ε_ B A ▷ A ⊗≫ r.r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ r.i ⊗≫ (A ◁ η_ B A ⊗≫ ε_ B A ▷ A) ⊗≫ r.r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (r.i ≫ r.r) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = _ := by rw [r.retract]; monoidal

end Canon
