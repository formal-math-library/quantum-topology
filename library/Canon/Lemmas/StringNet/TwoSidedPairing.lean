import Canon.Lemmas.StringNet.WordPairing

/-!
# The pairing of the words of a 2-cell with two sides

A 2-cell with two sides, labelled by an object and its dual, has the coevaluation as a colour on
either side, and the nested evaluations pair the two coevaluations to the trace of the identity.

## Main results

* `StringNet.twoSided_pairing`: the pairing is the right trace of the identity.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two nested caps after two coevaluations of the inner pairing: one of them is straightened. -/
theorem coevaluation_nestCap {A B : C} [ExactPairing A B] (e : A ⊗ B ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (η_ A B ⊗ₘ η_ A B) ≫ nestCap (ε_ A B) e = η_ A B ≫ e := by
  simp only [nestCap, tensorHom_def]
  calc
    _ = η_ A B ⊗≫ ((A ⊗ B) ◁ η_ A B) ⊗≫ A ◁ (ε_ A B ▷ B) ⊗≫ e := by
      monoidal
    _ = η_ A B ⊗≫ A ◁ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ⊗≫ e := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

variable [RightRigidCategory C]

/-- The coevaluation, as a colour of the word of an object and its dual. -/
def twoSidedColour (A : C) : 𝟙_ C ⟶ listObj (fun b => signed b A) [true, false] :=
  η_ A (Aᘁ : C) ≫ A ◁ (ρ_ (Aᘁ : C)).inv

/-- The coevaluation paired with itself by nested caps that begin with the evaluation is the
coevaluation followed by the outer cap. -/
theorem twoSidedColour_pairing (A : C) (p : ∀ b, ExactPairing (signed b A) (signed (!b) A))
    (hp : (p true).evaluation = ε_ A (Aᘁ : C)) :
    (λ_ (𝟙_ C)).inv ≫ (twoSidedColour A ⊗ₘ twoSidedColour A) ≫
        wordEval (fun b => signed b A) (fun b => signed (!b) A) p [true, false] =
      η_ A (Aᘁ : C) ≫ (@ExactPairing.evaluation _ _ _ (Aᘁ : C) A (p false)) := by
  refine Eq.trans ?_ (coevaluation_nestCap (@ExactPairing.evaluation _ _ _ (Aᘁ : C) A (p false)))
  rw [wordEval_cons, wordEval_cons, hp]
  change (λ_ (𝟙_ C)).inv ≫ ((η_ A (Aᘁ : C) ≫ A ◁ (ρ_ (Aᘁ : C)).inv) ⊗ₘ
      (η_ A (Aᘁ : C) ≫ A ◁ (ρ_ (Aᘁ : C)).inv)) ≫
    (𝟙 (A ⊗ ((Aᘁ : C) ⊗ 𝟙_ C)) ≫ (A ◁ (λ_ ((Aᘁ : C) ⊗ 𝟙_ C)).inv ≫
          (α_ A (𝟙_ C) ((Aᘁ : C) ⊗ 𝟙_ C)).inv) ≫ (A ⊗ 𝟙_ C) ◁ (ρ_ (Aᘁ : C)).hom) ▷
        (A ⊗ ((Aᘁ : C) ⊗ 𝟙_ C)) ≫
      nestCap (ε_ A (Aᘁ : C)) ((𝟙 (A ⊗ 𝟙_ C) ≫ (λ_ (A ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ A).hom) ▷
        ((Aᘁ : C) ⊗ 𝟙_ C) ≫ nestCap (@ExactPairing.evaluation _ _ _ (Aᘁ : C) A (p false))
          (ρ_ (𝟙_ C)).hom) = _
  simp only [nestCap, tensorHom_def]
  monoidal

variable [PivotalCategoryB C]

/-- The coevaluation paired with itself by the nested evaluations gives the right trace of the
identity, through the evaluation of the pivotal structure. -/
theorem twoSided_pairing (A : C) :
    (λ_ (𝟙_ C)).inv ≫ (twoSidedColour A ⊗ₘ twoSidedColour A) ≫
        wordEval (fun b => signed b A) (fun b => signed (!b) A) (fun b => signedDuality b A)
          [true, false] =
      rightTrace (𝟙 A) := by
  rw [twoSidedColour_pairing A _ rfl]
  change η_ A (Aᘁ : C) ≫ pivotalEvaluation A = _
  simp [rightTrace, pivotalEvaluation]

end StringNet
