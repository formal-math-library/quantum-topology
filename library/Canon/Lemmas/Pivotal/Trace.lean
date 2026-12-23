/-
Traces and partial traces with respect to two-sided duals.
-/
import Canon.Lemmas.Pivotal.Mates

/-!
# Traces and partial traces for two-sided duals

Let `X'` be a two-sided dual of `X`: `ExactPairing X X'` and `ExactPairing X' X`.

* `Pivotal.rightTrace X X' f = η_ X X' ≫ f ▷ X' ≫ ε_ X' X`: the loop closes on the right of `X`,
  the dual being the right tensor factor (the right trace of Barrett–Westbury; EGNO (4.8)
  calls this shape the left quantum trace, the pivotal isomorphism being absorbed into the
  second pairing).
* `Pivotal.leftTrace X X' f = η_ X' X ≫ X' ◁ f ≫ ε_ X X'`: the loop closes on the left.
* `Pivotal.rightPartialTrace X X' h : V ⟶ W` for `h : V ⊗ X ⟶ W ⊗ X` closes the `X` strand on
  the right; `Pivotal.leftPartialTrace X X' h : V ⟶ W` for `h : X ⊗ V ⟶ X ⊗ W` closes it on
  the left.

All values of traces are endomorphisms of the unit object. The lemmas: a trace over a tensor
product (with the tensor pairings of Mathlib's `ExactPairing.tensor`) is an iterated trace;
partial traces are natural in the untraced strand; they are cyclic in the traced strand for
morphisms whose mates agree (`Pivotal.MatesAgree`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right trace of `f : X ⟶ X` with respect to a two-sided dual `X'`:
`𝟙 ⟶ X ⊗ X' ⟶ X ⊗ X' ⟶ 𝟙`. -/
def rightTrace (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X X' ≫ f ▷ X' ≫ ε_ X' X

/-- The left trace of `f : X ⟶ X` with respect to a two-sided dual `X'`:
`𝟙 ⟶ X' ⊗ X ⟶ X' ⊗ X ⟶ 𝟙`. -/
def leftTrace (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X' X ≫ X' ◁ f ≫ ε_ X X'

/-- The partial trace over the right tensor factor `X` of `h : V ⊗ X ⟶ W ⊗ X`. -/
def rightPartialTrace (X X' : C) [ExactPairing X X'] [ExactPairing X' X] {V W : C}
    (h : V ⊗ X ⟶ W ⊗ X) : V ⟶ W :=
  (ρ_ V).inv ≫ V ◁ η_ X X' ≫ (α_ V X X').inv ≫ h ▷ X' ≫ (α_ W X X').hom ≫ W ◁ ε_ X' X ≫
    (ρ_ W).hom

/-- The partial trace over the left tensor factor `X` of `h : X ⊗ V ⟶ X ⊗ W`. -/
def leftPartialTrace (X X' : C) [ExactPairing X X'] [ExactPairing X' X] {V W : C}
    (h : X ⊗ V ⟶ X ⊗ W) : V ⟶ W :=
  (λ_ V).inv ≫ η_ X' X ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ h ≫ (α_ X' X W).inv ≫ ε_ X X' ▷ W ≫
    (λ_ W).hom

section

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- The right trace on `V ⊗ X`, for the tensor pairings, is the right trace on `V` of the
partial trace over `X`. -/
theorem rightTrace_tensor {V V' : C} [ExactPairing V V'] [ExactPairing V' V]
    (h : V ⊗ X ⟶ V ⊗ X) :
    rightTrace (V ⊗ X) (X' ⊗ V') h = rightTrace V V' (rightPartialTrace X X' h) := by
  dsimp only [rightTrace, rightPartialTrace]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

/-- The left trace on `X ⊗ V`, for the tensor pairings, is the left trace on `V` of the
partial trace over `X`. -/
theorem leftTrace_tensor {V V' : C} [ExactPairing V V'] [ExactPairing V' V]
    (h : X ⊗ V ⟶ X ⊗ V) :
    leftTrace (X ⊗ V) (V' ⊗ X') h = leftTrace V V' (leftPartialTrace X X' h) := by
  dsimp only [leftTrace, leftPartialTrace]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

/-- The right partial trace commutes with precomposition on the untraced strand. -/
theorem rightPartialTrace_comp_left {U V W : C} (g : U ⟶ V) (h : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace X X' (g ▷ X ≫ h) = g ≫ rightPartialTrace X X' h := by
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (U ◁ η_ X X' ≫ g ▷ (X ⊗ X')) ⊗≫ h ▷ X' ⊗≫ W ◁ ε_ X' X ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The right partial trace commutes with postcomposition on the untraced strand. -/
theorem rightPartialTrace_comp_right {U V W : C} (h : V ⊗ X ⟶ W ⊗ X) (g : W ⟶ U) :
    rightPartialTrace X X' (h ≫ g ▷ X) = rightPartialTrace X X' h ≫ g := by
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ X X' ⊗≫ h ▷ X' ⊗≫ (g ▷ (X ⊗ X') ≫ U ◁ ε_ X' X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The left partial trace commutes with precomposition on the untraced strand. -/
theorem leftPartialTrace_comp_left {U V W : C} (g : U ⟶ V) (h : X ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (X ◁ g ≫ h) = g ≫ leftPartialTrace X X' h := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X ▷ U ≫ (X' ⊗ X) ◁ g) ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The left partial trace commutes with postcomposition on the untraced strand. -/
theorem leftPartialTrace_comp_right {U V W : C} (h : X ⊗ V ⟶ X ⊗ W) (g : W ⟶ U) :
    leftPartialTrace X X' (h ≫ X ◁ g) = leftPartialTrace X X' h ≫ g := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ V ⊗≫ X' ◁ h ⊗≫ ((X' ⊗ X) ◁ g ≫ ε_ X X' ▷ U) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The right partial trace over `X ⊗ Y`, for the tensor pairings, is the iterated partial
trace: first over `Y`, then over `X`. -/
theorem rightPartialTrace_tensor {V W : C} (h : V ⊗ (X ⊗ Y) ⟶ W ⊗ (X ⊗ Y)) :
    rightPartialTrace (X ⊗ Y) (Y' ⊗ X') h =
      rightPartialTrace X X' (rightPartialTrace Y Y' ((α_ V X Y).hom ≫ h ≫ (α_ W X Y).inv)) := by
  dsimp only [rightPartialTrace]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

/-- The left partial trace over `X ⊗ Y`, for the tensor pairings, is the iterated partial
trace: first over `X`, then over `Y`. -/
theorem leftPartialTrace_tensor {V W : C} (h : (X ⊗ Y) ⊗ V ⟶ (X ⊗ Y) ⊗ W) :
    leftPartialTrace (X ⊗ Y) (Y' ⊗ X') h =
      leftPartialTrace Y Y' (leftPartialTrace X X' ((α_ X Y V).inv ≫ h ≫ (α_ X Y W).hom)) := by
  dsimp only [leftPartialTrace]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

/-- The right partial trace of a morphism whiskered on the left by a bystander `Z`. -/
theorem rightPartialTrace_whiskerLeft {V W : C} (Z : C) (a : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace X X' ((α_ Z V X).hom ≫ Z ◁ a ≫ (α_ Z W X).inv) =
      Z ◁ rightPartialTrace X X' a := by
  dsimp only [rightPartialTrace]
  monoidal

/-- The left partial trace of a morphism whiskered on the right by a bystander `Z`. -/
theorem leftPartialTrace_whiskerRight {V W : C} (a : X ⊗ V ⟶ X ⊗ W) (Z : C) :
    leftPartialTrace X X' ((α_ X V Z).inv ≫ a ▷ Z ≫ (α_ X W Z).hom) =
      leftPartialTrace X X' a ▷ Z := by
  dsimp only [leftPartialTrace]
  monoidal

/-- Cyclicity of the right partial trace in the traced strand: a morphism `p : X ⟶ Y` whose
mates agree may be moved from the bottom of the `X` strand to the top. -/
theorem rightPartialTrace_cyclic {V W : C} (p : X ⟶ Y) (hp : MatesAgree X X' Y Y' p)
    (h : V ⊗ Y ⟶ W ⊗ X) :
    rightPartialTrace X X' (V ◁ p ≫ h) = rightPartialTrace Y Y' (h ≫ W ◁ p) := by
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (η_ X X' ≫ p ▷ X') ⊗≫ h ▷ X' ⊗≫ W ◁ ε_ X' X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ (V ⊗ Y) ◁ rightMate X X' Y Y' p ⊗≫ h ▷ X' ⊗≫
          W ◁ ε_ X' X ⊗≫ 𝟙 _ := by
      rw [← coevaluation_rightMate X X' Y Y' p]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ ((V ⊗ Y) ◁ rightMate X X' Y Y' p ≫ h ▷ X') ⊗≫
          W ◁ ε_ X' X ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ h ▷ Y' ⊗≫ W ◁ (X ◁ leftMate X X' Y Y' p ≫ ε_ X' X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hp]; monoidal
    _ = _ := by rw [leftMate_evaluation X X' Y Y' p]; monoidal

/-- Cyclicity of the left partial trace in the traced strand. -/
theorem leftPartialTrace_cyclic {V W : C} (p : X ⟶ Y) (hp : MatesAgree X X' Y Y' p)
    (h : Y ⊗ V ⟶ X ⊗ W) :
    leftPartialTrace X X' (p ▷ V ≫ h) = leftPartialTrace Y Y' (h ≫ p ▷ W) := by
  dsimp only [leftPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X ≫ X' ◁ p) ▷ V ⊗≫ X' ◁ h ⊗≫ ε_ X X' ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ V ⊗≫ leftMate X X' Y Y' p ▷ (Y ⊗ V) ⊗≫ X' ◁ h ⊗≫
          ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      rw [← coevaluation_leftMate X X' Y Y' p]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ V ⊗≫ (leftMate X X' Y Y' p ▷ (Y ⊗ V) ≫ X' ◁ h) ⊗≫
          ε_ X X' ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ Y' Y ▷ V ⊗≫ Y' ◁ h ⊗≫ (rightMate X X' Y Y' p ▷ X ≫ ε_ X X') ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← hp]; monoidal
    _ = _ := by rw [rightMate_evaluation X X' Y Y' p]; monoidal

/-- Cyclicity of the right trace: `tr (f ≫ g) = tr (g ≫ f)` when the mates of `f` agree. -/
theorem rightTrace_cyclic (f : X ⟶ Y) (hf : MatesAgree X X' Y Y' f) (g : Y ⟶ X) :
    rightTrace X X' (f ≫ g) = rightTrace Y Y' (g ≫ f) := by
  dsimp only [rightTrace]
  calc
    _ = (η_ X X' ≫ f ▷ X') ≫ g ▷ X' ≫ ε_ X' X := by simp
    _ = η_ Y Y' ≫ (Y ◁ rightMate X X' Y Y' f ≫ g ▷ X') ≫ ε_ X' X := by
      rw [← coevaluation_rightMate X X' Y Y' f]; simp
    _ = η_ Y Y' ≫ g ▷ Y' ≫ (X ◁ leftMate X X' Y Y' f ≫ ε_ X' X) := by
      rw [whisker_exchange, hf]; simp
    _ = _ := by rw [leftMate_evaluation X X' Y Y' f]; simp

/-- Cyclicity of the left trace: `tr (f ≫ g) = tr (g ≫ f)` when the mates of `f` agree. -/
theorem leftTrace_cyclic (f : X ⟶ Y) (hf : MatesAgree X X' Y Y' f) (g : Y ⟶ X) :
    leftTrace X X' (f ≫ g) = leftTrace Y Y' (g ≫ f) := by
  dsimp only [leftTrace]
  calc
    _ = (η_ X' X ≫ X' ◁ f) ≫ X' ◁ g ≫ ε_ X X' := by simp
    _ = η_ Y' Y ≫ (leftMate X X' Y Y' f ▷ Y ≫ X' ◁ g) ≫ ε_ X X' := by
      rw [← coevaluation_leftMate X X' Y Y' f]; simp
    _ = η_ Y' Y ≫ Y' ◁ g ≫ (rightMate X X' Y Y' f ▷ X ≫ ε_ X X') := by
      rw [← whisker_exchange, ← hf]; simp
    _ = _ := by rw [rightMate_evaluation X X' Y Y' f]; simp

/-- The right trace of the right mate of an endomorphism, on the dual object (whose two-sided
dual is `X`), is the left trace of the endomorphism. -/
theorem rightTrace_rightMate (f : X ⟶ X) :
    rightTrace X' X (rightMate X X' X X' f) = leftTrace X X' f := by
  dsimp only [rightTrace, leftTrace]
  rw [rightMate_evaluation X X' X X' f]

/-- The left trace of the left mate of an endomorphism, on the dual object, is the right trace
of the endomorphism. -/
theorem leftTrace_leftMate (f : X ⟶ X) :
    leftTrace X' X (leftMate X X' X X' f) = rightTrace X X' f := by
  dsimp only [rightTrace, leftTrace]
  rw [leftMate_evaluation X X' X X' f]

end

section

variable (X X' X'' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing X X'']
  [ExactPairing X'' X]

/-- The right trace does not depend on the two-sided dual: two duals `X'`, `X''` of `X` for
which the two mates of the identity of `X` agree give the same trace. -/
theorem rightTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) (f : X ⟶ X) :
    rightTrace X X' f = rightTrace X X'' f := by
  simpa using rightTrace_cyclic X X' X X'' (𝟙 X) h f

/-- The left trace does not depend on the two-sided dual, in the same sense. -/
theorem leftTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) (f : X ⟶ X) :
    leftTrace X X' f = leftTrace X X'' f := by
  simpa using leftTrace_cyclic X X' X X'' (𝟙 X) h f

/-- The right partial trace does not depend on the two-sided dual, in the same sense. -/
theorem rightPartialTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) {V W : C}
    (g : V ⊗ X ⟶ W ⊗ X) : rightPartialTrace X X' g = rightPartialTrace X X'' g := by
  simpa using rightPartialTrace_cyclic X X' X X'' (𝟙 X) h g

/-- The left partial trace does not depend on the two-sided dual, in the same sense. -/
theorem leftPartialTrace_eq_of_matesAgree (h : MatesAgree X X' X X'' (𝟙 X)) {V W : C}
    (g : X ⊗ V ⟶ X ⊗ W) : leftPartialTrace X X' g = leftPartialTrace X X'' g := by
  simpa using leftPartialTrace_cyclic X X' X X'' (𝟙 X) h g

end

section

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The partial trace of a tensor product `f ⊗ g` over the second factor is `f` followed by
the trace of `g`, an endomorphism of the unit object acting on the right. -/
theorem rightPartialTrace_tensorHom {V W : C} (f : V ⟶ W) (g : X ⟶ X) :
    rightPartialTrace X X' (f ⊗ₘ g) =
      f ≫ (ρ_ W).inv ≫ W ◁ rightTrace X X' g ≫ (ρ_ W).hom := by
  dsimp only [rightPartialTrace, rightTrace]
  rw [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (V ◁ η_ X X' ≫ f ▷ (X ⊗ X')) ⊗≫ W ◁ g ▷ X' ⊗≫ W ◁ ε_ X' X ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The right trace of an endomorphism followed by an endomorphism `s` of the unit object
acting on the left is the trace followed by `s`. -/
theorem rightTrace_comp_leftUnitor_conj (f : X ⟶ X) (s : 𝟙_ C ⟶ 𝟙_ C) :
    rightTrace X X' (f ≫ (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom) = rightTrace X X' f ≫ s := by
  dsimp only [rightTrace]
  calc
    _ = η_ X X' ≫ f ▷ X' ⊗≫ (s ▷ (X ⊗ X') ≫ 𝟙_ C ◁ ε_ X' X) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end

end Pivotal
