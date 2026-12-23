/-
Trivalent vertices with their legs bent, for arbitrary two-sided duals.
-/
import Canon.Lemmas.Pivotal.Trace

/-!
# Bending the legs of trivalent vertices

A vector `x : 𝟙 ⟶ A ⊗ (B ⊗ D)` gives, with the last leg bent down, a morphism
`D' ⟶ A ⊗ B` (`Pivotal.splitLast`), and, with the first leg carried round below to the last
place, a vector `𝟙 ⟶ B ⊗ (D ⊗ A)` (`Pivotal.rotateFirst`). The two morphisms `A' ⊗ D' ⟶ B` that
bend two legs of one vector agree (`Pivotal.lower_splitLast`). We also record how the bending of
`(f ▷ l) ≫ (i ◁ g)` moves from one strand to another, the step of the rotations of the
tetrahedral composite. No compatibility between the pairings is assumed.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vector `x` with its last leg bent down on the right. -/
def splitLast {A B D : C} (D' : C) [ExactPairing D' D] (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    D' ⟶ A ⊗ B :=
  (λ_ D').inv ≫ (x ≫ (α_ A B D).inv) ▷ D' ≫ (α_ (A ⊗ B) D D').hom ≫
    (A ⊗ B) ◁ ε_ D' D ≫ (ρ_ (A ⊗ B)).hom

/-- The vector `x` with its first leg bent down on the left. -/
def splitFirst {A W : C} (A' : C) [ExactPairing A A'] (x : 𝟙_ C ⟶ A ⊗ W) : A' ⟶ W :=
  (ρ_ A').inv ≫ A' ◁ x ≫ (α_ A' A W).inv ≫ ε_ A A' ▷ W ≫ (λ_ W).hom

/-- The vector `x` with its first leg carried round below to the last place. -/
def rotateFirst {A B D : C} (A' : C) [ExactPairing A A'] [ExactPairing A' A]
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) : 𝟙_ C ⟶ B ⊗ (D ⊗ A) :=
  η_ A' A ≫ splitFirst A' x ▷ A ≫ (α_ B D A).hom

/-- Bending down the leg that was carried round gives back the bend on the left. -/
theorem splitLast_rotateFirst {A B D : C} (A' : C) [ExactPairing A A'] [ExactPairing A' A]
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) : splitLast A' (rotateFirst A' x) = splitFirst A' x := by
  dsimp only [splitLast, rotateFirst]
  generalize splitFirst A' x = T
  calc
    _ = 𝟙 _ ⊗≫ η_ A' A ▷ A' ⊗≫ (T ▷ (A ⊗ A') ≫ (B ⊗ D) ◁ ε_ A' A) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ A' A ▷ A' ⊗≫ A' ◁ ε_ A' A) ⊗≫ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The two ways of bending the first and the last leg of a vector agree. -/
theorem lower_splitLast {A B D : C} (A' D' : C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing D' D] (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    (tensorLeftHomEquiv D' A A' B).symm (splitLast D' x) =
      (tensorRightHomEquiv A' D' D B).symm (splitLast A' (rotateFirst A' x)) := by
  rw [splitLast_rotateFirst]
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_symm_mk, splitLast, splitFirst]
  calc
    _ = 𝟙 _ ⊗≫ A' ◁ (x ▷ D') ⊗≫
          ((A' ⊗ A) ◁ (B ◁ ε_ D' D) ≫ ε_ A A' ▷ (B ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A right partial trace is a raised morphism followed by a lowered one. -/
theorem rightPartialTrace_comp_eq {A B X V : C} (B' : C) [ExactPairing B B'] [ExactPairing B' B]
    (q : V ⊗ B ⟶ X) (f : X ⟶ A ⊗ B) :
    rightPartialTrace B B' (q ≫ f) =
      tensorRightHomEquiv V B B' X q ≫ (tensorRightHomEquiv X B' B A).symm f := by
  dsimp only [rightPartialTrace, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  simp

/-- A left partial trace is a raised morphism followed by a lowered one. -/
theorem leftPartialTrace_comp_eq {A B X V : C} (A' : C) [ExactPairing A A'] [ExactPairing A' A]
    (q : A ⊗ V ⟶ X) (f : X ⟶ A ⊗ B) :
    leftPartialTrace A A' (q ≫ f) =
      tensorLeftHomEquiv V A' A X q ≫ (tensorLeftHomEquiv X A A' B).symm f := by
  dsimp only [leftPartialTrace, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  simp

variable {i j e l m n : C}

/-- Raising `e` in `(f₂ ▷ l) ≫ (i ◁ f₃)` gives the turned `f₂` after the raised `f₃`. -/
theorem raiseLeft_zigzag (e' j' : C) [ExactPairing e' e] [ExactPairing j' j]
    (f₂ : e ⟶ i ⊗ j) (f₃ : j ⊗ l ⟶ n) :
    tensorLeftHomEquiv l e' e (i ⊗ n) (f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ f₃) =
      tensorLeftHomEquiv l j' j n f₃ ≫
        tensorLeftHomEquiv j' e' e i ((tensorRightHomEquiv e j' j i).symm f₂) ▷ n ≫
        (α_ e' i n).hom := by
  dsimp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  symm
  calc
    _ = 𝟙 _ ⊗≫ η_ j' j ▷ l ⊗≫
          (𝟙_ C ◁ (j' ◁ f₃) ≫ η_ e' e ▷ (j' ⊗ n)) ⊗≫
          e' ◁ (f₂ ▷ j' ▷ n) ⊗≫ e' ◁ (i ◁ ε_ j' j ▷ n) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η_ j' j ▷ l) ≫ η_ e' e ▷ ((j' ⊗ j) ⊗ l)) ⊗≫
          e' ◁ (e ◁ (j' ◁ f₃) ≫ f₂ ▷ (j' ⊗ n)) ⊗≫
          e' ◁ (i ◁ ε_ j' j ▷ n) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ e' e ▷ l ⊗≫
          e' ◁ (e ◁ (η_ j' j ▷ l) ≫ f₂ ▷ ((j' ⊗ j) ⊗ l)) ⊗≫
          e' ◁ (i ◁ ((j ⊗ j') ◁ f₃ ≫ ε_ j' j ▷ n)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ e' e ▷ l ⊗≫ e' ◁ (f₂ ▷ l) ⊗≫
          e' ◁ (i ◁ ((j ◁ η_ j' j ⊗≫ ε_ j' j ▷ j) ▷ l)) ⊗≫
          e' ◁ (i ◁ f₃) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Raising `l` in `(f₂ ▷ l) ≫ (i ◁ f₃)`. -/
theorem raiseRight_zigzag (l' : C) [ExactPairing l l'] (f₂ : e ⟶ i ⊗ j) (f₃ : j ⊗ l ⟶ n) :
    tensorRightHomEquiv e l l' (i ⊗ n) (f₂ ▷ l ≫ (α_ i j l).hom ≫ i ◁ f₃) =
      f₂ ≫ i ◁ tensorRightHomEquiv j l l' n f₃ ≫ (α_ i n l').inv := by
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (e ◁ η_ l l' ≫ f₂ ▷ (l ⊗ l')) ⊗≫ i ◁ (f₃ ▷ l') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- Raising `i` in a composite `(i ◁ g) ≫ (f₄ ▷ l') ≫ h`. -/
theorem raiseLeft_slide (i' : C) [ExactPairing i' i] {l' X : C} (g : j ⟶ n ⊗ l')
    (f₄ : i ⊗ n ⟶ m) (h : m ⊗ l' ⟶ X) :
    tensorLeftHomEquiv j i' i X (i ◁ g ≫ (α_ i n l').inv ≫ f₄ ▷ l' ≫ h) =
      g ≫ tensorLeftHomEquiv n i' i m f₄ ▷ l' ≫ (α_ i' m l').hom ≫ i' ◁ h := by
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (η_ i' i ▷ j ≫ (i' ⊗ i) ◁ g) ⊗≫ i' ◁ (f₄ ▷ l') ⊗≫ i' ◁ h := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end Pivotal
