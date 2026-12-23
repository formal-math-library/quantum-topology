/-
Minima closed by the functionals of vectors.
-/
import Canon.Lemmas.TensorCat.Shadow.Caps

/-!
# Minima closed by functionals

A vector gives a functional on the other end of a cap, from either side, and closing one end of a
minimum by it gives the vector back.  The letter H, five minima closed on its two bundles of
three, gives the two vectors joined along the bar.

## Main definitions

* `TensorCat.Shadow.vectorLeft`, `TensorCat.Shadow.vectorRight`: a vector as a functional.

## Main results

* `TensorCat.Shadow.vectorLeft_eq_vectorRight`: the two sides differ by turning the cap.
* `TensorCat.Shadow.cup_comp_vectorRight`, `TensorCat.Shadow.bar_comp_vectors`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The functional of a vector at the left end of a cap. -/
def vectorLeft {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A) : B ⟶ 𝟙_ C :=
  (λ_ B).inv ≫ f ▷ B ≫ c

/-- The functional of a vector at the right end of a cap. -/
def vectorRight {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ B) : A ⟶ 𝟙_ C :=
  (ρ_ A).inv ≫ A ◁ g ≫ c

/-- A vector followed by the functional of another is their pairing. -/
theorem comp_vectorLeft {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    g ≫ vectorLeft c f = pairVectors c f g := by
  simp only [vectorLeft, pairVectors, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ f ▷ B) ⊗≫ c := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A minimum with its right end closed by a vector is the vector. -/
theorem cup_comp_vectorRight {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) (c : B ⊗ A ⟶ 𝟙_ C)
    (h : η ▷ A ⊗≫ A ◁ c = 𝟙 _ ⊗≫ 𝟙 A ⊗≫ 𝟙 _) (f : 𝟙_ C ⟶ A) :
    η ≫ A ◁ vectorRight c f ≫ (ρ_ A).hom = f := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (A ⊗ B) ◁ f) ⊗≫ A ◁ c ⊗≫ 𝟙 A := by
      simp only [vectorRight]; monoidal
    _ = f ⊗≫ (η ▷ A ⊗≫ A ◁ c) ⊗≫ 𝟙 A := by rw [← whisker_exchange]; monoidal
    _ = f := by rw [h]; monoidal

/-- A minimum with its left end closed by a vector is the vector. -/
theorem cup_comp_vectorLeft {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) (c : B ⊗ A ⟶ 𝟙_ C)
    (h : B ◁ η ⊗≫ c ▷ B = 𝟙 _ ⊗≫ 𝟙 B ⊗≫ 𝟙 _) (g : 𝟙_ C ⟶ B) :
    η ≫ vectorLeft c g ▷ B ≫ (λ_ B).hom = g := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ g ▷ (A ⊗ B)) ⊗≫ c ▷ B ⊗≫ 𝟙 B := by
      simp only [vectorLeft]; monoidal
    _ = g ⊗≫ (B ◁ η ⊗≫ c ▷ B) ⊗≫ 𝟙 B := by rw [whisker_exchange]; monoidal
    _ = g := by rw [h]; monoidal

/-- **The letter H closed at its two outer bundles**: minima from the first bundle to `P'`, from
`Q` to the last bundle and the bar over both, closed by two vectors, are the vectors joined along
the bar. -/
theorem bar_comp_vectors {M M' P P' Q Q' : C} (ηM : 𝟙_ C ⟶ M ⊗ M') (ηP : 𝟙_ C ⟶ P ⊗ P')
    (ηQ : 𝟙_ C ⟶ Q ⊗ Q') (cM : M' ⊗ M ⟶ 𝟙_ C) (cP : P' ⊗ P ⟶ 𝟙_ C) (cQ : Q' ⊗ Q ⟶ 𝟙_ C)
    (hM : M' ◁ ηM ⊗≫ cM ▷ M' = 𝟙 _ ⊗≫ 𝟙 M' ⊗≫ 𝟙 _)
    (hP : P' ◁ ηP ⊗≫ cP ▷ P' = 𝟙 _ ⊗≫ 𝟙 P' ⊗≫ 𝟙 _)
    (hQ : ηQ ▷ Q ⊗≫ Q ◁ cQ = 𝟙 _ ⊗≫ 𝟙 Q ⊗≫ 𝟙 _)
    (f : 𝟙_ C ⟶ P' ⊗ M') (g : 𝟙_ C ⟶ M ⊗ Q) :
    ηM ⊗≫ M ◁ ((λ_ (𝟙_ C)).inv ≫ (ηP ⊗ₘ ηQ)) ▷ M' ⊗≫
        (vectorLeft (nestCap cP cM) f ⊗ₘ
          ((P' ⊗ Q) ◁ vectorRight (nestCap cQ cM) g ≫ (ρ_ (P' ⊗ Q)).hom)) ⊗≫ 𝟙 (P' ⊗ Q) =
      (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ⊗≫ P' ◁ cM ▷ Q ⊗≫ 𝟙 (P' ⊗ Q) := by
  -- closing the right bundle takes away the last minimum
  have hR : ∀ X : C, (X ◁ ηQ) ▷ M' ⊗≫ (X ⊗ Q) ◁ vectorRight (nestCap cQ cM) g ⊗≫ 𝟙 (X ⊗ Q) =
      𝟙 _ ⊗≫ (X ⊗ M') ◁ g ⊗≫ X ◁ cM ▷ Q ⊗≫ 𝟙 (X ⊗ Q) := by
    intro X
    calc
      _ = 𝟙 _ ⊗≫ X ◁ ((ηQ ▷ (M' ⊗ 𝟙_ C)) ≫ (Q ⊗ Q') ◁ (M' ◁ g)) ⊗≫
            X ◁ (Q ◁ Q' ◁ cM ▷ Q) ⊗≫ X ◁ Q ◁ cQ ⊗≫ 𝟙 (X ⊗ Q) := by
        simp only [vectorRight, nestCap]; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ M') ◁ g ⊗≫ X ◁ (ηQ ▷ ((M' ⊗ M) ⊗ Q) ≫ (Q ⊗ Q') ◁ (cM ▷ Q)) ⊗≫
            X ◁ Q ◁ cQ ⊗≫ 𝟙 (X ⊗ Q) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ M') ◁ g ⊗≫ X ◁ cM ▷ Q ⊗≫ X ◁ (ηQ ▷ Q ⊗≫ Q ◁ cQ) ⊗≫ 𝟙 (X ⊗ Q) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [hQ]; monoidal
  -- closing the left bundle takes away the first and the bar
  have hL : ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫ vectorLeft (nestCap cP cM) f ▷ (P' ⊗ M') ⊗≫
      𝟙 (P' ⊗ M') = f := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ηM ≫ f ▷ (M ⊗ M')) ⊗≫ ((P' ⊗ M') ⊗ M) ◁ ηP ▷ M' ⊗≫
            (P' ◁ cM ▷ P) ▷ (P' ⊗ M') ⊗≫ cP ▷ (P' ⊗ M') ⊗≫ 𝟙 (P' ⊗ M') := by
        calc
          _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ ηM ⊗≫ (𝟙_ C ◁ (M ◁ ηP ▷ M') ≫ f ▷ (M ⊗ (P ⊗ P') ⊗ M')) ⊗≫
                (P' ◁ cM ▷ P) ▷ (P' ⊗ M') ⊗≫ cP ▷ (P' ⊗ M') ⊗≫ 𝟙 (P' ⊗ M') := by
            simp only [vectorLeft, nestCap]; monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      _ = f ⊗≫ P' ◁ (M' ◁ ηM) ⊗≫ P' ◁ (((M' ⊗ M) ◁ ηP ≫ cM ▷ (P ⊗ P')) ▷ M') ⊗≫
            cP ▷ (P' ⊗ M') ⊗≫ 𝟙 (P' ⊗ M') := by
        rw [whisker_exchange]; monoidal
      _ = f ⊗≫ P' ◁ (M' ◁ ηM ⊗≫ cM ▷ M') ⊗≫ (P' ◁ ηP ⊗≫ cP ▷ P') ▷ M' ⊗≫ 𝟙 (P' ⊗ M') := by
        rw [whisker_exchange]; monoidal
      _ = f := by rw [hM, hP]; monoidal
  calc
    _ = ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫
          (((M ⊗ P) ⊗ P') ◁ ηQ) ▷ M' ⊗≫
          ((M ⊗ P) ⊗ (P' ⊗ Q)) ◁ vectorRight (nestCap cQ cM) g ⊗≫
            vectorLeft (nestCap cP cM) f ▷ (P' ⊗ Q) ⊗≫ 𝟙 (P' ⊗ Q) := by
      rw [tensorHom_def ηP ηQ, tensorHom_def']; monoidal
    _ = ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫ (((M ⊗ P) ⊗ P') ⊗ M') ◁ g ⊗≫ ((M ⊗ P) ⊗ P') ◁ cM ▷ Q ⊗≫
          vectorLeft (nestCap cP cM) f ▷ (P' ⊗ Q) ⊗≫ 𝟙 (P' ⊗ Q) := by
      have e : (((M ⊗ P) ⊗ P') ◁ ηQ) ▷ M' ⊗≫
          (((M ⊗ P) ⊗ P') ⊗ Q) ◁ vectorRight (nestCap cQ cM) g ⊗≫ 𝟙 (((M ⊗ P) ⊗ P') ⊗ Q) =
          𝟙 _ ⊗≫ (((M ⊗ P) ⊗ P') ⊗ M') ◁ g ⊗≫ ((M ⊗ P) ⊗ P') ◁ cM ▷ Q ⊗≫
            𝟙 (((M ⊗ P) ⊗ P') ⊗ Q) :=
        Eq.trans (by monoidal) ((hR ((M ⊗ P) ⊗ P')).trans (by monoidal))
      calc
        _ = ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫ ((((M ⊗ P) ⊗ P') ◁ ηQ) ▷ M' ⊗≫
              (((M ⊗ P) ⊗ P') ⊗ Q) ◁ vectorRight (nestCap cQ cM) g ⊗≫
                𝟙 (((M ⊗ P) ⊗ P') ⊗ Q)) ⊗≫
              vectorLeft (nestCap cP cM) f ▷ (P' ⊗ Q) ⊗≫ 𝟙 (P' ⊗ Q) := by monoidal
        _ = _ := by rw [e]; monoidal
    _ = ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫ ((M ⊗ P) ⊗ (P' ⊗ M')) ◁ g ⊗≫
          ((M ⊗ P) ◁ (P' ◁ cM ▷ Q) ≫ vectorLeft (nestCap cP cM) f ▷ (P' ⊗ 𝟙_ C ⊗ Q)) ⊗≫
            𝟙 (P' ⊗ Q) := by monoidal
    _ = ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫ (((M ⊗ P) ⊗ (P' ⊗ M')) ◁ g ≫
          (vectorLeft (nestCap cP cM) f ▷ (P' ⊗ M')) ▷ (M ⊗ Q)) ⊗≫ P' ◁ cM ▷ Q ⊗≫ 𝟙 (P' ⊗ Q) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (ηM ⊗≫ (M ◁ ηP) ▷ M' ⊗≫ vectorLeft (nestCap cP cM) f ▷ (P' ⊗ M') ⊗≫
          𝟙 (P' ⊗ M')) ▷ 𝟙_ C ⊗≫ (P' ⊗ M') ◁ g ⊗≫ P' ◁ cM ▷ Q ⊗≫ 𝟙 (P' ⊗ Q) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [hL, tensorHom_def]; monoidal

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The functional of a vector from the left is that from the right for the turned cap. -/
theorem vectorLeft_eq_vectorRight (hθ : IsTwist θ) {A B : C} (c : A ⊗ B ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A) :
    vectorLeft c f = vectorRight (turnCap θ c) f := by
  have hu : θ.hom.app B ≫ vectorLeft c f = vectorLeft c f := by
    simpa [hθ.app_unit] using (θ.hom.naturality (vectorLeft c f)).symm
  conv_lhs => rw [← hu]
  simp only [vectorLeft, vectorRight, turnCap]
  dsimp only [Functor.id_obj]
  rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    braiding_tensorUnit_right]
  simp

end TensorCat.Shadow
