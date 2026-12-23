/-
The rotation of trivalent vertices in a pivotal category.
-/
import Canon.Lemmas.Pivotal.VertexCalculus
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace
import Canon.Lemmas.TensorCat.PivotalRotation

/-!
# Rotating a trivalent vertex in a pivotal category

For two-sided duals compatible with the pivotal structure the rotation `Pivotal.rotateFirst` of a
vector `𝟙 ⟶ A ⊗ (B ⊗ D)` is the rotation `rotateLast` of its two factors `A` and `B ⊗ D`
(`PivotalCategoryB.rotateFirst_eq_rotateLast`). So it is natural
(`PivotalCategoryB.rotateFirst_naturality`) and three rotations give the vector back
(`PivotalCategoryB.rotateFirst_rotateFirst_rotateFirst`). Bending down the last leg is natural in
isomorphisms that respect the evaluation (`Pivotal.splitLast_naturality`), and the right partial
trace over the unit object does nothing (`PivotalCategoryB.ptrRight_unit`).
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

/-- Bending down the last leg is natural in morphisms that respect the evaluation. -/
theorem Pivotal.splitLast_naturality {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A B D A₂ B₂ D₂ : C} (D' D₂' : C) [ExactPairing D' D] [ExactPairing D₂' D₂] (uA : A ⟶ A₂)
    (uB : B ⟶ B₂) (uD : D ⟶ D₂) (w : D' ⟶ D₂')
    (hw : (uD ⊗ₘ w) ≫ ε_ D₂' D₂ = ε_ D' D) (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    w ≫ Pivotal.splitLast D₂' (x ≫ (uA ⊗ₘ (uB ⊗ₘ uD))) =
      Pivotal.splitLast D' x ≫ (uA ⊗ₘ uB) := by
  dsimp only [Pivotal.splitLast]
  rw [← hw]
  simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ w ≫ x ▷ D₂') ⊗≫ ((uA ▷ B ≫ A₂ ◁ uB) ▷ (D ⊗ D₂')) ⊗≫
          (A₂ ⊗ B₂) ◁ (uD ▷ D₂') ⊗≫ (A₂ ⊗ B₂) ◁ ε_ D₂' D₂ ⊗≫ 𝟙 _ := by
      simp only [comp_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ x ▷ D' ⊗≫
          (((A ⊗ B) ◁ (D ◁ w)) ≫ (uA ▷ B ≫ A₂ ◁ uB) ▷ (D ⊗ D₂')) ⊗≫
          (A₂ ⊗ B₂) ◁ (uD ▷ D₂') ⊗≫ (A₂ ⊗ B₂) ◁ ε_ D₂' D₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ x ▷ D' ⊗≫
          (uA ▷ B ≫ A₂ ◁ uB) ▷ (D ⊗ D') ⊗≫
          (A₂ ⊗ B₂) ◁ (D ◁ w ≫ uD ▷ D₂' ≫ ε_ D₂' D₂) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ x ▷ D' ⊗≫ ((uA ▷ B ≫ A₂ ◁ uB) ▷ (D ⊗ D') ≫
          (A₂ ⊗ B₂) ◁ (uD ▷ D' ≫ D₂ ◁ w ≫ ε_ D₂' D₂)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange_assoc uD w]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

section Unit

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The right partial trace over the unit object undoes the right unitor. -/
theorem ptrRight_unit {V V' : C} (a : V ⟶ V') :
    ptrRight (𝟙_ C) ((ρ_ V).hom ≫ a ≫ (ρ_ V').inv) = a := by
  dsimp only [ptrRight]
  rw [← Pivotal.rightPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C)
    matesAgree_id_unit]
  have hε : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  dsimp only [Pivotal.rightPartialTrace]
  rw [hε, hη]
  monoidal

/-- The rotation may be computed with any two-sided dual compatible with the pivotal
structure. -/
theorem rotateLast_eq_of_compatible {W V V' : C} [ExactPairing V V'] [ExactPairing V' V]
    (hV : Pivotal.MatesAgree V V' V (Vᘁ : C) (𝟙 V)) (φ : 𝟙_ C ⟶ W ⊗ V) :
    rotateLast W V φ =
      η_ V V' ≫ V ◁ ((λ_ V').inv ≫ φ ▷ V' ≫ (α_ W V V').hom ≫ W ◁ ε_ V' V ≫ (ρ_ W).hom) := by
  have h1 := Pivotal.coevaluation_rightMate V V' V (Vᘁ : C) (𝟙 V)
  rw [id_whiskerRight, Category.comp_id] at h1
  have h2 := Pivotal.leftMate_evaluation V V' V (Vᘁ : C) (𝟙 V)
  rw [id_whiskerRight, Category.id_comp, ← hV] at h2
  rw [← h1, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  dsimp only [rotateLast]
  rw [← leftDualPairing_evaluation, ← h2]
  congr 2
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

end Unit

variable {A B D : C} (A' : C) [ExactPairing A A'] [ExactPairing A' A]

/-- The rotation of a vertex is the rotation of its first leg against the two others. -/
theorem rotateFirst_eq_rotateLast (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    Pivotal.rotateFirst A' x = rotateLast A (B ⊗ D) x ≫ (α_ B D A).hom := by
  have hy : rotateLast (B ⊗ D) A (η_ A' A ≫ Pivotal.splitFirst A' x ▷ A) = x := by
    rw [rotateLast_eq_of_compatible hA]
    dsimp only [Pivotal.splitFirst]
    calc
      _ = η_ A A' ⊗≫ A ◁ (η_ A' A ▷ A' ⊗≫
            (((ρ_ A').inv ≫ A' ◁ x ≫ (α_ A' A (B ⊗ D)).inv ≫ ε_ A A' ▷ (B ⊗ D) ≫
              (λ_ (B ⊗ D)).hom) ▷ (A ⊗ A') ≫ (B ⊗ D) ◁ ε_ A' A)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = η_ A A' ⊗≫ A ◁ (η_ A' A ▷ A' ⊗≫ A' ◁ ε_ A' A) ⊗≫ (A ⊗ A') ◁ x ⊗≫
            A ◁ ε_ A A' ▷ (B ⊗ D) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ A A' ▷ 𝟙_ C ≫ (A ⊗ A') ◁ x) ⊗≫ A ◁ ε_ A A' ▷ (B ⊗ D) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = x ⊗≫ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ▷ (B ⊗ D) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  conv_rhs => rw [← hy, rotateLast_rotateLast]
  dsimp only [Pivotal.rotateFirst]
  rw [Category.assoc]

/-- The rotation of a vertex is natural. -/
theorem rotateFirst_naturality {A₂ B₂ D₂ : C} (A₂' : C) [ExactPairing A₂ A₂']
    [ExactPairing A₂' A₂] (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (hA₂ : Pivotal.MatesAgree A₂ A₂' A₂ (A₂ᘁ : C) (𝟙 A₂)) (uA : A ⟶ A₂) (uB : B ⟶ B₂)
    (uD : D ⟶ D₂) (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    Pivotal.rotateFirst A₂' (x ≫ (uA ⊗ₘ (uB ⊗ₘ uD))) =
      Pivotal.rotateFirst A' x ≫ (uB ⊗ₘ (uD ⊗ₘ uA)) := by
  rw [rotateFirst_eq_rotateLast A₂' hA₂, rotateFirst_eq_rotateLast A' hA, tensorHom_def,
    ← Category.assoc x, rotateLast_naturality_right, rotateLast_naturality_left]
  simp only [Category.assoc]
  rw [← associator_naturality, tensorHom_def' (uB ⊗ₘ uD) uA]
  simp

/-- Three rotations give the vector back. -/
theorem rotateFirst_rotateFirst_rotateFirst (B' D' : C) [ExactPairing B B'] [ExactPairing B' B]
    [ExactPairing D D'] [ExactPairing D' D] (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (hB : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B))
    (hD : Pivotal.MatesAgree D D' D (Dᘁ : C) (𝟙 D)) (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    Pivotal.rotateFirst D' (Pivotal.rotateFirst B' (Pivotal.rotateFirst A' x)) = x := by
  have h : ∀ {P Q R : C} (P' : C) [ExactPairing P P'] [ExactPairing P' P],
      Pivotal.MatesAgree P P' P (Pᘁ : C) (𝟙 P) → ∀ z : 𝟙_ C ⟶ Q ⊗ (R ⊗ P),
      Pivotal.rotateFirst P' (rotateLast (Q ⊗ R) P (z ≫ (α_ Q R P).inv)) = z := by
    intro P Q R P' _ _ hP z
    rw [rotateFirst_eq_rotateLast P' hP, rotateLast_rotateLast]
    simp
  conv_lhs => rw [← rotateLast_rotateLast_rotateLast A B D x]
  rw [h A' hA, h B' hB, h D' hD]

end CategoryTheory.PivotalCategoryB
